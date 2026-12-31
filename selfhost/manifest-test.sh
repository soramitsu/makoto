#!/bin/sh
# Exercise the same public offsets used by the bootstrap package loader.
set -eu
compiler=${1:?supply the path to the Makoto bootstrap compiler}
here=$(dirname "$0")
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-manifest.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cp "$here/tools/manifest.mkt" "$tmp/"
cp "$here/tools/manifest.spec.mkt" "$tmp/"
cat > "$tmp/main.mkt" <<'MKT'
mod manifest;
use manifest::manifest_cap;
use manifest::manifest_dep;
use manifest::manifest_dep_count;
use manifest::manifest_02;
use manifest::manifest_end;
use manifest::manifest_module;
use manifest::manifest_name;
use manifest::manifest_path;
use manifest::manifest_valid;
use manifest::manifest_strict;
use manifest::manifest_public_edges;
use manifest::manifest_public_dep;

fn show(s: &[u8], p: usize) uses io {
    let end: usize = manifest_end(&s, p);
    assert p < end && end <= s.len();
    print_bytes(&s[p..end]);
}

fn report(s: &[u8]) -> u8 uses io {
    if !manifest_valid(&s) {
        assert manifest_name(&s) == s.len();
        assert manifest_module(&s, 0) == s.len();
        assert manifest_dep(&s, 0) == s.len() && manifest_path(&s, 0) == s.len();
        assert !manifest_cap(&s, b"io");
        assert !manifest_strict(&s);
        return 1;
    }
    show(&s, manifest_name(&s));
    if manifest_strict(&s) { print_str(" strict"); }
    if manifest_cap(&s, b"io") { print_str(" io"); }
    if manifest_cap(&s, b"alloc") { print_str(" alloc"); }
    if manifest_cap(&s, b"fs") { print_str(" fs"); }
    if manifest_cap(&s, b"env") { print_str(" env"); }
    if manifest_cap(&s, b"net") { print_str(" net"); }
    if manifest_cap(&s, b"time") { print_str(" time"); }
    if manifest_cap(&s, b"thread") { print_str(" thread"); }
    if manifest_cap(&s, b"rand") { print_str(" rand"); }
    assert !manifest_cap(&s, b"io ") && !manifest_cap(&s, b"network");
    let mut i: usize = 0;
    while i < 128 && manifest_module(&s, i) < s.len()
        decreases 128 - i
    {
        print_str(" +");
        show(&s, manifest_module(&s, i));
        i = i + 1;
    }
    assert manifest_module(&s, i) == s.len();
    let mut j: usize = 0;
    while j < 128 && manifest_dep(&s, j) < s.len()
        decreases 128 - j
    {
        print_str(" ");
        show(&s, manifest_dep(&s, j));
        print_str("=");
        show(&s, manifest_path(&s, j));
        j = j + 1;
    }
    assert manifest_path(&s, j) == s.len() && manifest_dep(&s, j) == s.len();
    assert manifest_dep_count(&s) == j;
    assert !manifest_public_dep(&s, j);
    if manifest_public_edges(&s) { print_str(" public"); }
    println();
    return 0;
}

fn main() -> u8 uses io {
    let mixed = b"[package]\nname='app'\nversion='1.0.0'\nedition='2027'\n[toolchain]\nmakoto='0.2.0'\n[dependencies]\na={path='a'}\nb={path='b', visibility='public'}";
    assert !manifest_public_dep(&mixed, 0);
    assert manifest_public_dep(&mixed, 1);
    assert !manifest_public_dep(&mixed, 2);
    assert !manifest_public_dep(b"[package]\nname='app'\nversion='1.0.0'\nedition='2027'\n[toolchain]\nmakoto='0.2.0'\n[dependencies]\na={path='a',visibility='public'}\na={path='duplicate'}", 0);
    assert !manifest_02(b"[package]\nname='old'\nversion='1.0.0'\nedition='2027'\n[toolchain]\nmakoto='0.1.0'");
    assert manifest_02(b"[package]\nname='current'\nversion='1.0.0'\nedition='2027'\n[toolchain]\nmakoto='0.2.0'");
    let mut data: [u8; 65535] = [0; 65535];
    let mut n: usize = 0;
    let mut remaining: usize = 65536;
    while remaining > 0
        decreases remaining
    {
        remaining = remaining - 1;
        match read_byte() {
            Some(value) => {
                if n >= data.len() { return 2; }
                data[n] = value;
                n = n + 1;
            }
            None => { return report(&data[0..n]); }
        }
    }
    return 2;
}
MKT
sh "$here/input.sh" "$tmp" manifest > "$tmp/input.mkt"
"$compiler" < "$tmp/input.mkt" > "$tmp/test.c"
"${CC:-cc}" -std=c11 -O2 "$tmp/test.c" -o "$tmp/check"

accept() {
    printf '%s\n' "$1" > "$tmp/expected"
    "$tmp/check" > "$tmp/output"
    cmp "$tmp/expected" "$tmp/output"
}

reject() {
    code=0
    printf '%s\n' "$1" | "$tmp/check" > "$tmp/output" || code=$?
    if [ "$code" -ne 1 ] || [ -s "$tmp/output" ]; then
        printf 'Unexpected manifest result %s for input\n%s\n' "$code" "$1" >&2
        exit 1
    fi
}

base='[package]
name = "app"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"'

accept 'makoto_seed io alloc' < "$here/Kamotsu.toml"
strict=$(printf '%s\n' "$base" | sed '/^name =/a\
strict_dependencies = true
')
printf '%s\n' "$strict" | accept 'app strict'
accept 'app strict dep=dep' <<TOML
$strict
[dependencies]
dep = { path = "dep" }
TOML
printf '%s\n' "$strict" | sed 's/strict_dependencies = true/strict_dependencies = false/' | accept 'app'
accept 'app strict +helper' <<TOML
$strict
[library]
modules = ['helper']
TOML
# Resolution checks whether the library exposes its private supplier.
accept 'app strict +helper dep=dep' <<TOML
$strict
[library]
modules = ['helper']
[dependencies]
dep = { path = 'dep' }
TOML
reject "$strict
[library]
modules = ['helper']
[dependencies]
dep = { path = 'dep', visibility = 'private' }"
accept 'app strict dep=dep public' <<TOML
$strict
[dependencies]
dep = { path = 'dep', visibility = 'public' }
TOML
accept 'app strict +helper dep=dep other=other public' <<TOML
$strict
[library]
modules = ['helper']
[dependencies]
dep = { path = 'dep', visibility = 'public' }
other = {path="other",visibility="public"}
TOML
accept 'app strict dep=dep other=other' <<TOML
$strict
[dependencies]
dep = { path = 'dep', visibility = 'public' }
other = { path = 'other' }
TOML
for suffix in "visibility = 'public '" "visibility = 'publicx'" "visibility = true" \
    "visibility = 'public', visibility = 'public'" "visible = 'public'" "visibility = 'public',"; do
    reject "$strict
[dependencies]
dep = { path = 'dep', $suffix }"
done
reject "$strict
[dependencies]
dep = { path = 'first' }
dep = { path = 'second' }"
printf '%s' "$base" | accept 'app'
printf '%s\n' "$base" | awk '{printf "%s\r\n", $0}' | accept 'app'
accept 'app locale=../../../niue-payments/niue-makoto/locale' <<TOML
$base
[dependencies]
locale = { path = "../../../niue-payments/niue-makoto/locale" }
TOML
accept 'app other=../..' <<TOML
$base
[dependencies]
other={path='../..'}
TOML
accept 'app parent=..' <<TOML
$base
[dependencies]
parent = { path = ".." }
TOML
accept 'app io fs env helpers=../helpers data-lib=vendor/data-lib'  <<TOML
$base
proof_profile = "makoto-linear/4"
[capabilities]
io = true
fs = true # a comment
env = true
alloc = false
[dependencies]
helpers = { path = "../helpers" }
data-lib={path='vendor/data-lib'}
TOML
accept 'app +util +math2 +_private' <<TOML
[ library ]
modules = [ "util", # "ignored"
  'math2', "_private",
]
$base
[verification]
memory_safety = "required"
verified_dependencies = true
verified_codegen = false
allow_unproven_assumptions = false
TOML

reject ''
reject '[package]
name = "app"'
reject "$base
[package]"
reject "$base
makoto = '0.2.0'"
reject "$base
proof_profile = 'makoto-linear/3'"
# A request that this driver cannot serve must be refused. It never selects
# another checker. Only the native profiles of the language version pass.
for profile in saniwa/0.1 saniwa/0.2 saniwa/0.3 makoto-linear/1 makoto-linear/2 \
    makoto-linear/6 makoto-linear/4x Makoto-linear/4 ''; do
    reject "$base
proof_profile = '$profile'"
done
printf '%s\nproof_profile = "makoto-linear/5"\n' "$base" | accept 'app'
reject "$base
[verification]
verified_codegen=true"
reject "$base
[unknown]"
reject "$base
[capabilities]
io=true
io=false"
reject "$base
[capabilities]
network=true"
accept 'app io alloc fs env net time thread rand' <<TOML
$base
[capabilities]
net = true
thread = true
rand = true
time = true
env = true
fs = true
alloc = true
io = true
TOML
old=$(printf '%s\n' "$base" | sed 's/makoto = "0.2.0"/makoto = "0.1.0"/')
printf '%s\n' "$old" '[capabilities]' 'io = true' | accept 'app io'
for cap in alloc env fs net time thread rand; do
    printf '%s\n' "$base" '[capabilities]' "$cap = true" | accept "app $cap"
    printf '%s\n' "$base" '[capabilities]' "$cap = false" | accept 'app'
    reject "$base
[capabilities]
$cap=true
$cap=false"
    reject "$base
[capabilities]
$cap='true'"
    reject "$old
[capabilities]
$cap=false"
done
reject "$base
[capabilities]
io=true trailing"
reject "$base
[capabilities]
io=true
[dependencies]
z = { registry = 'other', version = '1' }"
for bad in '/app' '../app' '-app' 'with space' 'a.b'; do
    reject "$(printf '%s\n' "$base" | sed "s|name = .*|name = '$bad'|")"
done
for bad in 1.2 00.0.0 1.2.3.4 1.0.4294967296 x.y.z; do
    reject "$(printf '%s\n' "$base" | sed "s|version = .*|version = '$bad'|")"
done
for bad in '[]' '["main"]' '["MAIN"]' '["foo","Foo"]' '["a","a"]' '["a-b"]' '["../a"]' '["a" "b"]' '["a",,]'; do
    reject "$base
[library]
modules=$bad"
done
for bad in '' '/' '/lib' 'C:/lib' '\\lib' 'a//' 'a/../b' '../.././lib' '../../' '../..//lib' '../../lib/..' '../../.hidden' '../.../..' '../' 'a/' './dir' '.hidden' 'a b'; do
    reject "$base
[dependencies]
other={path='$bad'}"
done
for bad in 'app={path="app"}' 'lib="1"' 'lib={path="a",version="1"}' 'a={path="a"}
a={path="b"}' 'a={path="a"}
b={path="a"}'; do
    reject "$base
[dependencies]
$bad"
done
reject "$base
[dependencies]
other={path='vendor/other'}
Other={path='vendor/different'}"
reject "$base
[dependencies]
other={path='vendor/lib'}
different={path='vendor/Lib'}"
reject "$base
[dependencies]
APP={path='../sibling'}"
reject "$base
[library]
modules=[$(awk 'BEGIN {for(i=0;i<129;i++) printf "\"m%d\",", i}')]"
reject "$base
[dependencies]
$(awk 'BEGIN {for(i=0;i<129;i++) printf "d%d={path=\"p%d\"}\n", i, i}')"
echo 'Makoto manifest parser tests passed'
