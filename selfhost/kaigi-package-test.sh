#!/bin/sh
# Run stored examples in the complete Kaigi closure and call its public
# statement encoders through a normal binary dependency.
set -eu
regular=$1
checked=$2
package=$3
catalog=$4
case ${5:-current} in
    current) modules=6; contracts=5; examples=178 ;;
    ports) modules=7; contracts=6; examples=187 ;;
    *) echo "Expected current or ports" >&2; exit 2 ;;
esac
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-kaigi-package.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Kaigi package failed ($1)" >&2; exit 1; }
link() {
    set -- -std=c11 -pthread -Werror=return-type "$@"
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$tmp/case.c" -o "$tmp/program"
}
lock() {
    "$package" lock "$1" > "$tmp/lock"
    "$package" source "$1" > "$tmp/source"
    "$package" locked "$1" "$tmp/lock" > "$tmp/locked"
    cmp "$tmp/source" "$tmp/locked" || fail drift
    [ "$(grep -c '^#file ' "$tmp/locked")" -eq "$modules" ] || fail modules
    [ "$(grep -c '^#spec ' "$tmp/locked")" -eq "$contracts" ] || fail contracts
    [ "$(grep -c '^example ' "$tmp/locked")" -eq "$examples" ] || fail examples
}
lock "$catalog/kaigi_zk"
for tool in "$regular" "$checked"; do
    "$tool" < "$tmp/locked" > "$tmp/case.c" || fail "library compile"
    if [ "$tool" = "$checked" ]; then
        [ "$(grep -c '^m_bool admitted=1;' "$tmp/case.c")" -eq "$examples" ] || fail coverage
    fi
    link -DMAKOTO_TEST
    "$tmp/program" || fail tests
done
sed -n '/^#file /,$p' "$tmp/locked" > "$tmp/library"
for part in kaigi_zk iroha_pasta; do
    mkdir "$tmp/$part"
    cp -R "$catalog/$part/Kamotsu.toml" "$catalog/$part/src" "$tmp/$part/"
done
mkdir -p "$tmp/iroha_pasta/tools" "$tmp/client/src"
cp "$catalog/iroha_pasta/tools/vesta.wasm" "$tmp/iroha_pasta/tools/"
cat > "$tmp/client/Kamotsu.toml" <<'TOML'
[package]
name = "client"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"

[capabilities]
io = true

[dependencies]
kaigi_zk = { path = "../kaigi_zk" }
TOML
cat > "$tmp/client/src/main.mkt" <<'MKT'
use kaigi_statement::Action;
use kaigi_statement::AuthorizationContext;
use kaigi_statement::AuthorizationOutputs;
use kaigi_statement::UsageContext;
use kaigi_statement::UsageOutputs;
fn main() uses io {
    let ctx: AuthorizationContext = AuthorizationContext {
        network_id: [255u8;32], call_id: [2u64;4], host_id: [3u64;4],
        subject_id: [3u64;4], sequence: 0, action: Action::HostCreate,
        pre_roster_root: [5u8;32],
    };
    let words: AuthorizationOutputs = AuthorizationOutputs {
        commitment: [1u8;32], nullifier: [2u8;32], authorization: [3u8;32],
    };
    let active = kaigi_statement::valid_authorization(&ctx);
    print_bool(active);
    match kaigi_statement::authorization(&ctx, &words) {
        Some(rows) => {
            print_uint(rows.len() as u64);
            print_uint(rows[0] as u64);
            print_uint(rows[799] as u64);
        }
        None => { print_str("missing"); }
    }
    let mut usage: UsageContext = UsageContext {
        network_id: [0u8;32], call_id: [0u64;4], host_id: [0u64;4],
        pre_roster_root: [7u8;32], segment_index: 4294967295,
        duration_ms: 1, billed_gas: 1,
    };
    let outputs: UsageOutputs = UsageOutputs {
        host_commitment: [0u8;32], usage_commitment: [0u8;32],
    };
    match kaigi_statement::usage(&usage, &outputs) {
        Some(column) => {
            print_uint(column.len() as u64);
            print_uint(column[0] as u64);
            print_uint(column[671] as u64);
        }
        None => { print_str("missing"); }
    }
    usage.duration_ms = 0;
    print_bool(kaigi_statement::valid_usage(&usage));
    let none: bool = kaigi_statement::usage(&usage, &outputs) == None;
    print_bool(none);
}
MKT
lock "$tmp/client"
sed -n '/^#file /,$p' "$tmp/locked" > "$tmp/imports"
cmp "$tmp/library" "$tmp/imports" || fail "closure drift"
for tool in "$regular" "$checked"; do
    "$tool" < "$tmp/locked" > "$tmp/case.c" || fail "client compile"
    link
    out=$("$tmp/program") || fail "client run"
    [ "$out" = true800255367200falsetrue ] || fail "client output $out"
done
echo "Kaigi passed $modules locked modules, $examples checked proposals and both statement encoders."
