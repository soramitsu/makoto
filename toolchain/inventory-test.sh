#!/bin/sh
# Test the inventory separately with canonical JSON and independently
# computed hashes. The integrity CLI authenticates the whole Ofuda first.
set -eu
compiler=${1:?supply the path to the Makoto bootstrap compiler}
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-inventory.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
export LC_ALL=C

cat > "$tmp/main.mkt" <<'MKT'
mod inventory;
mod bundle;
mod digest;
mod files;
mod lex;
use inventory::inventory_check;
use bundle::bundle_end;
use files::read_file;
use files::argument;

fn main() -> u8 uses fs, env, alloc {
    let mut path: Vec<u8> = vec_new();
    let mut dir: Vec<u8> = vec_new();
    let mut s: Vec<u8> = vec_new();
    if !argument(1, &mut path) || !argument(2, &mut dir) || !read_file(&path, &mut s) { return 2; }
    if s.len() == 0 || bundle_end(&s, 0) != s.len() || !inventory_check(&s, &dir) { return 1; }
    return 0;
}
MKT
cp "$here/tools/inventory.mkt" "$here/tools/bundle.mkt" "$here/tools/digest.mkt" \
    "$here/tools/files.mkt" "$here/src/lex.mkt" "$tmp/"
cp "$here/tools/files.spec.mkt" "$here/tools/digest.spec.mkt" "$tmp/"
cp "$here/tools/inventory.spec.mkt" "$here/tools/bundle.spec.mkt" "$tmp/"
sh "$here/input.sh" "$tmp" inventory bundle digest files lex > "$tmp/input"
"$compiler" < "$tmp/input" > "$tmp/reader.c"
"${CC:-cc}" -std=c11 -O2 -Werror=return-type "$tmp/reader.c" -o "$tmp/reader"

if [ "$#" -ge 2 ]; then
    "$tmp/reader" "$2/target/release/makoto_seed.ofuda" "$2"
fi

inventory_hash() {
    {
        printf 'makoto.%s.v1\000' "$1"
        cat "$2"
    } > "$tmp/domain"
    if command -v sha256sum >/dev/null 2>&1; then
        sum=$(sha256sum < "$tmp/domain")
    else
        sum=$(shasum -a 256 < "$tmp/domain")
    fi
    printf '%s' "${sum%% *}"
}

pkg="$tmp/pkg"
mkdir -p "$pkg/src"
cp "$here/Kamotsu.toml" "$here/Kotowari.toml" "$pkg/"
printf '%s\n' '/* mod bad; */ mod z; mod ab; // mod ignored;' \
    'mod a; fn main() { print_str("mod missing;"); }' > "$pkg/src/main.mkt"
for stem in a ab z; do
    printf 'fn %s() {}\n' "$stem" > "$pkg/src/$stem.mkt"
done
printf '// companion\n' > "$pkg/src/a.spec.mkt"
printf '// proof\n' > "$pkg/src/a.proof.mkt"

record() {
    printf '{"digest":"sha256:%s","path":"%s","role":"%s"}' \
        "$(inventory_hash source "$pkg/$1")" "${3:-$1}" "$2"
}

manifest=$(record Kamotsu.toml manifest)
policy=$(record Kotowari.toml policy)
main=$(record src/main.mkt module)
a=$(record src/a.mkt module)
proof=$(record src/a.proof.mkt proof)
spec=$(record src/a.spec.mkt spec)
ab=$(record src/ab.mkt module)
z=$(record src/z.mkt module)
sources="$a,$proof,$spec,$ab,$main,$z"
all="$manifest,$policy,$sources"

# Recompute the tree digest even for malformed inventories. The hash alone
# cannot tell whether the inventory is complete, sorted or correctly typed.
certificate() {
    printf '[%s]' "$1" > "$tmp/files"
    tree=$(inventory_hash source-tree "$tmp/files")
    printf '{"ofuda":%s,"sources":{"files":[%s],"tree":"sha256:%s"},"toolchain":{"makoto":"0.2.0"}}' \
        "${2:-1}" "$1" "${3:-$tree}" > "$tmp/ofuda"
}

reject() {
    status=0
    "$tmp/reader" "$tmp/ofuda" "$pkg" || status=$?
    if [ "$status" != 1 ]; then
        printf 'Expected inventory refusal for %s, got %s\n' "$1" "$status" >&2
        exit 1
    fi
}

certificate "$all"
"$tmp/reader" "$tmp/ofuda" "$pkg"
for path in Kamotsu.toml Kotowari.toml src/main.mkt src/z.mkt src/a.spec.mkt src/a.proof.mkt; do
    mv "$pkg/$path" "$tmp/saved"
    reject "missing $path"
    ln -s "$tmp/saved" "$pkg/$path"
    reject "symlink $path"
    rm "$pkg/$path"
    cat "$tmp/saved" > "$pkg/$path"
    printf '\000' >> "$pkg/$path"
    reject "changed $path"
    mv "$tmp/saved" "$pkg/$path"
done

certificate "$all" 1 "$(inventory_hash source "$tmp/files")"
reject wrong-domain
certificate "$all" 2
reject bound-source-lock
certificate "$policy,$sources"
reject no-manifest
certificate "$manifest,$sources"
reject unrecorded-policy
mv "$pkg/Kotowari.toml" "$tmp/policy"
"$tmp/reader" "$tmp/ofuda" "$pkg"
mv "$tmp/policy" "$pkg/Kotowari.toml"
certificate "$manifest,$policy,$a,$spec,$ab,$main,$z"
reject unrecorded-companion
certificate "$manifest,$policy,$a,$proof,$spec,$ab,$main"
reject undeclared-in-inventory
certificate "$policy,$manifest,$sources"
reject reordered
certificate "$all,$z"
reject repeated
certificate "$manifest,$policy,$a,$proof,$spec,$ab,$main,$(record src/z.mkt spec)"
reject wrong-role
certificate "$manifest,$policy,$a,$proof,$spec,$ab,$main,${z%?},\"x\":1}"
reject extra-field
for name in 'src/../src/z.mkt' 'src/./z.mkt' 'src/z..mkt' 'src/Z.mkt' "$pkg/src/z.mkt"; do
    certificate "$manifest,$policy,$a,$proof,$spec,$ab,$main,$(record src/z.mkt module "$name")"
    reject "$name"
done
cp "$pkg/src/main.mkt" "$tmp/root"
for extra in z Z MAIN _; do
    { printf 'mod %s; ' "$extra"; cat "$tmp/root"; } > "$pkg/src/main.mkt"
    certificate "$manifest,$policy,$a,$proof,$spec,$ab,$(record src/main.mkt module),$z"
    reject "declaration $extra"
done
echo 'Flat source inventory checks passed'
