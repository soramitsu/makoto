#!/bin/sh
# Package a local unreviewed S0 release and its matching direct graph export.
set -eu
export LC_ALL=C
if [ "$#" -lt 2 ] || [ "$#" -gt 3 ]; then
    echo 'usage: sh toolchain/sample.sh PACKAGE DIRECT_RELEASE_JSONL [STATEMENTS]' >&2
    exit 2
fi
package=$1
root=$(CDPATH='' cd "$(dirname "$0")/.." && pwd)
out=$root/target/toolchain
audit=${AUDIT:-$out/makoto-audit}
if [ ! -x "$audit" ]; then
    echo 'Build makoto-audit with toolchain/bootstrap.sh or set AUDIT to its path.' >&2
    exit 1
fi

# Freeze the release pathname once. A concurrent build may update the link.
link=$(readlink "$package/target/release")
pin=$(basename "$link")
hex_digest() {
    case "$1" in *[!0-9a-f]*) return 1;; esac
    [ "${#1}" -eq 64 ]
}
if ! hex_digest "$pin"; then
    echo 'Expected the release symlink to end in its lowercase Ofuda ID.' >&2
    exit 1
fi
case "$link" in
    /*) release=$link ;;
    *) release=$package/target/$link ;;
esac

mkdir -p "$out"
work=$(mktemp -d "$out/sample.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
sample=$work/makoto-audit-example
mkdir -p "$sample/src" "$sample/makoto_seed.evidence"

# Stage only the named inputs. Never recurse into a build or tools tree.
regular() {
    if [ ! -f "$1" ] || [ -L "$1" ]; then
        echo "Expected a regular file at $1" >&2
        exit 1
    fi
}
for file in "$root/LICENSE" "$package/Kamotsu.toml" "$package/Kotowari.toml" \
    "$release/makoto_seed" "$release/makoto_seed.ofuda"; do
    regular "$file"
    cp "$file" "$sample/"
done
regular "$2"
cp "$2" "$sample/direct-release.jsonl"
for file in "$package"/src/*.mkt; do
    regular "$file"
done
cp "$package"/src/*.mkt "$sample/src/"
# Pass bounded batches to cp. A full release can have thousands of
# witnesses even when the package itself has only a few source files.
stage_evidence() {
    set --
    for file in "$release"/makoto_seed.evidence/*; do
        regular "$file"
        if ! hex_digest "${file##*/}"; then
            echo "Unexpected evidence name $file" >&2
            exit 1
        fi
        set -- "$@" "$file"
        if [ "$#" -eq 64 ]; then
            cp "$@" "$sample/makoto_seed.evidence/"
            set --
        fi
    done
    if [ "$#" -gt 0 ]; then
        cp "$@" "$sample/makoto_seed.evidence/"
    fi
}
stage_evidence
chmod 644 "$sample/makoto_seed" "$sample"/src/*
find "$sample/makoto_seed.evidence" -type f -exec chmod 644 {} +

if command -v sha256sum >/dev/null 2>&1; then
    hash=$(sha256sum < "$sample/direct-release.jsonl")
else
    hash=$(shasum -a 256 < "$sample/direct-release.jsonl")
fi
graph=${hash%% *}
hex_digest "$graph"
examples=${EXAMPLES:-${audit%/*}/makoto-examples}
"$examples" "$sample/makoto_seed.ofuda" "$pin" "$sample/makoto_seed" \
    "$sample/makoto_seed.evidence" "$sample"
derive=${DERIVE:-${audit%/*}/makoto-derive}
"$derive" replay "$sample/makoto_seed.ofuda" "$pin" "$sample/makoto_seed" \
    "$sample/makoto_seed.evidence" "$sample"
optional=
if [ "$#" -eq 3 ]; then
    regular "$3"
    cp "$3" "$sample/statements.bin"
    claims=${CLAIMS:-${audit%/*}/makoto-claims}
    check_claims() {
        "$claims" verify "$sample/makoto_seed.ofuda" "$pin" "$sample/makoto_seed" \
            "$sample/makoto_seed.evidence" "$sample" "$1"
    }
    check_claims "$sample/statements.bin"
    # A correct bundle with a substituted inventory must still fail.
    cp "$sample/statements.bin" "$work/extra"
    printf '\000' >> "$work/extra"
    code=0
    check_claims "$work/extra" > "$work/out" 2> "$work/error" || code=$?
    if [ "$code" != 1 ] || [ -s "$work/out" ]; then exit 1; fi
    optional=' "statements.bin"'
    set -- "$sample/statements.bin"
else
    set --
fi
"$audit" "$sample/makoto_seed.ofuda" "$pin" "$sample/makoto_seed" \
    "$sample/makoto_seed.evidence" "$sample/direct-release.jsonl" "$graph" "$sample" "$@"

cat > "$sample/README.md" <<'README'
# Makoto direct witness audit

Extract the bootstrap kit and example side by side. From inside
`makoto-audit-example/`, build the kit once on a 64-bit Unix host.

```sh
(
    set -e
    cd ../makoto-seed
    sh toolchain/bootstrap.sh --snapshot
)
```

Run the audit from the same example directory.

```sh
README
cat >> "$sample/README.md" <<README
"../makoto-seed/target/toolchain/makoto-examples" \\
    "makoto_seed.ofuda" "$pin" "makoto_seed" "makoto_seed.evidence" "."
"../makoto-seed/target/toolchain/makoto-derive" replay \\
    "makoto_seed.ofuda" "$pin" "makoto_seed" "makoto_seed.evidence" "."
"../makoto-seed/target/toolchain/makoto-audit" \\
    "makoto_seed.ofuda" "$pin" \\
    "makoto_seed" "makoto_seed.evidence" \\
    "direct-release.jsonl" "$graph" "."$optional
README
if [ -n "$optional" ]; then
    cat >> "$sample/README.md" <<README
"../makoto-seed/target/toolchain/makoto-claims" verify \\
    "makoto_seed.ofuda" "$pin" "makoto_seed" \\
    "makoto_seed.evidence" "." "statements.bin"
README
fi
cat >> "$sample/README.md" <<'README'
```

This local release is **unreviewed**. The S0 artifact `makoto_seed` is here
only for hashing. Do not run it. Both the Ofuda ID and graph SHA-256 in the
command are demonstration pins supplied with the example. Obtain trusted
pins independently before relying on any audit.

The example checker regenerates the companion claims from source and
checks them against the Ofuda without reading the exported statements.
The strict source check regenerates and proves every statement against the
pinned Ofuda and replays direct, congruence and bounds witnesses without
a graph or statement
export. Other selectors only receive envelope checks. The graph audit
matches the declared source files and checks direct arithmetic
witnesses against supplied graphs. With a statement file it also authenticates
each supplied statement. The separate `makoto-claims` command requires an
independent proof of every supplied statement without using a graph export.
The graph audit trusts the graphs. The supplied-statement check trusts
the source translation. The open count applies to the graph audit only.
README

COPYFILE_DISABLE=1 tar -czf "$work/example.tar.gz" -C "$work" makoto-audit-example
mv "$work/example.tar.gz" "$out/makoto-audit-example.tar.gz"
echo 'Wrote target/toolchain/makoto-audit-example.tar.gz'
