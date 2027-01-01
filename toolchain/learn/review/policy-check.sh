#!/bin/sh
# Reproduce the published 0.1 package policy digest, then vary each
# package input without running a verifier or a release command.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
host=$(CDPATH='' cd "$here/../.." && pwd -P)
tools=${1:-$host/../target/toolchain}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/review-policy.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
export LC_ALL=C
cp "$here"/policy.mkt "$here"/policy_test.mkt "$host"/tools/manifest.mkt "$host"/tools/manifest.spec.mkt "$tmp/"
sh "$host/maintainer/reference-input.sh" "$tmp/policy_test.mkt" "$tmp/src" \
    bytes hex little_endian utf8 json byte_writer byte_index sha256 file_buffer file_snapshot -- manifest policy > "$tmp/input"

cat > "$tmp/old" <<'TOML'
[package]
name = "a"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.1.0"
TOML
sed 's/^makoto = .*/makoto = "0.2.0"/' "$tmp/old" > "$tmp/new"
: > "$tmp/empty"
printf '[specification]\npositive_examples = 2\n' > "$tmp/positive"
cp "$tmp/positive" "$tmp/updates"
printf '[updates]\nrequire_certified = true\n' >> "$tmp/updates"

# Use a second canonical JSON writer on explicit expected records. The
# digest is the fixed package case in Ofuda's policy compatibility tests.
cat > "$tmp/default" <<'JSON'
{
  "policy":1, "minimum_stage":"S0", "kernels":null,
  "public_contracts_in_spec_files":true, "positive_examples":1, "negative_examples":1,
  "review_attestations":0, "reviewers":null, "capabilities":null, "rebuild":false,
  "families":[], "sequential_only":false, "verified_dependencies":false,
  "verified_codegen":false, "empty_ledger":false, "unproven_assumptions_requested":false
}
JSON
accept() {
    grants=$1
    edit=$2
    shift 2
    "$tmp/read" "$@" > "$tmp/got"
    {
        echo "$grants"
        jq -Sc "$edit" "$tmp/default"
    } > "$tmp/expected"
    diff -u "$tmp/expected" "$tmp/got"
}
refuse() {
    status=0
    "$tmp/read" "$@" > "$tmp/got" 2> "$tmp/error" || status=$?
    if [ "$status" != 1 ] || [ -s "$tmp/got" ] || ! grep -qx 'unsupported or invalid package policy' "$tmp/error"; then
        echo "unexpected policy result for $*" >&2
        cat "$tmp/got" "$tmp/error" >&2
        exit 1
    fi
}
bad() {
    printf '%b\n' "$2" > "$tmp/bad"
    refuse "$1" "$tmp/bad"
}
pin() {
    {
        printf 'makoto.policy.v1\000'
        sed -n '2p' "$tmp/got" | tr -d '\n'
    } > "$tmp/domain"
    if command -v sha256sum >/dev/null 2>&1; then
        digest=$(sha256sum < "$tmp/domain")
    else
        digest=$(shasum -a 256 < "$tmp/domain")
    fi
    test "${digest%% *}" = 982b52e7dc0b377bf8f8d81aa329eefe3cd2cccea16769751ca83c36f2d851fc
}

cp "$tmp/new" "$tmp/manifest"
cat >> "$tmp/manifest" <<'TOML'
[library]
modules = [
    "memory_safety", # [verification]
    "read",
]
[capabilities]
time = true
io = false
fs = true
alloc = true
env = true
[ verification ] # requirements in noncanonical order
allow_unproven_assumptions = false
functional_correctness = 'required'
verified_dependencies = true
concurrency_safety = "required"
verified_codegen = false
arithmetic_safety = "required"
memory_safety = "required"
TOML
a=sha256:$(printf '%064d' 3)
b=sha256:$(printf '%064d' 4)
cat > "$tmp/complex" <<TOML
[ 'policy' ]
minimum_stage = 'S4'
kernels = [
    "$b", # digest order is immaterial
    '$a',
]
allow_partial = true
[specification]
negative_examples = 0
public_contracts_in_spec_files = false
positive_examples = +4_294_967_295
"review_attestations" = 0x1f
[capabilities]
allow = ["time", "io", "alloc", "thread", "net", "env", "rand", "fs"]
[reproducibility]
rebuild = false
TOML
jq -n --arg a "$a" --arg b "$b" '{
    allow_partial:true, minimum_stage:"S4", kernels:[$a,$b],
    positive_examples:4294967295, review_attestations:31,
    empty_ledger:true, sequential_only:true, verified_dependencies:true,
    families:["memory_safety","arithmetic_safety","functional_correctness","termination",
              "spec_wellformedness","specification_evidence"],
    capabilities:["alloc","env","fs","io","net","rand","thread","time"]
}' > "$tmp/changes"
awk '{printf "%s\r\n",$0}' "$tmp/complex" > "$tmp/crlf"
printf '[capabilities]\nallow = []\n[policy]\nkernels = []\nallow_partial = false\n' > "$tmp/none"
printf '[specification]\npositive_examples = 0o14\nnegative_examples = 0b101\n' > "$tmp/numbers"
sed '/^memory_safety =/d; /^functional_correctness =/d; /^allow_unproven_assumptions =/d' "$tmp/manifest" > "$tmp/some"

for kind in seed checked; do
    "$tools/makoto-$kind" < "$tmp/input" > "$tmp/reader.c"
    set -- -std=c11 -O2 -fwrapv -fno-strict-aliasing -Werror=return-type -Werror=incompatible-pointer-types
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$tmp/reader.c" -o "$tmp/read"
    strict='. + {capabilities:["io"],rebuild:true}'
    accept '[]' '.' "$tmp/old"
    accept '[]' "$strict" "$tmp/old" "$tmp/empty"
    for file in positive updates; do
        accept '[]' "$strict | .positive_examples=2" "$tmp/old" "$tmp/$file"
        pin
    done
    accept '[]' '. + {capabilities:[],rebuild:true}' "$tmp/new" "$tmp/none"
    accept '[]' "$strict | .positive_examples=12 | .negative_examples=5" "$tmp/new" "$tmp/numbers"
    granted='["alloc","env","fs","time"]'
    for file in complex crlf; do
        accept "$granted" ". + $(cat "$tmp/changes")" "$tmp/manifest" "$tmp/$file"
    done
    accept "$granted" '. + {families:["arithmetic_safety"],verified_dependencies:true,sequential_only:true}' "$tmp/some"
    refuse "$tmp/empty"
    refuse "$tmp/old" "$tmp/none"
    bad "$tmp/old" '[capabilities]\nallow = ["env"]'
    bad "$tmp/old" '[policy]\nallow_partial = true'
    bad "$tmp/new" '[policy]\nallow_partial = 1'
    bad "$tmp/new" '[policy]\nminimum_stage = "S5"'
    bad "$tmp/new" '[policy]\nminimum_stage = "S0" trailing'
    bad "$tmp/new" '[policy]\nminimum_stage = "S2"\nminimum_stage = "S3"'
    bad "$tmp/new" '[capabilities]\nallow = ["ffi"]'
    bad "$tmp/new" '[capabilities]\nallow = ["io","io"]'
    bad "$tmp/new" '[capabilities]\nallow = ["io" "fs"]'
    bad "$tmp/new" '[capabilities]\nallow = ["io"'
    bad "$tmp/new" '[capabilities]\nallow = "fs"'
    bad "$tmp/new" '[policy]\nkernels = ["sha256:0"]'
    bad "$tmp/new" "[policy]\nkernels = [\"$a\", \"$a\"]"
    bad "$tmp/new" '[specification]\nreviewers = []'
    bad "$tmp/new" '[updates]\nrequire_certified = 1'
    bad "$tmp/new" '[updates]\nignore = true'
    bad "$tmp/new" '[policy]\n[policy]'
    bad "$tmp/new" '[unknown]'
    bad "$tmp/new" '[reproducibility]\nrebuild = 0'
    bad "$tmp/new" '# invalid UTF8 \377'
    bad "$tmp/new" '# bad control \001'
    bad "$tmp/new" '# lone CR\r '
    for n in -1 4294967296 0x100000000 01 0_0 1_ _1 1__2 1.0 5e1 '"1"' 'true' '' ; do
        bad "$tmp/new" "[specification]\nnegative_examples = $n"
    done
    echo "$kind matched the package policy digest, grant order, shorthand and refusal cases"
done
