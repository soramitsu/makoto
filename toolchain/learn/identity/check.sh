#!/bin/sh
# Check the identity separately from execution, model fitting and proofs.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../.." && pwd -P)
tools=${1:-$root/target/toolchain}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/model-review.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
norito=$root/crates/makoto-core/tests/golden/norito.core.json
pins=$root/libraries/studies/host-callers/contracts/models.tsv
fixture=$here/../memory/wide/cases
mkdir "$tmp/graphs"
ln -s "$tmp/exact" "$tmp/link"
cut -f1 "$pins" > "$tmp/names"
# Include duplicates, a CRLF and an unrelated package's name.
printf 'encoder::start\r\nabsent::item\n' >> "$tmp/names"
awk -F '\t' '$1 ~ /^(encoder|frame)::/ || $1 == "sha256::schema_hash" || $1 == "sha2::digest"' \
    "$pins" > "$tmp/expected"
test "$(wc -l < "$tmp/expected")" -eq 11
"$tools/makoto-package" lock "$fixture" > "$tmp/input.lock"
"$tools/makoto-package" locked "$fixture" "$tmp/input.lock" > "$tmp/in"
if [ -z "${MEMORY_ARRAY_TOOLS:-}" ]; then
    MEMORY_ARRAY_TOOLS=$tmp/arrays
    sh "$here/../../maintainer/array-options/build.sh" "$tools/makoto-seed" "$MEMORY_ARRAY_TOOLS" check
fi
export MEMORY_ARRAY_TOOLS
"$MEMORY_ARRAY_TOOLS/checked" < "$tmp/in" > "$tmp/checked.c"

reject() {
    rc=0
    "$tool" "$@" > "$tmp/out" 2> "$tmp/err" || rc=$?
    if [ "$rc" -ne 1 ] || [ -s "$tmp/out" ] || [ ! -s "$tmp/err" ]; then
        echo "expected a clean refusal of $*" >&2
        exit 1
    fi
}
different() {
    "$tool" digest "$1" 0 > "$tmp/other.pin"
    if cmp -s "$tmp/pin" "$tmp/other.pin"; then echo "unchanged identity for $1" >&2; exit 1; fi
}
hash() {
    if command -v sha256sum >/dev/null; then sha256sum | cut -d' ' -f1
    else shasum -a 256 | cut -d' ' -f1
    fi
}
for kind in seed checked; do
    tool=$tmp/identity-$kind
    sh "$here/build.sh" "$tools/makoto-$kind" "$tool" "$tmp/tests-$kind"
    "$tmp/tests-$kind"
    sh "$here/lower/build.sh" "$tools/makoto-$kind" "$tmp/lower-$kind"
    sh "$here/lower/check.sh" "$tools" "$tmp/lower-$kind"
    sh "$here/literal-check.sh" "$tool" "$norito" "$tmp"
    "$tool" review "$norito" "$tmp/graphs" < "$tmp/names" > "$tmp/actual"
    diff -u "$tmp/expected" "$tmp/actual"
    while read -r name pin; do
        digest=${pin#sha256:}
        file=$tmp/graphs/$digest.json
        actual=$({ printf 'makoto.core.v1\000'; cat "$file"; } | hash)
        test "$actual" = "$digest"
    done < "$tmp/expected"
    # A conflicting graph in an existing review directory must survive.
    dir=$tmp/conflict-$kind
    mkdir "$dir"
    printf 'existing graph\n' > "$dir/$digest.json"
    reject review "$norito" "$dir" < "$tmp/names"
    printf 'existing graph\n' | cmp - "$dir/$digest.json"
    # Unreached declarations have no influence. Different roots of the
    # same document do not share canonical table numbers.
    "$tool" model "$norito" 44 > "$tmp/start"
    cmp "$tmp/start" "$tmp/graphs/82c47e1a601822e31d8bcb7756ace8354aee906d4a4c820b9a3f78356d6d2f1e.json"
    "$tool" measure "$norito" 154 > "$tmp/length"
    grep -Eq '^sha256:[a-f0-9]{64} 2$' "$tmp/length"
    reject measure "$norito" 44
    reject digest "$norito" 0
    reject digest "$norito" 4294967296
    reject digest "$norito" 44 extra
    reject vector-model "$norito" 4294967296
    reject vector-digest "$norito" 44 extra
    for name in exact preview; do
        "$tmp/lower-$kind" tone "$name" < "$tmp/in" > "$tmp/$name"
        "$tool" measure "$tmp/$name" 0 > "$tmp/$name.count"
    done
    grep -Fxq 'sha256:93c6c8fc34b62baa39d7354d73043154a93a806e75bdfcbe4934483ba9ad9313 2' "$tmp/exact.count"
    grep -Fxq 'sha256:224a92ac83509d7cdbce568d076ba5c430048fc2179d5f105af10188bc90072a 4' "$tmp/preview.count"
    "$tool" digest "$tmp/exact" 0 > "$tmp/pin"
    sh "$here/pair-check.sh" "$tool" "$tmp/preview"

    # Two call sites share one function ID, and each incurs its full
    # cost. Repeated doubling crosses the per-row limit after 20 levels.
    jq '.fns[0].locals += [.fns[0].locals[1]] |
        .fns[0].body |= [.[0],(.[0]|.kind.Call.dst=2),(.[1]|.kind.Return.value.Copy=2)]' \
        "$tmp/preview" > "$tmp/twice"
    "$tool" measure "$tmp/twice" 0 | grep -Eq ' 7$'
    for depth in 20 21; do
        jq --argjson depth "$depth" '.fns as $f |
            .fns = ([range($depth) as $i | $f[0] |
                (.body[0,1].kind.Call.callee.Fn) = ($i+1)] + [$f[1]])' "$tmp/twice" > "$tmp/deep"
        if [ "$depth" = 20 ]; then
            "$tool" measure "$tmp/deep" 0 | grep -Eq ' 5242877$'
        else
            reject measure "$tmp/deep" 0
        fi
    done

    # Relocations, site numbers, spans, parameter names, unused helpers
    # and ghost code cannot change the executable projection. The erased
    # body is not sufficient to count raw interpreter steps.
    jq '.fns[0].name = {module:"renamed",name:"read"} |
        .fns[0].body[0].site = 7 | .fns[0].body[0].span = {file:9,lo:1,hi:5} |
        .fns[0].locals |= [{ty:"MathInt",ghost:true}] + . |
        .fns[0].params[0].local = 1 | .fns[0].params |= [{local:0,mode:"Ghost"}] + . |
        .fns[0].body[0].kind.Let.dst = 2 | .fns[0].body[0].kind.Let.rv.Load.local = 1 |
        .fns[0].body[1].kind.Return.value.Copy = 2 |
        .fns[0].body |= [{kind:{Ghost:{Assume:{prop:{kind:{Bool:true},ty:"Bool"}}}}}] + . |
        .fns |= [{test:true,effects:["Io"]}] + .' "$tmp/exact" > "$tmp/moved"
    "$tool" digest "$tmp/moved" 1 | cmp "$tmp/pin" -
    reject measure "$tmp/moved" 1
    jq '.fns[1].body[2].kind.Return.value.Copy = 0' "$tmp/moved" > "$tmp/erased"
    reject digest "$tmp/erased" 1
    jq '.types[0].Struct.fields |= reverse' "$tmp/exact" > "$tmp/swap"
    different "$tmp/swap"
    jq '.fns[0].body[0].kind.Let.rv.Load.proj[1].Field = 1' "$tmp/exact" > "$tmp/peak"
    different "$tmp/peak"
    # Bodies and targets in untaken arms still belong to the closure.
    jq '.fns[0].body |= [{kind:{If:{cond:{Const:{Bool:false}},then_block:[.[0]],else_block:[]}}}] + .' \
        "$tmp/preview" > "$tmp/branch"
    "$tool" digest "$tmp/branch" 0 > "$tmp/changed"
    "$tool" digest "$tmp/preview" 0 > "$tmp/preview.pin"
    if cmp -s "$tmp/changed" "$tmp/preview.pin"; then exit 1; fi
    reject measure "$tmp/branch" 0
    jq '.fns[0].body[0].kind.If.then_block[0].kind.Call.callee.Fn = 7' "$tmp/branch" > "$tmp/dangling"
    reject model "$tmp/dangling" 0
    reject vector-model "$tmp/dangling" 0
    jq '.fns[0].body[0].kind.Call.callee.Fn = 0' "$tmp/preview" > "$tmp/loop"
    "$tool" model "$tmp/loop" 0 > "$tmp/back-edge"
    jq -e '(.fns|length)==1 and .fns[0].body[0].kind.Call.callee.Fn == 0' "$tmp/back-edge" >/dev/null
    reject measure "$tmp/loop" 0
    for edit in '.fns[1].effects = ["Io"]' '.fns[1].partial = true' '.fns[1].test = true' \
        '.fns[1].intrinsic = "ReadByte"' '.fns[1].body = null' \
        '.fns[0].body[0].kind.Call.args = [{Scratch:1}]' \
        '.fns[0].body[0].kind = {Spawn:{}}' '.fns[1].locals[0].ty = "MathNat"' \
        '.types[1].Struct.fields[4].ty.Struct = 7' '.fns[0].body[0].kind.Call.dst = 2'
    do
        jq "$edit" "$tmp/preview" > "$tmp/bad"
        reject digest "$tmp/bad" 0
        reject vector-digest "$tmp/bad" 0
    done
    sed 's/"test":false/"test":true,"test":false/' "$tmp/exact" > "$tmp/duplicate"
    reject model "$tmp/duplicate" 0
    reject model "$tmp/link" 0
    reject account "$tmp/exact" "$tmp/preview" "$tmp/bad"
done

# Check all four command adapters against the locked Reading library, including
# the actual emitted functions. Do not charge the original forwarding body.
export MAKOTO_TOOLS="$tools"
export MAKOTO_BIT_TREE_CHECKED="$MEMORY_ARRAY_TOOLS/checked"
export MAKOTO_MEMORY_CHECKED="$MEMORY_ARRAY_TOOLS/checked"
export MAKOTO_DISCOVER_CHECKED="$MEMORY_ARRAY_TOOLS/checked"
export MAKOTO_REPRESENTATION_CHECKED="$MEMORY_ARRAY_TOOLS/checked"
for mode in bit_tree memory discover representation; do
    sh "$here/../$mode/learn.sh" "$fixture" --item tone::exact --as tone::preview \
        --samples 512 --max-error 0 --measure-core --out "$tmp/$mode"
    jq -e '.teacher_model == "sha256:93c6c8fc34b62baa39d7354d73043154a93a806e75bdfcbe4934483ba9ad9313"
        and .validation.teacher_steps == 10240 and .validation.candidate_steps == 10240
        and .validation.inputs == 5120 and .validation.exact == 5120' "$tmp/$mode/learn.json" >/dev/null
    cmp "$fixture/src/tone.spec.mkt" "$tmp/$mode/src/tone.spec.mkt"
done
cmp "$tmp/bit_tree/src/tone.mkt" "$tmp/memory/src/tone.mkt"
cmp "$tmp/bit_tree/src/tone.mkt" "$tmp/discover/src/tone.mkt"
cmp "$tmp/bit_tree/src/tone.mkt" "$tmp/representation/src/tone.mkt"
jq '.validation | del(.teacher_steps,.candidate_steps)' "$tmp/bit_tree/learn.json" > "$tmp/panels"
"$tool" account "$tmp/exact" "$tmp/preview" "$tmp/panels" > "$tmp/forwarding"
grep -Fq '"teacher_steps":10240,"candidate_steps":20480' "$tmp/forwarding"
for edit in '.inputs -= 1' '.training.exact -= 1' '.max_error = 1' \
    '.random_holdout.inputs = 4095' '.teacher_steps = 0' '.candidate_steps = 0'
do
    jq "$edit" "$tmp/panels" > "$tmp/bad"
    reject account "$tmp/exact" "$tmp/preview" "$tmp/bad"
done
# An unsupported teacher can still be learned without cost accounting.
# When the user requests it, require the full evidence before publication.
mkdir -p "$tmp/other/src"
cp "$fixture/Kamotsu.toml" "$tmp/other/"
cp "$fixture/controls.mkt" "$tmp/other/src/tone.mkt"
cp "$fixture/controls.spec.mkt" "$tmp/other/src/tone.spec.mkt"
if sh "$here/../bit_tree/learn.sh" "$tmp/other" --item tone::combine --as tone::alternate \
    --samples 512 --max-error 0 --measure-core --out "$tmp/rejected" > "$tmp/out" 2> "$tmp/err"
then exit 1; fi
test ! -e "$tmp/rejected"
test ! -s "$tmp/out"
grep -Fq 'unsupported or ambiguous record reader' "$tmp/err"
echo 'Both compilers matched all 11 reviewed Norito graphs. All four fitted libraries matched the Reading identity and step totals.'
