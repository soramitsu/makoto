#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ] || [ "$1" = --lean ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/exception_classes
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
    shift
fi
reference=
if [ "$#" -gt 0 ]; then
    [ "$#" = 3 ] && [ "$1" = --lean ] || exit 1
    lean_bin=$(CDPATH='' cd -- "$2" && pwd)
    reference=$(CDPATH='' cd -- "$3" && pwd)
fi
cd "$dir"
reject() {
    rc=0
    "$bin" "$@" >out 2>err || rc=$?
    test "$rc" = 1
    test ! -s out
}
matches() {
    test "$(shasum -a 256 "$1" | cut -d' ' -f1)" = "$2"
}
gzip -dc "$here/observations.json.gz" >fixture
jq -jr '.base' fixture >base
jq -jr '.code' fixture >code
jq -c '.fail' fixture >assertion
"$bin" tags base code assertion >tags
matches tags 558578eef90f198e8393f5e897c1d8a4d165f1b5b4774a7010d41cbb3a009300
jq -c '.[0]' tags >source-tags
jq -c '.[1]' tags >c-tags
for n in 32 64; do
    jq -jr ".source.AArch${n}_ExceptionClass" fixture >"sail$n"
    jq -jr ".bodies.zAArch${n}_ExceptionClass" fixture >"body$n"
    jq -c ".program.zAArch${n}_ExceptionClass" fixture >"steps$n"
    "$bin" sail "$n" source-tags "sail$n" >"source$n"
    "$bin" c "$n" c-tags "steps$n" >"c$n"
    cmp "source$n" "c$n"
done
jq -cs '{zAArch32_ExceptionClass:{sail:.[0],c:.[1]},zAArch64_ExceptionClass:{sail:.[2],c:.[3]}}' \
    source32 c32 source64 c64 >classifiers
"$bin" lean classifiers >declarations
matches declarations e3745a036ed7bde99b2fd9f5300b09bcb6eb027dc5f0b8bac63e2fc5f5d8b023
"$bin" edits body32 body64 >edits
matches edits 41e4466d8545171fce4a2116ea211adb63b415a62389283924850c5320ba9d1f
echo 'Matched 41 tags, 61 rules, both fallback assertions and three adjustments in each extraction.'

# Each projected edit comes from independently parsing one changed C body.
for i in 0 1 2 3 4 5 6 7 8; do
    jq -ec --slurpfile raw edits --argjson i "$i" '.edits[$i] |
        select(.[0:2]==$raw[0][$i][0:2]) | .[2]' fixture >changed
    case "$i" in
        0|3|4|8) n=32 ;;
        *) n=64 ;;
    esac
    case "$i" in
        0) expected=80352768802118147cf9c2c3a362777362de97631384fb3ef5957e79156bb9ff ;;
        1) expected=dda9c6bc9d7cc08e6d227ce29247c87ce7cdf5b61aca86fc237837b404a15757 ;;
        4) expected=ec42cc995acb6f36bfffe4194bd349a6909c670d432aac196edeba65c5b71dd9 ;;
        5) expected=2fa047ea7a10277e59667699e4518a62b68f1089adb970d84fdbcc5f357c2342 ;;
        6) expected=bad810bbd76b8f42889923c00edf27e2e5d0159804d5bf8a39d60ecbd17e5d07 ;;
        2) expected='origin negation' ;;
        3) expected='selector common join' ;;
        7) expected='fallback' ;;
        8) expected='EC result component' ;;
    esac
    case "$i" in
        2|3|7|8)
            reject c "$n" c-tags changed
            test "$(cat err)" = "$expected" ;;
        *)
            "$bin" c "$n" c-tags changed >other
            matches other "$expected"
            if [ -n "$reference" ]; then
                jq -c --arg key "zAArch${n}_ExceptionClass" --slurpfile val other \
                    '.[$key].c=$val[0]' classifiers >"variant$i"
            fi ;;
    esac
done
sed 's/Exception_SupervisorCall/Exception_HypervisorCall/' base >bad
reject tags bad code assertion
sed 's/UINT64_C(0b10)/UINT64_C(0b11)/' code >bad
reject tags base bad assertion
jq -c '.[1][1][2][2][0][1]="true"' assertion >bad
reject tags base code bad
sed 's/Unreachable()/NoOp()/' sail32 >bad
reject sail 32 source-tags bad
sed 's/il_is_valid : bool = true/il_is_valid : bool = false/' sail64 >bad
reject sail 64 source-tags bad
jq -c '.[0][2][1][1]="other"' steps64 >bad
reject c 64 c-tags bad
jq -c '.[1][-1][1][2][1][2][0][1]="9"' steps32 >bad
reject c 32 c-tags bad
jq -c '.zAArch32_ExceptionClass.c[1][0][0]="unknown"' classifiers >bad
reject lean bad
echo 'Preserved nine historical C edits and rejected eight additional input changes.'

# The optional kernel check uses authenticated reference modules for
# the wrapper semantics. It makes no assumption about an installed cache.
if [ -n "$reference" ]; then
    export PATH="$lean_bin:$PATH" LEAN_PATH="$PWD" LEAN_NUM_THREADS=1
    "$lean_bin/lean" --version | grep -F 'version 4.30.0' >/dev/null
    build() {
        "$lean_bin/lean" -j1 -s262144 -M3000 -DwarningAsError=true -o "$1.olean" "$1.lean"
        "$lean_bin/leanchecker" "$1"
    }
    for name in TopControl TopWrappers TopPaths TopRepair TopCorrected; do
        cp "$reference/$name.lean" .
        matches "$name.lean" "$(jq -er --arg name "$name" '.modules[$name]' "$here/../top_depth.json")"
        build "$name"
    done
    for name in TopDepth RuntimeWidth RuntimeClasses; do
        cp "$here/../$name.lean" .
        build "$name"
    done
    module() {
        printf 'import RuntimeClasses\nnamespace NiuePay.TopControl\nset_option autoImplicit false\n'
        cat "$1"
        cat <<'LEAN'

namespace Live
theorem table32 : cAArch32_ExceptionClass = sailAArch32_ExceptionClass := by rfl
theorem table64 : cAArch64_ExceptionClass = sailAArch64_ExceptionClass := by rfl
#print axioms table32
#print axioms table64
end Live
end NiuePay.TopControl
LEAN
    }
    module declarations >Classes.lean
    build Classes >log
    for n in 32 64; do
        grep -Fx "'NiuePay.TopControl.Live.table$n' does not depend on any axioms" log
    done
    for i in 0 1 4 5 6; do
        "$bin" lean "variant$i" >negative
        module negative >Wrong.lean
        rc=0
        "$lean_bin/lean" -j1 -s262144 -M3000 -DwarningAsError=true Wrong.lean >failure 2>&1 || rc=$?
        test "$rc" = 1
        case "$i" in
            0|4) n=32 ;;
            *) n=64 ;;
        esac
        line=$(grep -n "^theorem table$n " Wrong.lean | cut -d: -f1)
        grep -F "Wrong.lean:$line:" failure | grep -F 'Tactic `rfl` failed' >/dev/null
        test "$(grep -c 'error:' failure)" = 1
    done
    echo 'Lean checked both table equalities and refuted all five changed definitions.'
fi
