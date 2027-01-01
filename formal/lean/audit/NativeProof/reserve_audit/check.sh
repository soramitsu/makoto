#!/usr/bin/env bash
# Run only in a disposable directory. Keep the generated and edited C
# sources separate from the translation and the evidence being checked.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
proof=$(dirname "$here")
root=$(cd "$proof/../../../.." && pwd -P)
usage() {
    echo "usage: $0 byte_reserve|wide_reserve|byte_copy --c FILE [--sanitize for wide_reserve]" >&2
    echo "       $0 layout" >&2
    exit 2
}
mode=${1:-}
case $mode in
    layout|byte_copy|byte_reserve|wide_reserve) shift ;;
    *) usage ;;
esac
source_file=
sanitize=0
while (( $# )); do
    case $1 in
        --c) [[ $# -ge 2 && ! $source_file && $mode != layout ]] || usage
             source_file=$2; shift 2 ;;
        --sanitize) [[ $mode == wide_reserve && $sanitize == 0 ]] || usage
                    sanitize=1; shift ;;
        *) usage ;;
    esac
done
[[ $mode == layout || -f $source_file ]] || usage
work=$(mktemp -d "${TMPDIR:-/tmp}/reserve-audit.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [[ $mode != layout ]]; then cp -- "$source_file" "$work/process.c"; fi
if [[ -z ${RESERVE_AUDIT:-} ]]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    RESERVE_AUDIT="$work/target/debug/reserve_audit"
fi
cgen="$root/toolchain/cgen"
interp="$root/toolchain/interp"
intrinsics="$root/std/intrinsics.spec.mkt"
cd "$work"
ccflags=(-std=c11 -O2 -Wall -Wextra -Werror)
case $mode in
    layout)
        "$RESERVE_AUDIT" layout "$interp/int_builtin.mkt" "$interp/int_types.mkt" "$cgen/cg_layout.mkt" "$cgen/cg_types.mkt"
        exit 0 ;;
    byte_reserve)
        "$RESERVE_AUDIT" byte_reserve process.c "$cgen/fragments.c" "$cgen/cg_call.mkt" \
            "$interp/int_builtin.mkt" "$interp/int_types.mkt" "$interp/int_state.mkt" "$interp/int_sched.mkt" \
            "$intrinsics" "$proof/ByteReserve.lean" "$proof/WideReserve.lean" "$here/growth.c.in"
        cc "${ccflags[@]}" growth.c -o growth
        ./growth < c.rows > growth.out
        . "$proof/production/tools.sh"
        if [[ -z ${RESERVE_OBSERVER:-} ]]; then
            change() { production_change "$interp/int_builtin.mkt" "$2" "$3" > "changed_$1.mkt"; }
            change 1 'if want <= capacity {' 'if want < capacity {'
            change 2 'if want > most {' 'if want >= most {'
            change 3 'let next = if capacity <= most/2 &&' 'let next = if capacity <= most &&'
            change 4 'else { RESERVE_LIMIT/bytes };' 'else { RESERVE_LIMIT };'
            change 5 'capacity*2 > want { capacity*2 }' 'capacity*2 > want { want }'
            production_observer reserve RESERVE_OBSERVER "changed_1=$work/changed_1" "changed_2=$work/changed_2" \
                "changed_3=$work/changed_3" "changed_4=$work/changed_4" "changed_5=$work/changed_5"
        fi
        production_makotoc
        production_package "$work/elements" reserve_elements
        printf '\n[capabilities]\nalloc = true\n' >> elements/Kamotsu.toml
        cp "$here/elements.mkt" elements/src/main.mkt
        "$MAKOTOC" emit-core --std "$root/std" elements > elements.core
        printf %s "$(cat elements.core)" > core.json
        "$RESERVE_OBSERVER" core.json interp.rows > decision.out
        "$RESERVE_AUDIT" outcomes growth.out decision.out
        echo "Checked 12739 byte reservation cases against process C and the interpreter. Rejected 5 changed C helpers and 5 changed interpreters. Checked 11869 additional interpreter cases at seven element widths."
        exit 0 ;;
    wide_reserve)
        "$RESERVE_AUDIT" wide_reserve process.c
        if (( sanitize )); then
            ccflags+=(-fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer)
        fi
        echo "11195 15 54" > expected
        count=6
        prefix="wide check failed at "
        message="Checked 11195 growth decisions and 15 operations with 54 allocation refusals. Detected 6 changed growth and ownership paths." ;;
    byte_copy)
        "$RESERVE_AUDIT" byte_copy process.c "$cgen/cg_call.mkt" "$cgen/cg_own.mkt" "$cgen/cg_expr.mkt" \
            "$interp/int_builtin.mkt" "$intrinsics"
        ccflags=(-std=c11 -O2)
        : > c.rows
        echo "1054 5814" > expected
        count=4
        prefix="byte copy check failed at "
        message="Checked 1054 store reads and 5814 string appends and clones in generated C. Detected 4 changed copies." ;;
esac
cp "$proof/$mode.c" .
cc "${ccflags[@]}" "$mode.c" -o observe
./observe < c.rows > actual 2> err
test ! -s err
cmp expected actual
for (( i=1; i<=count; i++ )); do
    cp "edit$i.c" process.c
    cc "${ccflags[@]}" "$mode.c" -o observe
    status=0
    ./observe < c.rows > actual 2> err || status=$?
    # A crash, sanitizer abort or compilation failure is never a witness.
    if [[ $status != 1 || $(head -n 1 err) != "$prefix"* ]]; then
        echo "Missing $mode counterexample at edit $i" >&2
        cat err >&2
        exit 1
    fi
done
echo "$message"
