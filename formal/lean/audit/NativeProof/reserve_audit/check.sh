#!/usr/bin/env bash
# Run only in a disposable directory. Keep the generated and edited C
# sources separate from the translation and the evidence being checked.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
proof=$(dirname "$here")
root=$(cd "$proof/../../../.." && pwd -P)
usage() {
    echo "usage: $0 byte_reserve|wide_reserve|byte_copy --c FILE [--sanitize for wide_reserve]" >&2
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
cgen="$root/crates/makoto-cgen/src"
interp="$root/crates/makoto-interp/src"
intrinsics="$root/std/intrinsics.spec.mkt"
cd "$work"
ccflags=(-std=c11 -O2 -Wall -Wextra -Werror)
case $mode in
    layout)
        "$RESERVE_AUDIT" layout "$interp/layout.rs" "$cgen/layout.rs" "$root/crates/makoto-core/src/ty.rs"
        exit 0 ;;
    byte_reserve)
        "$RESERVE_AUDIT" byte_reserve process.c "$cgen/tasks.rs" "$cgen/emit_02.rs" \
            "$interp/builtins.rs" "$interp/layout.rs" "$interp/exec.rs" "$interp/sched.rs" \
            "$intrinsics" "$proof/ByteReserve.lean" "$proof/WideReserve.lean" \
            "$here/growth.c.in" "$here/decision.rs.in"
        cc "${ccflags[@]}" growth.c -o growth
        rustc --edition=2021 -Dwarnings decision.rs -o decision
        ./growth < c.rows > growth.out
        ./decision < rust.rows > decision.out
        "$RESERVE_AUDIT" outcomes growth.out decision.out
        echo "Checked 12739 byte reservation cases against process C and the Rust decision. Rejected 5 changed C helpers. Checked 11869 additional Rust layout cases."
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
        "$RESERVE_AUDIT" byte_copy process.c "$cgen/emit_02.rs" "$cgen/drop_glue.rs" "$interp/builtins.rs" "$intrinsics"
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
