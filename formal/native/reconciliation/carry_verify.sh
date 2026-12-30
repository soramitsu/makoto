#!/usr/bin/env bash
# Stage fresh Lean source and replay the same frozen release and tool pair.
set -euo pipefail
# shellcheck source=batch_sources.sh
source "$(dirname "$0")/batch_sources.sh"
usage() {
    echo 'usage: carry_verify.sh --base DIR --archive DIR --tools DIR --lean-bin DIR --output DIR'
    echo '                       [--mutations | --compare | --payment --carry DIR]'
}
bad() { usage >&2; exit 2; }
mode=carry archive='' original='' carry='' tools='' out='' lean=''
while (( $# )); do
    case $1 in
        -h|--help) usage; exit ;;
        --payment|--compare|--mutations)
            [[ $mode == carry ]] || bad
            mode=${1#--}
            shift
            continue ;;
        --*=*) set -- "${1%%=*}" "${1#*=}" "${@:2}" ;;
    esac
    [[ $# -ge 2 && $2 && $2 != --* ]] || bad
    arg=$2
    [[ $arg == /* ]] || arg=$PWD/$arg
    case $1 in
        --archive) archive=$arg ;;
        --base) original=$arg ;;
        --carry) carry=$arg ;;
        --tools) tools=$arg ;;
        --output) out=$arg ;;
        --lean-bin) lean=$arg ;;
        *) bad ;;
    esac
    shift 2
done
[[ $archive && $original && $tools && $out && $lean && -x $lean/lean && -x $lean/leanchecker ]] || bad
if [[ $mode == payment ]]; then [[ $carry ]] || bad; else [[ ! $carry ]] || bad; fi
[[ ! -e $out && ! -L $out ]] || bad

batch_init
bundle=$work/releases
dir=$work/proof
mkdir "$out" "$bundle" "$work/tools"
out=$(cd "$out" && pwd -P)
cp "$tools/kamotsu" "$tools/makotoc" "$work/tools/"
private_copy "$original" "$bundle/run"
if [[ $mode == payment ]]; then
    private_copy "$carry" "$bundle/carry"
    private_copy "$archive" "$bundle/pay-run"
else
    private_copy "$archive" "$bundle/carry"
fi
batch_suite "$mode" "$bundle" "$work/tools" "$dir" "$out"

if [[ $mode != compare ]]; then
    if [[ $mode == payment ]]; then
        set -- --variant payment --archive "$bundle/pay-run"
    else
        set -- --archive "$bundle/carry"
    fi
    export CLOSURE_CHECKS=$checks BASELINE_CHECKS=$baseline GOAL_TRANSITIONS=$transitions MACHO_IMAGE=$image
    bash "$here/carry_run.sh" "$@" --tools "$work/tools" --base "$bundle/run" \
        --output "$dir/replay" >"$work/verified"
fi
bash "$here/lean_schedule/compile.sh" "$dir" "$out" "$lean" "$schedule" '' ''
"$baseline" proof-report "$here" "$dir" "$out" >"$work/report"
cp "$work/report" "$out/report.json"
case $mode in
    compare) echo "Checked 18 modules $out/report.json" ;;
    payment) echo "Checked payment release and 25 Lean modules $out/report.json" ;;
    *) echo "Checked the carry release and both machines $out/report.json" ;;
esac
