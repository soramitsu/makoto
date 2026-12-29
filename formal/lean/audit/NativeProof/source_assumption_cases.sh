#!/usr/bin/env bash
# Check the public compiler interface, including an independently verified
# release and every rejection of an executable containing assumptions.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
root=$(cd "$here/../../../.." && pwd -P)
usage() { echo "usage: $0 [--kamotsu PATH]"; }
compiler=
case "${1:-}" in
    --kamotsu) [[ $# == 2 && -n $2 ]] || { usage >&2; exit 2; }; compiler=$2 ;;
    -h|--help) usage; exit 0 ;;
    "") [[ $# == 0 ]] || { usage >&2; exit 2; } ;;
    *) usage >&2; exit 2 ;;
esac
. "$here/assumption_cases/build.sh"
failed=0
labels=
shopt -s nullglob dotglob
for i in {0..97}; do
    start_case "$i"
    action=$(cd "$pkg" && "$ASSUMPTION_CASES" install "$data" "$i")
    case "$action" in
        all|uses|positions)
            invoke 1 audit
            invoke 1 check
            if [[ $action != positions ]]; then
                invoke 1 build --release --native-proofs ${flags[@]+"${flags[@]}"}
                dir=$pkg/target/release
                files=("$dir"/*)
                if [[ -e $dir && ( ! -d $dir || ${#files[@]} -gt 0 ) ]]; then
                    echo "unexpected artifact after release refusal" >&2
                    exit 1
                fi
            fi ;;
        positive)
            invoke 0 audit
            invoke 0 check
            invoke 0 build --release --native-proofs ${flags[@]+"${flags[@]}"}
            release=$pkg/target/release/ledger-check
            invoke 0 verify "$release.ofuda" "$release" ${flags[@]+"${flags[@]}"}
            cp "$release" "$work/control"
            cp "$release.ofuda" "$work/control.ofuda"
            cp "$folder/build.log" "$folder/original.log"
            invoke 0 build --release --locked ${flags[@]+"${flags[@]}"}
            cmp "$release" "$work/control"
            cmp "$release.ofuda" "$work/control.ofuda"
            mv "$folder/original.log" "$folder/build.log" ;;
        open) invoke 0 audit; invoke 1 check ;;
        clean) invoke 0 audit; invoke 0 check ;;
        accepted|regression)
            # Report all ten compatibility regressions in a single run.
            ok=true
            if [[ $action == accepted ]]; then
                invoke 0 check && invoke 0 audit || ok=false
            else
                invoke 1 check || ok=false
            fi
            if ! "$ok" || ! "$ASSUMPTION_CASES" verify "$data" "$i" "$root/crates" "$folder"; then
                label=$("$ASSUMPTION_CASES" label "$data" "$i")
                echo "regression $label: NOT AS EXPECTED"
                if "$ok"; then cat "$folder"/*.log >&2; fi
                labels="${labels}${labels:+, }$label"
                failed=$((failed+1))
            fi
            continue ;;
        ordinary) invoke 0 check ;;
        restricted|blocked|profile) invoke 1 check ;;
        *) echo "unknown assumption fixture $i" >&2; exit 1 ;;
    esac
    if [[ $action == restricted ]]; then
        "$ASSUMPTION_CASES" verify "$data" "$i" "$root/crates" "$folder" > "$work/pair"
    else
        "$ASSUMPTION_CASES" verify "$data" "$i" "$root/crates" "$folder" ||
            { echo "assumption fixture $i failed" >&2; exit 1; }
        if [[ $action == ordinary ]]; then cat "$work/pair"; fi
    fi
    if (( i == 87 )); then
        echo 'All 5 profile refusals matched and each ordinary counterpart reached the ledger.'
    fi
done
echo 'The ledger listed exactly the 25 source assume sites and the Axiom item, alone and together;
check and native release builds refused all 27 variants. The assertion-only control
passed audit, check, a native release build and independent verification. The false assertion was
refused through the ledger and, without its assumption, as an open goal. All 8 restricted
positions with statement-free variants and 14 further restricted positions were refused
before the ledger with the named code; the ledger listed exactly the sites of all 16 further
executable position programs, and all 2 assume-free controls passed.'
if (( failed )); then
    echo "$failed of 10 front-end regressions differed from their expected outcome: $labels" >&2
    exit 1
fi
echo 'All 10 front-end regressions had their expected outcome.'
