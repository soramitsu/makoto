#!/usr/bin/env bash
# The Makoto supervisor orders work and owns completion and failure accounting.
# This host only runs argv vectors and reports each exit status in one pipe write.
set -euo pipefail
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd -P)
. "$here/runner/build.sh"
mode=$1
if [[ $mode = group ]]; then
    cat > "$tmp/input"
else
    cd "$here/../.."
    out=.lake/build/lib/lean/audit/NativeProof
    mkdir -p "$out"
    export LC_ALL=C
    shopt -s dotglob
    for src in "$here"/*.lean; do
        [[ -f $src ]] || continue
        file=${src##*/}
        if [[ $file = *[[:space:]]* || $file = .lean ]]; then
            echo "Invalid NativeProof module name" >&2
            exit 1
        fi
        printf '%s\n' "${file%.lean}"
    done > "$tmp/input"
fi
mkfifo "$tmp/events" "$tmp/plan"
size=$(wc -c < "$tmp/input")
"$NATIVE_PROOF_AUDIT" "$mode" "${MAKOTO_AUDIT_JOBS-1}" "$((size))" \
    < "$tmp/events" > "$tmp/plan" &
supervisor=$!
exec 3>"$tmp/events"
exec 4<"$tmp/plan"
cat "$tmp/input" >&3
complete=0
while IFS=' ' read -r action payload <&4; do
    case "$action" in
        O) printf '%s\n' "$payload" ;;
        E) printf '%s\n' "$payload" >&2 ;;
        S) printf '%s\n' "$payload"; complete=1 ;;
        J)
            id=${payload%% *}
            argc=${payload#* }
            argv=()
            for (( k = 0; k < argc; k++ )); do
                IFS= read -r -d '' arg <&4
                argv+=("$arg")
            done
            IFS= read -r tail <&4
            [[ -z $tail ]] || exit 1
            (
                status=0
                (exec -- "${argv[@]}" 3>&- 4<&- </dev/null) || status=$?
                printf '%s %s\n' "$id" "$status" >&3
            ) &
            ;;
        L)
            id=${payload%% *}
            name=${payload#* }
            (
                status=0
                (lean -DwarningAsError=true -o "$out/$name.olean" "$here/$name.lean" &&
                    leanchecker "audit.NativeProof.$name") 3>&- 4<&- </dev/null || status=$?
                printf '%s %s\n' "$id" "$status" >&3
            ) &
            ;;
        *) echo "Bad audit supervisor message" >&2; exit 1 ;;
    esac
done
exec 3>&- 4<&-
result=0
wait "$supervisor" || result=$?
wait
if [[ $result = 0 && $complete != 1 ]]; then
    echo "Missing completion from audit supervisor" >&2
    exit 1
fi
exit "$result"
