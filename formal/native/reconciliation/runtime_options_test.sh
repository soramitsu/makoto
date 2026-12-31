#!/bin/sh
# Check how the closure and runtime drivers refuse incomplete options. The
# messages come from the Python drivers that they replace. No reader, archive
# or build is needed. Each command runs with sh and, if there is one, with
# bash.
# usage: runtime_options_test.sh
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/runtime_options.XXXXXX")
# macOS /bin/sh ends with status 0 after an unset variable when an EXIT trap
# is set. Only a run that reached its end counts as success.
finished=
trap 'status=$?; rm -rf "$tmp"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
unset PROOF_READERS
shells=sh
if command -v bash >/dev/null; then shells='sh bash'; fi
runs=0
while IFS='|' read -r driver words message; do
    set --
    for word in $words; do
        [ "$word" != DIR ] || word=$tmp
        set -- "$@" "$word"
    done
    for shell in $shells; do
        code=0
        KAMOTSU=/nonexistent "$shell" "$here/$driver.sh" "$@" >/dev/null 2>"$tmp/err" </dev/null || code=$?
        if [ "$code" != 2 ] || [ "$(tail -n 1 "$tmp/err")" != "$driver.sh: error: $message" ]; then
            echo "$shell $driver $words" >&2
            echo "expected status 2 and \"$message\", found $code and \"$(tail -n 1 "$tmp/err")\"" >&2
            exit 1
        fi
    done
    runs=$((runs+1))
done <<'REFUSALS'
closure_execution|--archive DIR|the following arguments are required: --packet, --arm, --effects, --concrete
closure_execution|--packet DIR --archive DIR|the following arguments are required: --arm, --effects, --concrete
closure_execution|--packet DIR --arm DIR --archive DIR|the following arguments are required: --effects, --concrete
closure_execution|--run-storage --packet DIR --arm DIR --archive DIR|the following arguments are required: --execution
closure_execution|--packet DIR --arm DIR --archive DIR --run-storage|the following arguments are required: --execution
closure_execution|--arm DIR --archive DIR --run-atomic-proof|the following arguments are required: --packet
closure_execution|--packet DIR --arm DIR --effects DIR --archive DIR --run-atomic|the following arguments are required: --execution
runtime_repair|--archive DIR|the following arguments are required: --evidence
runtime_repair|--evidence DIR|one of the arguments --out --archive is required
runtime_repair|--evidence DIR --archive|argument --archive: expected one argument
runtime_repair|--archive DIR --lean-bin DIR|the following arguments are required: --evidence
runtime_replay|--gmp DIR --out DIR --set concrete/scalar|the following arguments are required: --evidence
runtime_replay|--evidence DIR --out DIR --set concrete/scalar|the following arguments are required: --gmp
runtime_replay|--evidence DIR --gmp DIR --set concrete/scalar|the following arguments are required: --out
runtime_replay|--evidence DIR --gmp DIR --out DIR|the following arguments are required: --set
runtime_replay_packet|--archive DIR|the following arguments are required: --evidence
runtime_replay_packet|--evidence DIR|one of the arguments --out --archive is required
runtime_replay_packet|--archive DIR --runs DIR|the following arguments are required: --evidence
closure_execution||the following arguments are required: --packet, --arm, --effects, --concrete
closure_execution|--run-storage --run-atomic --packet DIR --arm DIR --archive DIR|argument --run-atomic: not allowed with argument --run-storage
closure_execution|--packet DIR --arm DIR --execution DIR --run-storage --out DIR --archive DIR|argument --archive: not allowed with argument --out
closure_execution|--packet DIR --arm DIR --effects DIR --concrete DIR --archive DIR --lean|unrecognized arguments: --lean
runtime_repair||the following arguments are required: --evidence
runtime_replay||the following arguments are required: --evidence, --gmp, --out, --set
runtime_replay_packet||the following arguments are required: --evidence
runtime_replay_packet|--evidence DIR --archive|argument --archive: expected one argument
REFUSALS
# --temp holds the temporary files, also where mktemp ignores TMPDIR.
for shell in $shells; do
    for option in "--temp $tmp/absent" "--temp=$tmp/absent"; do
        code=0
        # The option is two words or one.
        # shellcheck disable=SC2086
        "$shell" "$here/runtime_replay.sh" --evidence "$tmp" --gmp "$tmp" --out "$tmp" --set concrete/scalar $option \
            >/dev/null 2>"$tmp/err" || code=$?
        if [ "$code" != 1 ] || ! grep -Fq "$tmp/absent/" "$tmp/err"; then
            echo "$shell runtime_replay ignores $option, status $code $(cat "$tmp/err")" >&2
            exit 1
        fi
    done
done
echo "Refused $runs commands with $shells."
finished=yes
