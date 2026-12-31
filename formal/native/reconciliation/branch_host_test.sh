#!/bin/sh
# A control counts a changed input as refused only if a Makoto reader
# refused it. Give branch_refused a reader that answers, refuses, is
# missing, crashes, is stopped from outside or ends without a reply, and
# steps that fail before the reader starts. All readers are stand-ins.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
[ "$#" = 0 ] || { echo 'usage: branch_host_test.sh' >&2; exit 2; }
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
finished=
temporary=$(mktemp -d)
temporary=$(CDPATH='' cd -- "$temporary" && pwd -P)
trap 'status=$?; rm -rf "$temporary"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
cd "$temporary"
mkdir readers
cat >readers/stand-in <<'EOF'
#!/bin/sh
case $1 in
answer) echo reply ;;
refuse) echo 'different tokens' >&2; exit 1 ;;
quiet) exit 1 ;;
usage) exit 2 ;;
crash) kill -SEGV $$ ;;
loop) (sleep 1; kill -TERM $$) & while :; do :; done ;;
empty) exit 0 ;;
partial) echo half; exit 1 ;;
esac
EOF
chmod +x readers/stand-in
cat >caller <<'EOF'
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$1 work=$PWD/work PROOF_READERS=$PWD/readers MAKOTO_DRIVER=/nonexistent/driver
. "$here/proof_host.sh"
. "$here/branch_host.sh"
reader() { proof_call "$work/reply" stand-in "$1"; }
second() { reader answer; reader "$1"; echo after; }
copied() { cp "$work/nothing" "$work/changed"; reader refuse; }
joined() { { printf head; cat "$work/nothing"; } >"$work/changed"; reader refuse; }
unwritable() { proof_call "$work/nothing/reply" stand-in refuse; }
absent() { proof_call "$work/reply" absent refuse; }
query() { jq -c .missing.key "$work/nothing" >"$work/changed"; reader refuse; }
invalid() { jq 'invalid(' /dev/null; }
branch_refused "$2" "$3"
echo "outcome $outcome"
# The next control starts afresh.
branch_refused reader answer
[ "$outcome" = 0 ]
EOF

# trial EXPECTED COMMAND ARGUMENT ; EXPECTED is 0, 1 or stop.
trials=0
trial() {
    for shell in $shells; do
        rm -rf work
        mkdir work work/tmp work/readers
        status=0
        "$shell" caller "$here" "$2" "$3" >said 2>why || status=$?
        if [ "$1" = stop ]; then
            [ "$status" != 0 ] && [ ! -s said ] && [ -s why ]
        else
            [ "$status" = 0 ] && [ "$(cat said)" = "outcome $1" ]
        fi || { echo "wrong outcome: $shell $2 $3 status $status" >&2; cat said why >&2; exit 1; }
        trials=$((trials+1))
    done
}
shells=sh
if command -v bash >/dev/null; then shells='sh bash'; fi
for command in reader second; do
    trial 0 "$command" answer
    trial 1 "$command" refuse
    trial 1 "$command" quiet
    for kind in usage crash loop empty partial; do trial stop "$command" "$kind"; done
done
for command in copied joined unwritable absent query invalid; do trial stop "$command" refuse; done
echo "checked $trials controls"
finished=yes
