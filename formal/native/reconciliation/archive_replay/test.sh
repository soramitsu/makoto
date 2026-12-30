#!/bin/sh
# Repeat the recorded requests of the archive host and compare each answer
# or refusal. Then check the options that the host refuses.
set -eu
# Outside POSIX mode bash clears errexit inside a command substitution.
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
# Bash 3.2 leaves an EXIT trap with status 0 after a failed ${name:?}.
# Only a run that reaches its end may report success.
finished=
trap 'status=$?; rm -rf "$dir"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/archive_replay
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$dir"
gzip -dc "$here/requests.tar.gz" | tar xf -
accepted=0 refused=0
while read -r code expected request; do
    set --
    for word in $request; do set -- "$@" "$(echo "$word" | sed 's/^@/docs\//')"; done
    status=0
    "$bin" "$@" >out 2>reason || status=$?
    test "$status" = "$code" || { echo "status $status for $request" >&2; exit 1; }
    if [ "$code" = 0 ]; then
        cmp "docs/$expected" out
        accepted=$((accepted+1))
    else
        test ! -s out
        cmp "docs/$expected" reason
        refused=$((refused+1))
    fi
done <cases.tsv
test "$accepted $refused" = "$(cat counts)"

invalid() {
    status=0
    bash "$here/../lifetime_archive.sh" "$@" >out 2>reason || status=$?
    test "$status" = 2 && test ! -s out && grep -q '^usage: ' reason
}
invalid
invalid --stage capture
invalid --archive series --stage acquire
invalid --archive series --stage capture --replay file
invalid --archive series --stage refill --generator file
invalid --archive series --stage push --compiled file
invalid --archive series --stage bridge --drops file
invalid --archive series --independent
invalid --archive series --stage projection --controls
invalid --archive series --controls
echo "archive replay passed ($accepted answers, $refused refusals)"
finished=yes
