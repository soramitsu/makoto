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
trap 'echo "stopped by a signal" >&2; exit 143' HUP INT TERM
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

# No call of the host may pass without an answer. The controls of bridge
# need one probe. The other calls are tried one by one in a private copy,
# which ends with a chosen step instead of the main part.
. "$here/../batch_paths/silent.sh"
private=$dir/private
mkdir "$private"
cp "$here/../lifetime_archive.sh" "$here/../reservation_host.sh" "$private/"
main=$(grep -n '^if (( controls )); then$' "$private/lifetime_archive.sh" | tail -n 1 | cut -d : -f 1)
head -n "$((main-1))" "$private/lifetime_archive.sh" >"$private/step.sh"
printf '%s\n' 'eval "$STEP" >"$work/step"' 'cat "$work/step"' 'echo done' 'finished=yes' >>"$private/step.sh"
grep -q '^replay_series() {$' "$private/step.sh"
echo '{"report":1}' >"$dir/report"
printf '#!/bin/sh\ncat "%s"\n' "$dir/report" >"$dir/host"
# The emitting host prints nothing. It writes two files.
cat >"$dir/emit" <<'S'
#!/bin/sh
while [ "$1" != --output ]; do shift; done
mkdir "$2"
echo "$SOURCES" | tr -d '\n' >"$2/sources"
echo '{}' >"$2/machine"
S
chmod +x "$dir/host" "$dir/emit"
quiet ARCHIVE_REPLAY "$bin"
quiet bridge_probe "$dir/host"
quiet projection_verify "$dir/emit"
quiet python "$dir/host"
cp "$dir/quiet/bridge_probe" "$private/bridge_probe.sh"
cp "$dir/quiet/projection_verify" "$private/projection_verify.sh"
export ARCHIVE_REPLAY="$dir/quiet/ARCHIVE_REPLAY" PYTHON="$dir/quiet/python" PROOF_SERIES=true
export CAPTURE_ROWS=true PROJECTION_INPUTS=true BRIDGE_CALLS=true MAKOTO_IMAGE_READER=true BOUNDARY_BINDINGS=true
export DOCS="$dir/docs" SOURCES='{}' STEP=''
silent 'sh bash' . "$private/lifetime_archive.sh" --stage bridge --archive series --controls
step() {
    STEP=$1
    silent 'sh bash' . "$private/step.sh" --stage lifetime --archive series
}
step 'agreed 3 files "$DOCS/4"'
step 'agreed 1 relocations "$DOCS/108" "$DOCS/42"'
step 'agreed 4 helper "$DOCS/48" "$DOCS/90"'
step '"$check" inventory capture "$DOCS/74" "$DOCS/75" "$DOCS/76"'
step 'size "$DOCS/107" .'
step '"$check" text "$DOCS/10" /0/0'
step 'compare "$DOCS/5" "$DOCS/6"'
step 'generated refill "" series "$work/new"'
step 'reply "$PYTHON" -OB projection.py'
# The record of a repeated run needs the metadata of the toolchain too. The
# host reports a difference with its own reason and any other fault as it is.
set -- $(awk '$1==0 && $3=="repeated" { print $4, $5, $6; exit }' cases.tsv | tr -d @)
[ "$#" = 3 ]
printf '#!/bin/sh\n[ "$1" = metadata ] || exit 1\ncat "%s"\n' "$dir/docs/$3" >"$dir/metadata"
chmod +x "$dir/metadata"
quiet CAPTURE_ROWS "$dir/metadata"
export CAPTURE_ROWS="$dir/quiet/CAPTURE_ROWS" RECORD="$dir/docs/$1" REPORT="$dir/docs/$2"
step 'repeated "$RECORD" "$REPORT" "different fresh probe"'
differs() {
    status=0
    STEP=$1 bash "$private/step.sh" --stage lifetime --archive series >out 2>reason || status=$?
    test "$status" = 1 && test ! -s out && test "$(cat reason)" = "$2"
}
differs 'repeated "$RECORD" "$DOCS/0" "different fresh probe"' 'different fresh probe'
differs 'repeated "$RECORD.missing" "$REPORT" "different fresh probe"' "cannot read $1.missing"
export CAPTURE_ROWS=true
# An empty text is an answer, and an empty file of the host is none.
echo '{"empty":""}' >"$dir/empty"
export EMPTY="$dir/empty"
STEP='"$check" text "$EMPTY" /empty'
test "$(bash "$private/step.sh" --stage lifetime --archive series)" = 'done'
silent 'sh bash' '^ARCHIVE_REPLAY select 1$' "$private/step.sh" --stage lifetime --archive series
STEP='generated refill "" series "$work/new"' SOURCES=''
status=0
bash "$private/step.sh" --stage lifetime --archive series >out 2>reason || status=$?
test "$status" = 1 && test ! -s out && test "$(cat reason)" = 'invalid proof observations'
echo "$(silenced) silent calls refused"
echo "archive replay passed ($accepted answers, $refused refusals)"
finished=yes
