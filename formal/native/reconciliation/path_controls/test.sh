#!/bin/sh
# Use the actual descriptor-relative reader and both independent RUP implementations.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/path_controls
else
    bin=$(CDPATH="" cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi

compiler=$(command -v "${KAMOTSU:-kamotsu}")
REAL_KAMOTSU=$(CDPATH='' cd -- "$(dirname "$compiler")" && pwd)/$(basename "$compiler")
HOST=$here/../path_evidence.py
ARCHIVE=$dir/retained
export REAL_KAMOTSU ARCHIVE
mkdir "$ARCHIVE"
cd "$dir"
"$bin" formula >problem
"$bin" proof >valid
"$bin" identity >expected
cp problem "$ARCHIVE/problem.cnf"
cp valid "$ARCHIVE/refutation.lrat"

# The first compiler invocation from replay occurs only after the
# archived proof and the regenerated formula are in a private directory.
# Replace both archive files before the real checker opens its inputs.
cat >replace <<'SH'
#!/bin/sh
set -eu
printf '%s' 'not the regenerated formula' >"$ARCHIVE/problem.cnf"
printf '%s' 'not the accepted proof' >"$ARCHIVE/refutation.lrat"
exec "$REAL_KAMOTSU" "$@"
SH
chmod +x replace
KAMOTSU="$dir/replace" python3 -B "$HOST" --problem problem --replay "$ARCHIVE" >actual
cmp expected actual
test "$(cat "$ARCHIVE/problem.cnf")" = 'not the regenerated formula'
test "$(cat "$ARCHIVE/refutation.lrat")" = 'not the accepted proof'

reject() {
    reason=$1
    shift
    if KAMOTSU="$REAL_KAMOTSU" python3 -B "$HOST" --problem problem "$@" >out 2>error; then
        echo "accepted changed proof input ($reason)" >&2
        exit 1
    fi
    test ! -s out
    grep -Fq "$reason" error
}
reject 'wrong formula' --replay "$ARCHIVE"
cp problem "$ARCHIVE/problem.cnf"
cert=$ARCHIVE/refutation.lrat
rm "$cert"
ln -s "$ARCHIVE/problem.cnf" "$cert"
reject 'invalid proof' --replay "$ARCHIVE"
rm "$cert"
mkfifo "$cert"
reject 'invalid proof' --replay "$ARCHIVE"
rm "$cert"
dd if=/dev/zero of="$cert" bs=1 seek=268435456 count=1 2>/dev/null
reject 'invalid proof' --replay "$ARCHIVE"
cp valid "$cert"
ln -s "$ARCHIVE" link
reject 'invalid proof directory' --replay link
touch "$ARCHIVE/extra"
reject 'unexpected proof data' --replay "$ARCHIVE"
rm "$ARCHIVE/extra"

# A solver exit of 20 must still yield a valid certificate. Never
# publish the generated directory if independent replay fails.
cat >solver <<'SH'
#!/bin/sh
set -eu
test "$1" = '-q' && test "$2" = '--lrat' && test "$3" = '--no-binary'
: >"$5"
exit 20
SH
chmod +x solver
reject 'no empty clause' --produce rejected --cadical "$dir/solver"
test ! -e rejected

# A prefix before the final row distinguishes truncation from emptiness.
printf '3 1 -1 0 0\n4 0 1 2 0\n' >"$cert"
KAMOTSU="$REAL_KAMOTSU" python3 -B "$HOST" --problem problem --replay "$ARCHIVE" --mutations >result
test "$(cat result)" = '["changed formula","empty proof","truncated proof","missing hints","missing hints (native)"]'
printf '3 1 -1 0 0\n' >unfinished
if "$bin" mutations problem unfinished >out 2>error; then exit 1; fi
test ! -s out
grep -Fxq 'expected final empty clause' error
echo 'Checked proof snapshots, rejected six file changes, an empty candidate and five replay edits.'
