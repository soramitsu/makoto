#!/bin/sh
# Use the actual descriptor-relative reader and both independent RUP implementations.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    bin="$dir/path_controls"
    sh "$here/../../toolchain.sh" "${MAKOTO_DRIVER:?set MAKOTO_DRIVER to the self-hosted package driver}" "$here" "$bin"
else
    bin=$(CDPATH="" cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi

# The host builds with KAMOTSU if it is set and with MAKOTO_DRIVER otherwise.
compiler=$(command -v "${KAMOTSU:-${MAKOTO_DRIVER:?set MAKOTO_DRIVER to the self-hosted package driver}}")
REAL_DRIVER=$(CDPATH='' cd -- "$(dirname "$compiler")" && pwd)/$(basename "$compiler")
HOST=$here/../path_evidence.sh
host() {
    used=$1
    shift
    if [ -n "${KAMOTSU:-}" ]; then KAMOTSU="$used" sh "$HOST" "$@"; else MAKOTO_DRIVER="$used" sh "$HOST" "$@"; fi
}
export PATH_CONTROLS="$bin"
ARCHIVE=$dir/retained
export REAL_DRIVER ARCHIVE
mkdir "$ARCHIVE"
# The replacement must occur at RUP build time.
unset MAKOTO_RUP_CHECK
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
exec "$REAL_DRIVER" "$@"
SH
chmod +x replace
host "$dir/replace" --problem problem --replay "$ARCHIVE" >actual
cmp expected actual
test "$(cat "$ARCHIVE/problem.cnf")" = 'not the regenerated formula'
test "$(cat "$ARCHIVE/refutation.lrat")" = 'not the accepted proof'
# The other cases need no new build.
MAKOTO_RUP_CHECK=$dir/rup_check
sh "$here/../../toolchain.sh" --checker "$here/../../rup_check" "$MAKOTO_RUP_CHECK"
export MAKOTO_RUP_CHECK

reject() {
    reason=$1
    shift
    if host "$REAL_DRIVER" --problem problem "$@" >out 2>error; then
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
"$bin" inventory "$ARCHIVE" problem.cnf refutation.lrat >/dev/null
if "$bin" inventory "$ARCHIVE" problem.cnf problem.cnf >/dev/null 2>&1; then exit 1; fi
mkdir "$ARCHIVE/nested"
"$bin" inventory "$ARCHIVE" nested problem.cnf refutation.lrat >/dev/null
reject 'unexpected proof data' --replay "$ARCHIVE"
rmdir "$ARCHIVE/nested"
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

cat >solve <<'SH'
#!/bin/sh
set -eu
cp valid "$5"
exit 20
SH
chmod +x solve
sh "$HOST" --problem problem --produce generated --cadical "$dir/solve" >actual
cmp actual expected
cmp problem generated/problem.cnf
cmp valid generated/refutation.lrat
reject 'cannot create proof directory' --produce generated --cadical "$dir/solve"
cmp valid generated/refutation.lrat

# A prefix before the final row distinguishes truncation from emptiness.
printf '3 1 -1 0 0\n4 0 1 2 0\n' >"$cert"
host "$REAL_DRIVER" --problem problem --replay "$ARCHIVE" --mutations >result
test "$(cat result)" = '["changed formula","empty proof","truncated proof","missing hints","missing hints (native)"]'
printf '3 1 -1 0 0\n' >unfinished
if "$bin" mutations problem unfinished >out 2>error; then exit 1; fi
test ! -s out
grep -Fxq 'expected final empty clause' error
echo 'Checked proof snapshots, rejected six file changes, an empty candidate and five replay edits.'
