#!/bin/sh
# Check barrier encodings, C dataflow, runtime helpers and failure reports.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/barrier_group
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi

expect() {
    hash=$1
    shift
    "$bin" "$@" >out
    if command -v sha256sum >/dev/null; then actual=$(sha256sum out | cut -c1-64)
    else actual=$(shasum -a 256 out | cut -c1-64)
    fi
    test "$actual" = "$hash"
}

reject() {
    if "$bin" "$@" >out 2>err; then exit 1; fi
    test ! -s out
    test "$(cat err)" = 'invalid barrier proof'
}

cd "$dir"

expect aaa622cb5ae2314c1c3f348a03275564045d4c71990a4c5ddfe0204ee621c8dd examples
printf '%s' '{}' >empty
reject source empty
reject fixed empty
reject control empty
reject paired empty empty
reject requests empty
reject cases empty
reject emit empty
reject inspect empty empty empty
reject claims empty empty
reject report empty empty empty empty empty empty

cat >failure.c <<'C'
unit sail_assert(bool b, const_sail_string msg)
{
  if (b) return UNIT;
  fprintf(stderr, "Assertion failed: %s\n", msg);
  exit(EXIT_FAILURE);
}
C
cat >shift.c <<'C'
fbits safe_rshift(const fbits x, const fbits n)
{
  if (n >= 64) {
    return 0ul;
  } else {
    return x >> n;
  }
}
C
printf 'barrier\n' >barrier.sail
expect b3fe3ebd7d60a45474d11a34746c43fb4323464a895b0ac02e23049ec2991345 runtime failure.c shift.c barrier.sail
sed 's/EXIT_FAILURE/EXIT_SUCCESS/' failure.c >bad
reject runtime bad shift.c barrier.sail
sed 's/n >= 64/n > 64/' shift.c >bad
reject runtime failure.c bad barrier.sail

# The shared parser supplies the procedure signature, flattened code,
# token stream and first unread token. This body uses no HCR captures.
printf '%s' '0' >id
cat >body <<'JSON'
["unit","zexecute_aarch64_instrs_system_barriers_dmb",
 [["enum zMBReqDomain","zdomain"],["enum zMBReqTypes","ztypes"]],
 [["declare","zcbz38155","unit"],
  ["assign","zcbz38155",["call","zDataMemoryBarrier",[["var","zdomain"],["var","ztypes"]]],false],
  ["return",["var","zcbz38155"]],["return",["var","UNIT"]]],
 [],"<end>"]
JSON
expect a1449c448317873d91dfc38c4c93d45fcf9f83edfc9e4617dbe0215d9ec38c17 project id body
sed 's/enum zMBReqTypes/bool/' body >bad
reject project id bad
sed 's/"assign","zcbz38155"/"assign","have_exception"/' body >bad
reject project id bad
sed 's/"var","zdomain"/"var","zcbz38155"/' body >bad
reject project id bad
sed 's/"return",\["var","zcbz38155"\]/"jump",0/' body >bad
reject project id bad
sed 's/<end>/trailing/' body >bad
reject project id bad

printf '%s' '[2,3,5,7,11,13,17]' >rows
for n in 2 3 5 7 11 13 17; do
    printf 'BarrierEdits.lean:%s:60: error: Tactic `rfl` failed\n' "$n"
done >diagnostics
test "$("$bin" rejected rows diagnostics)" = ok
sed 's/:13:/:12:/' diagnostics >bad
reject rejected rows bad
sed 's/rfl/sorry/' diagnostics >bad
reject rejected rows bad
echo 'barrier_group checked the 100 words, C projection, ABI and liveness controls, runtime helpers and seven edit sites'
