#!/bin/sh
# Exercise the profile, dispatch and whole-emission comparisons offline.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    bin="$dir/compiler_views"
    sh "$here/../../toolchain.sh" "${MAKOTO_DRIVER:?set MAKOTO_DRIVER to the self-hosted package driver}" "$here" "$bin"
else
    bin=$(CDPATH="" cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$dir"
reject() {
    rc=0
    "$bin" "$@" >out 2>err || rc=$?
    test "$rc" = 1
    test ! -s out
    test "$(cat err)" = 'invalid compiler observations'
}
digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64
    else shasum -a 256 "$1" | cut -c1-64
    fi
}

printf 'return zcbz31;' >first
printf 'return  zcbz31;' >spaces
printf 'return zcbz32;' >renamed
printf 'return zghz32;' >changed
test "$("$bin" category first first)" = '"identical"'
test "$("$bin" category first spaces)" = '"lexical"'
test "$("$bin" category first renamed)" = '"renumbered"'
test "$("$bin" category first changed)" = '"other"'
reject category first absent

cat >stock <<'C'
int zA(void) {
  return zcbz31 + zcbz32;
}
int z__Decode(void) {
  return 3;
}
int z__DecodeExecute(void) {
  return 1;
}
int zOld(void) {
}
C
sed 's/cbz31/cbz33/;s/return 3/return  3/;s/return 1/return 2/;s/zOld/zNew/' stock >model
echo '{"helpers":{"0":["zA"]}}' >bindings
test "$("$bin" inventory bindings stock model)" = '{"old":4,"fresh":4,"removed":["zOld"],"added":["zNew"],"groups":{"dispatch":{"lexical":1},"helpers":{"renumbered":1}},"definitions":{"zA":"renumbered","z__Decode":"lexical","z__DecodeExecute":"other"},"totals":{"lexical":1,"renumbered":1,"other":1}}'
echo '{"helpers":{"0":["zOld"]}}' >bad
reject inventory bad stock model
echo '{"helpers":{"0":["z__Decode"]}}' >bad
reject inventory bad stock model
cat model model >bad
reject inventory bindings stock bad

printf 'theorem ok : True := by trivial\n' >lean
hash=$(digest lean)
printf '{' >files
printf '{"dispatch":{"calls":2},"probe":{"harness":"old","runs":4},"modules":{"extra":"ignored"' >prior
i=1
while [ "$i" -le 67 ]; do
    if [ "$i" -gt 1 ]; then printf ',' >>files; fi
    printf '"Module%s":"theorem ok : True := by trivial\\n"' "$i" >>files
    printf ',"Module%s":"%s"' "$i" "$hash" >>prior
    i=$((i+1))
done
echo '}' >>files
echo '}}' >>prior
echo '{"calls":2}' >stats
echo '{"runs":4,"harness":"new"}' >probe
"$bin" modules prior stats files >hashes
test "$(grep -o "$hash" hashes | wc -l)" -eq 67
"$bin" dispatch prior stats files probe model >dispatch
grep -q "$(digest model)" dispatch
"$bin" archived prior stats files probe model dispatch >again
cmp dispatch again
sed 's/Module4":"/Module4":" /' files >bad
reject modules prior stats bad
echo '{"calls":1}' >bad
reject dispatch prior bad files probe model
echo '{"runs":5,"harness":"new"}' >bad
reject dispatch prior stats files bad model
reject archived prior stats files probe stock dispatch

echo '{"exports":{"z":0},"model":"old"}' >exports
echo '{"model":"new","exports":{"z":0}}' >report
test "$("$bin" exports exports report)" = '{"exports":{"z":0},"model":"new"}'
echo '{"exports":{"z":1}}' >bad
reject exports exports bad

parent=ab457ba8338739e152a52cc057c2b1f256776736fba93196a8bc6d40ac839748
derived=dfca2f7acb0fdc5a834a1008ea01697594e09b8db6a576d56fbb6d264025e887
printf '{"inputs":{"armv9.c":"%s","monitor":1}}' "$parent" >build
printf '{"model_sha256":"%s","runtime_sources":{},"observation_sources":{},"profile":"regenerated"}' "$parent" >versions
echo '{"steps":4}' >actual
sed 's/}$/,"steps":4}/' versions >expected
echo '{"steps":3}' >changed
for profile in fixed no-fold corrected; do
    identity=$(digest model)
    if [ "$profile" = corrected ]; then identity=$derived; fi
    printf '{"armv9.c":"%s","monitor":1}' "$identity" >files
    "$bin" prepare "$profile" "$identity" build files >again
    cmp files again
    sed 's/monitor":1/monitor":0/' files >bad
    reject prepare "$profile" "$identity" build bad
    "$bin" observed "$profile" "$identity" expected versions actual >saved
    if [ "$profile" = corrected ]; then
        grep -q "$parent" saved
        grep -q runtime_sources saved
    else
        test "$(cat saved)" = "{\"model_sha256\":\"$identity\",\"profile\":\"$profile\",\"steps\":4}"
    fi
    "$bin" replay "$profile" "$identity" expected versions actual saved >again
    cmp saved again
    "$bin" saved "$profile" "$identity" expected saved >again
    cmp saved again
    reject observed "$profile" "$identity" expected versions changed
    reject replay "$profile" "$identity" expected versions actual changed
    reject saved "$profile" "$identity" expected changed
done
reject prepare corrected "$parent" build files
reject prepare unknown "$derived" build files

echo '{"helpers":["zA"]}' >selected
"$bin" selected selected stock model >part
grep -Fq '"definitions":{"zA":"renumbered"}' part
"$bin" complete selected stock model >full
grep -Fq '"z__Decode":"lexical"' full
echo '{"helpers":["zA","zA"]}' >bad
reject selected bad stock model
echo '{"helpers":["zOld"]}' >bad
reject complete bad stock model
printf 'unit zf()\n{\n}\n' >body
test "$("$bin" index body)" = '{"zf":[0,13]}'
cat body body >bad
reject index bad
printf 'x/*a*/ + "x y"' >body
printf '\nx\n+\n"x y"\n' >want
"$bin" tokens body >got
cmp want got
echo '{"x":"y"}' >map
printf 'y/*a*/ + "x y"' >want
"$bin" rename map body >got
cmp want got
printf 'case_3 + zfooshadowz31 + zcbz31' >left
printf 'case_3 + zfooshadowz32 + zcbz31' >right
test "$("$bin" mapping left right)" = '{"zfooshadowz31":"zfooshadowz32"}'
conflict() {
    printf '%s\n' "$1" >left
    printf '%s\n' "$2" >right
    rc=0
    "$bin" mapping left right >got 2>err || rc=$?
    test "$rc" = 1
    test ! -s got
    grep -Fq "$3" err
}
conflict 'case_1+case_2' 'case_1+case_1' 'captured name'
conflict 'case_1+case_1' 'case_1+case_2' 'inconsistent name'
conflict 'case_1' 'cleanup_1' 'different generated name family'
conflict 'x' 'y' 'different tokens'

cat >metadata <<'JSON'
{"calls":{"zdecode_zz":["g",1],"zother":["g",2]},"groups":["g"],
 "reached":{"decoder":{"1":"decode_z"},"execution":{"3":"exec_z"}},
 "helpers":["a"],"profiles":["b"]}
JSON
"$bin" targets metadata >targets
grep -Fq '"decoders":["zdecode_zz"]' targets
grep -Fq '"instructions":["zexec_zz"]' targets
sed 's/"g",1/"g",7/' metadata >bad
reject targets bad
echo '{"issued":{"old":"a"},"current":{"new":"b"}}' >table
echo '{"new":"b"}' >current
test "$("$bin" readers table current)" = '{"old":"a"}'
echo '{"new":"c"}' >bad
reject readers table bad

# Pin both the serialized bytes and the only permissible substitution.
echo '{"files_sha256":{"run":"ok"},"readers_sha256":{"old":"a"}}' >issued
echo '{"files_sha256":{"run":"ok"},"readers_sha256":{"new":"b"}}' >local
printf '%s' "$(digest issued)" >pin
"$bin" issued table current issued pin >got
test "$(cat issued)" = "$(cat got)"
"$bin" current table current local pin >got
test "$(cat local)" = "$(cat got)"
reject current table current issued pin
reject issued table current local pin
for pair in "issued issued" "current local"; do
    set -- $pair
    reject "$1" table bad "$2" pin
    sed 's/"ok"/"stale"/' "$2" >changed
    reject "$1" table current changed pin
    sed 's/^{/{"extra":1,/' "$2" >changed
    reject "$1" table current changed pin
    cp "$2" changed
    echo >>changed
    reject "$1" table current changed pin
done
echo 'Checked C inventories, 67 module hashes, probes, exports and three continuous profiles.'
