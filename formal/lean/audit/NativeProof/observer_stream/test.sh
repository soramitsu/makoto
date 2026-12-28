#!/usr/bin/env bash
# Exercise the observer readers without building a C package.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/observer-stream.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [[ -z ${OBSERVER_STREAM:-} ]]; then
    cp -R "$here/"{Kamotsu.toml,src} "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build
    OBSERVER_STREAM=$work/target/debug/observer_stream
fi
cd "$work"
reject() {
    local rc=0
    "$OBSERVER_STREAM" "$@" > out 2> err || rc=$?
    test "$rc" -eq 1
    test ! -s out
    grep -qx 'invalid direct-table observer record' err
}

printf '0' > count
printf '{"calls":[],"cleanup":[[]],"payload_cleanup":[[]]}' > plan
printf '{"cleanup":[],"payload_cleanup":[]}\n' > owners
"$OBSERVER_STREAM" owners plan count > out
cmp owners out
printf 'B 384 30720\n' > arena
cat owners >> arena
printf '\1\1' > flags
printf '[384,[[]],[]]' > expected
"$OBSERVER_STREAM" arena arena owners flags > out
cmp expected out
printf '[]' > empty
"$OBSERVER_STREAM" answers empty empty > out
test ! -s out
printf '00' > count
reject owners plan count
sed 's/384/385/' arena > bad
reject arena bad owners flags
cp arena bad
printf 'D 1 00\n' >> bad
reject arena bad owners flags
printf '\1\2' > flags
reject arena arena owners flags

# Match one query and marker per row. These rows satisfy the wire
# contract alone. A projection needs the full direct trace as well.
printf '[' > expected
for n in {1..35}; do
    printf 'T %d 0 1 2\n' "$n" >> search
    if ((n > 1)); then printf ',' >> expected; fi
    printf '["T",%d,0,1,2]' "$n" >> expected
    printf 'U %d 0 Q\n' "$n" >> transfer
    printf 'Q %d 0 1 0 0 0\n' "$n" >> lookup
done
printf ']' >> expected
printf 'F 36 0 1 1 1 1\n' >> transfer
"$OBSERVER_STREAM" lines search > out
cmp search out
"$OBSERVER_STREAM" search search > out
cmp expected out
"$OBSERVER_STREAM" check transfer lookup > out
test ! -s out
reject project transfer lookup
for token in 01 +1 18446744073709551616; do
    sed "1s/1 2\$/$token 2/" search > bad
    reject search bad
done
for row in 'T 1  0 1 2\n' 'T 1 0 1 2\r\n' 'T 1 0 1 2'; do
    printf '%b' "$row" > bad
    reject lines bad
done
sed '1s/Q 1 0/Q 1 1/' lookup > bad
reject check transfer bad
sed '1s/Q/B/' transfer > bad
reject check bad lookup
sed '1d' transfer > bad
reject check bad lookup
echo 'Checked the zero-call arena, framing, 35 search rows and query markers'
