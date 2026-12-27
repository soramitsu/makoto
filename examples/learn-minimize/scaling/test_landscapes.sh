#!/bin/sh
# Compare all groupings, quantiles and lost hits against the original
# archives. Keep writes and malformed inputs in an isolated directory.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/check-landscapes.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cp -R "$here/landscape/src" "$here/landscape/Kamotsu.toml" "$tmp/"
"${KAMOTSU:-kamotsu}" --package "$tmp" build
cd "$tmp"
for file in landscapes-previous landscapes prefixes; do
    gzip -dc < "$here/regions/$file.csv.gz" > "$file"
done
check() {
    target/debug/landscape "$1" landscapes-previous "${2:-landscapes}" "${3:-prefixes}"
}
check 0 > family
check 1 > space
check 2 > axes
check 3 > summary
check 4 > losses
shasum -a 256 -c <<'HASHES'
07be06328ec52bb7f9682ba660653384026bb128a47c24298822725aae4cac67  family
b51655868cecaa3ce8ab98f18ee23cda664204712263ad7f98aefb2cbb2db69e  axes
090915865100645d6b2f3a8fb3bd7073026a620c31a7fdab7d0a3670d7781a9e  space
0e3c2e635cd16ce8fe5c1fd4a91b2fcc1a105a198d4f0cc668c08fe0f09921d4  summary
d9cbeb91419144f1fc57b2473710f39b4ce30fafed94fee73762e5d18a47a349  losses
HASHES
grep -qx 'fresh,all,90,current,1296,247,475,692,870,944,999,1046,250,275.48,37,242' summary
refuse() {
    if check 0 "$@" > /dev/null 2>&1; then
        echo 'unexpected success on altered archive' >&2
        exit 1
    fi
}
for change in '2d' '2p' '2s/,1024,2/,1024,1/' '2s/,1024,/,1025,/' \
    '2s/,4251852841083419648,/,340282366920938463463374607431768211455,/' \
    '2s/,3,8,9$/,3,8,/' '2s/,3,8,9$/,3,8,1025/' '2s/,3,8,9$/,3,9,8/' '3s/,2,38,38$/,2,37,38/'; do
    sed "$change" landscapes > bad
    refuse bad
done
for change in '2d' '2p' '2s/203,818/204,821/'; do
    sed "$change" prefixes > bad
    refuse landscapes bad
done
# Synthetic complete curves. In the first case the new search leads on
# call 3 and calls 10-899, then trails on calls 4-9 and 900-1024.
awk -F, 'NR==1 {print $0 ",curve"; next}
    {print $1 "," $2 "," $3 "," $4 "," $5 "," $6 ",1024,1000,100,4,900,,1:1 4:.5 900:.1"}' landscapes > a
sed '2s/100,4,900,,1:1 4:.5 900:.1/200,10,,,1:1 3:.7 10:.2/' a > b
target/debug/landscape 5 a b > computed
grep -qx 'tuning,sphere,u32,2,1,891,131' computed
for change in '2s/3:.7/3:1.1/' '2s/10:.2/11:.2/'; do
    sed "$change" b > bad
    if target/debug/landscape 5 a bad >/dev/null 2>&1; then exit 1; fi
done
echo 'landscape archive and curve checks passed'
