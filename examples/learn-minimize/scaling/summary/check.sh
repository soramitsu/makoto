#!/bin/sh
# SHA-256 of the original CSV reports, including header, row order,
# empty cells, decimal formatting and final newline. No COCO install.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd -P)
kamotsu=${KAMOTSU:-kamotsu}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/archive-parity.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
for pkg in ranges summary; do
    mkdir "$tmp/$pkg"
    cp -R "$here/$pkg/src" "$here/$pkg/Kamotsu.toml" "$tmp/$pkg/"
    "$kamotsu" --package "$tmp/$pkg" build
done
driver=$tmp/summary/target/debug/trial_summary
integer=$tmp/ranges/target/debug/range_summary
count=0
while read -r mode file expected; do
    gzip -cd < "$here/$file" > "$tmp/trials"
    case $mode in
        fixed) "$driver" "$tmp/trials" 0 1 33554430 ;;
        scaled) "$driver" "$tmp/trials" 1 1 33554430 ;;
        subset) "$driver" "$tmp/trials" 0 1 33521664 ;;
        partial) "$driver" "$tmp/trials" 0 0 33554430 ;;
        integer) "$integer" "$tmp/trials" ;;
    esac > "$tmp/report"
    actual=$(shasum -a 256 "$tmp/report")
    if [ "${actual%% *}" != "$expected" ]; then
        echo "summary mismatch for $file ($mode)" >&2
        exit 1
    fi
    count=$((count + 1))
done <<'ARCHIVES'
scaled adaptive/scaled.csv.gz 73548bca09b09cb7f48a35a1276059e160a38ed21042d3e59253936f4d2047e1
fixed adaptive/trials.csv.gz b1651426e8e9df2ddf979fb6733b500f1707baad37c29fcdff8c574d97a7590d
scaled baseline/scaled.csv.gz 3b3e40636a218c17c6de53a17c218a95af1e91ff33f3b9b8a73e52a5dc1f153c
fixed baseline/trials.csv.gz 99a3107f84cdfc679eab64adebb1c675203d40eb2db15c9973c0d6c0677910e2
scaled blended/scaled.csv.gz a469ec5d731e6a3db769bfd9c0cb0038530b488e7bd67cda9b551bc4721d7b7b
fixed blended/trials.csv.gz 76714dc7ce730611d120d9a87591985039fcf693f02e00f13798f3246238f818
scaled blocks/scaled.csv.gz 374a6641c366ae3fcc004e1db758588a31df06f429fc7d2d3eb3aab7a70e32df
fixed blocks/trials.csv.gz 59984287beb5bf2b54a9e707d556da5a86dd8a67ec57e18fdb4cc936f76fe5ef
subset trials.csv.gz fa623ecb8aacb91752fe93fe131a28115de94e568f71358f63c7daf0a70b6a9f
scaled projected/scaled.csv.gz d2838950f67f2589a3142fa213308a083e65d2e82c674389306667a4dd3bca01
fixed projected/trials.csv.gz e85628aaa474098e6340f4d0648ca6913c12630680030aca0a7663af30d2764b
integer ranges/trials.csv.gz 6e9873ac66be7d966fbc51324945e603b0fe6aff031f49ae580846c528628a0a
scaled ray/scaled.csv.gz 49589b747169457490542ffb2ca7c5a9d6b715496910966bc2571c10c9594460
fixed ray/trials.csv.gz dc7e6b4715d9a419ecbe592b02e025b221071977b7712e28da376190714dd6af
scaled recovery/scaled.csv.gz 8b4e5bc04c45df52fb6d849ca61a02f6a3f18188d06197d166f931144835833e
fixed recovery/trials.csv.gz 11c2463becef900c6af9a05b477aa3825eb60b0c51c0b5c5900a9c5c64f53110
scaled retraced/scaled.csv.gz ce6bbbf482b39abc46dc8622e1c5dc3e46a8271cd72f2309e110ba642cf05251
fixed retraced/trials.csv.gz 6477b5f968c650981a629f3d32c40636a68d8c2aba01bc7469f88b1028598f31
scaled scaled.csv.gz d4d0e5bc8b0b857ecdb2e594a597c9a2fe4a73d9b897d90d7edeeb8ed5c6fc8f
partial serial.csv.gz 6d070d25eaddbadae0c49927db6a3807c8474d038047da3b9149e8fd7350d676
fixed trials.csv.gz 4d3e04a31b2af4df2b240a2eadd78738e63c61864dedb995481fdd567cd6384d
scaled walsh/scaled.csv.gz 072f0b12699610042554e334faa30600a4e880e01200df881671d9539c041e17
fixed walsh/trials.csv.gz 38d49aae2d3a32fad8dd23ad1716969298ac917aa8f18730181a8999f49dccbc
ARCHIVES
echo "$count archive summaries matched byte for byte"

# Check paired membership and first-hit semantics independently of the
# golden outputs, including a correct hit paid on the very last call.
gzip -cd < "$here/trials.csv.gz" > "$tmp/trials"
head -7 "$tmp/trials" > "$tmp/one"
"$driver" "$tmp/one" 0 0 33554430 > /dev/null
head -6 "$tmp/one" > "$tmp/missing"
cat "$tmp/one" > "$tmp/duplicate"
tail -1 "$tmp/one" >> "$tmp/duplicate"
awk -F, -v OFS=, 'NR==2 {$17=1} {print}' "$tmp/one" > "$tmp/early"
awk -F, -v OFS=, 'NR==2 {$16=0} {print}' "$tmp/one" > "$tmp/gap"
for data in missing duplicate early gap; do
    if "$driver" "$tmp/$data" 0 0 33554430 >/dev/null 2>&1; then
        echo "accepted $data" >&2
        exit 1
    fi
done
gzip -cd < "$here/ranges/trials.csv.gz" > "$tmp/trials"
awk -F, -v OFS=, '$1=="needle" && $2=="8" && $3==18 && $4=="Random" && $5==90 {$10=""} {print}' \
    "$tmp/trials" > "$tmp/missing-last-hit"
if "$integer" "$tmp/missing-last-hit" >/dev/null 2>&1; then
    echo "accepted missing final hit" >&2
    exit 1
fi
echo "rejected five malformed archives"

# Exercise the last possible successful call and a full-cost miss on
# the original archive. Also check the widened unsigned boundary on an
# otherwise complete matrix, so unrelated missing rows cannot mask errors.
"$integer" "$tmp/trials" > "$tmp/range-report"
grep -qx 'needle,128,90,Makoto,64,0,0,0,64,256.00' "$tmp/range-report"
grep -qx 'all,all,90,Makoto,2496,771,1371,1668,828,113.46' "$tmp/range-report"
grep -q '^needle,8,18,Random,90,.*,256,256,256,0$' "$tmp/trials"
grep -q '^needle,128,18,Makoto,90,.*,256,256,,1$' "$tmp/trials"
awk -F, -v OFS=, '
    $1=="distance" && $2=="128" && $3==1 {
        $6="340282366920938463463374607431768211455"
        $7=($5==50?"170141183460469231731687303715884105727":($5==90?"34028236692093846346337460743176821145":"3402823669209384634633746074317682114"))
        $9=2; $10=2; $11=0
    }
    {print}' "$tmp/trials" > "$tmp/wide"
"$integer" "$tmp/wide" > /dev/null
for edit in '2d' '2p' '2s/,2,2,40$/,256,,40/' '2s/,2,2,40$/,255,,88/' \
    's/170141183460469231731687303715884105727/170141183460469231731687303715884105728/' \
    's/340282366920938463463374607431768211455/340282366920938463463374607431768211456/'; do
    sed "$edit" "$tmp/wide" > "$tmp/bad"
    if "$integer" "$tmp/bad" >/dev/null 2>&1; then
        echo "accepted malformed range matrix after $edit" >&2
        exit 1
    fi
done
if "$integer" "$tmp/trials" "$tmp/wide" >/dev/null 2>&1; then
    echo "accepted altered random control" >&2
    exit 1
fi
echo 'range matrix boundary and pairing checks passed'
