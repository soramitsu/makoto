#!/bin/sh
# End-to-end replay of the Ciborium source model. When called by the kit
# test, use the exact proof that was just verified in both build modes.
set -eu
export LC_ALL=C
d=$1
driver=$2
root=$3/libraries/ciborium
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
pin=$here/source-pinned/ciborium-v42.pin
previous=$here/source-pinned/ciborium-v41.open
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-addends.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
"$driver" lock "$root" > "$work/lock"
cmp "$work/lock" "$3/locks/ciborium"
check=source-model-selections-v42
if [ "$#" -eq 3 ]; then
    wire=$work/proof
    "$d" issue-model-selections-v42 "$root" "$pin" > "$wire"
    for action in build build-checked; do
        "$d" "$check" "$root" "$pin" "$wire" "--$action" > "$work/verified.c"
        "$driver" "$action-locked" "$root" "$work/lock" > "$work/locked.c"
        cmp "$work/verified.c" "$work/locked.c"
        "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types -DMAKOTO_TEST "$work/verified.c" -o "$work/test"
        "$work/test"
    done
else
    wire=$4
fi

# All ordinary and published goals have the same identities. Compare
# the complete list against the independent S0 Ciborium release.
test "$(wc -l < "$wire")" -eq 724
test "$(grep -c '"profile":"makoto-model-selection/42","method":[1-9][0-9]*}$' "$wire")" -eq 724
awk -F '"' '$8 != $16 {exit 1} {print $12, $8}' "$wire" > "$work/ordered"
test "$(shasum -a 256 < "$work/ordered" | cut -c1-64)" = d72c23ae620612dff6c31dc4863ab04220752f44c49aa20ddb457e9b7260fd98
awk -F '"' '/"method":101[0-5]}$/ {print "open", $12}' "$wire" > "$work/new"
cmp "$work/new" "$previous"
sed -n 's/.*"method":\(101[0-5]\)}$/\1/p' "$wire" > "$work/witnesses"
printf '%s\n' 1010 1011 1012 1010 1011 1013 1014 1014 1015 | cmp - "$work/witnesses"

refuse() {
    status=0
    "$d" "$@" > "$work/refused" 2> "$work/err" || status=$?
    test "$status" = 1
    test ! -s "$work/refused"
}
refuse source-model-selections-v41 "$root" "$pin" "$wire"
sed '1s/"method":/"method":0/' "$wire" > "$work/bad"
refuse "$check" "$root" "$pin" "$work/bad" --build-checked
sed 's/"method":1010}/"method":1011}/' "$wire" > "$work/bad"
refuse "$check" "$root" "$pin" "$work/bad" --build

# Keep all definitions and the full statements for the nine previously
# open obligations. These diagnostic subsets have no build authority.
"$d" export-model-v1 "$root" "$pin" --ordinary > "$work/archive"
test "sha256:$(shasum -a 256 < "$work/archive" | cut -c1-64)" = "$(cut -d' ' -f4 "$pin")"
tr '\000\n' '\n\037' < "$work/archive" > "$work/rows"
tr '\n\037' '\000\n' < "$work/rows" | cmp - "$work/archive"
awk 'NR == FNR {want[$2] = 1; next}
     FNR == 1 {print; next}
     FNR % 2 == 0 {keep = ($0 in want)}
     keep {print}' "$previous" "$work/rows" > "$work/subset"
test "$(wc -l < "$work/subset")" -eq 19
coverage() {
    tr '\n\037' '\000\n' < "$1" > "$work/bytes"
    digest=$(shasum -a 256 < "$work/bytes" | cut -c1-64)
    status=0
    "$d" "archive-coverage-v$2" "$work/bytes" "$digest" > "$work/report" || status=$?
    test "$status" = "$3"
    grep -q "^total $4 .* open $5$" "$work/report"
}
coverage "$work/subset" 244 3 9 9
grep '^open ' "$work/report" | cmp - "$previous"
coverage "$work/subset" 246 0 9 0
for item in 'conditional_payloads 2' 'conditional_successes 2' 'conditional_errors 1' \
    'ordered_addends 1' 'guarded_progress 2' 'transferred_fields 1'; do
    grep -q " $item " "$work/report"
done

# Reverse every newly discharged proposition, preserving premises.
awk -F '\037' 'BEGIN {OFS=FS} NR > 1 && NR % 2 == 1 {
    if (substr($NF,1,2)=="  ") $NF="  ¬(" substr($NF,3) ")"
    else $NF="¬(" $NF ")"
} {print}' "$work/subset" > "$work/negated"
coverage "$work/negated" 246 3 9 9
grep '^open ' "$work/report" | cmp - "$previous"

# Remove one necessary premise per statement. A tautology keeps
# the original row numbers intact.
awk -F '\037' 'BEGIN {OFS=FS; split("31 24 61 48 61 28 122 120 13", missing, " ")}
    NR > 1 && NR % 2 == 1 {
        row=missing[(NR-1)/2]
        if (index($(row+1), "  (h" row " : ") != 1) exit 1
        $(row+1)="  (h" row " : (0 : Int) = (0 : Int)) →"
    }
    {print}' "$work/subset" > "$work/weaker"
coverage "$work/weaker" 246 3 9 9
grep '^open ' "$work/report" | cmp - "$previous"

# Keep the six conditional goals but alter their declarations.
awk -F '\037' 'BEGIN {OFS=FS}
    NR == 1 {
        found = 0
        for (i=1; i<NF; i++) {
            if (index($i, "def m_cbor.sf_arg_value ")==1) {
                $(i+1)="  (102 : Int)"; found++
            }
            if (index($i, "def m_cbor.sf_be_value ")==1) {
                $(i+1)="  (101 : Int)"; found++
            }
            if (index($i, "def m_cbor.sf_head_ok ")==1) {
                $(i+1)="  (x0_at = (7 : Int))"; found++
            }
        }
        if (found != 3) exit 1
    }
    NR <= 13 {print}' "$work/subset" > "$work/bad-definitions"
coverage "$work/bad-definitions" 246 3 6 6
head -n 6 "$previous" > "$work/six"
grep '^open ' "$work/report" | cmp - "$work/six"

# Rebind the source and all twelve changed goal identities after
# reversing the returned argument equality.
badroot=$work/altered
cp -R "$root" "$badroot"
sed 's/it\.arg == arg_value(data@, at as int)/it.arg != arg_value(data@, at as int)/' "$root/src/cbor.mkt" > "$badroot/src/cbor.mkt"
badpin=$here/source-pinned/ciborium-altered-v42.pin
"$driver" lock "$badroot" > "$work/altered.lock"
test "$(cut -d' ' -f2 "$work/altered.lock")" = "$(cut -d' ' -f3 "$badpin")"
sed \
    -e 's/sha256:e133d89d765eeef1eecf7395aef4fc889715b2fc3a15ef824af9c68baec46319/sha256:3bda3724c8b25529eb936342e31b198ad0c90f3c189086215cbc5cbb6d5cfdf2/g' \
    -e '113s/sha256:3ca98fbc3c53e098ce7f07c9b81dfb07b7669885496bf1606b04e7df245de312/sha256:228933e7cb4558476969410615bfef1cb5b28dfaf6625de493e45c929aee61de/g' \
    -e '114s/sha256:35fca21309c0086521f24062700f7e7bfb92149d8044338ebd2d8234b952d1f8/sha256:05f27324b8fbd1632db4a04dc0876d64857269f164e7ea2b34851901e7b7eb92/g' \
    -e '115s/sha256:feda9e782d81f91c2777b2d8c1d8f777b830ed98593c2d360f398c45023e4e0d/sha256:f4fd0605251db6986b0215d6bbf9ffe7a2bbf6a8088d5ce102287128d24b7d92/g' \
    -e '116s/sha256:3d053938a89b9cd69d6b60753ec19e595e4cff8ae695e225033ad5831e395804/sha256:d344dbe916cfa0da0a06ff98ec5361db8a5ea779fc9873d1036c559e60c1b91d/g' \
    -e '117s/sha256:a5b77ffceb750b95b3e35eaabbdfe1ccb70acb8ae6f8023c22eb5f3f5bbf4207/sha256:b1ad5890957fd48359ade61f3648508a6aad3992e30de5961dfd78ff54c97e85/g' \
    -e '118s/sha256:711d20058b108a01af28a73171e617742e098cb9d326ca51ac1b6b3c549d2a3d/sha256:fff08be27e9610b353fdfc9e2a25903feae72e7e3251fc6b01740ed55a3319c7/g' \
    -e '119s/sha256:2009bbc4a2612f7a4edd38e792822cfdd2b4ef8c93277c463eca15d5a8ac0ead/sha256:7e8be767f7ce96f7fb3d86d7e0edd45ef3979a77232dc74bf4b492524f11c70d/g' \
    -e '120s/sha256:d23fa86e5a2a5b372b53f09eb2a5176936c2876315b67abad107702ad2018ac8/sha256:e3dcb4f8cefb89467d11b29c24f3da6ce9614671979f7a96e5fc878f21b57bbb/g' \
    -e '571s/sha256:7ea79c9fafb7634bc9849d5c4e69f5b23026f7086ec0024ca8a8b23d892e72aa/sha256:dc39d183c1cee40c662ff86747c2fe1d8b6d066f18aac021be42b97883f8f7e7/g' \
    -e '572s/sha256:a1230f1ca9e3e39c52cc01fb9b9d0bbdd7a4008a102b6838dbd389901bb3e5cd/sha256:642a82f21521cc2bdf0d93dc4175e2fe179756e76e38b1b8eed5a6bcb2a7e813/g' \
    -e '577s/sha256:40c1ba0ecd0e6f98b03e17acb27f9d02675590186fef9e5f8748d0d326b2b7de/sha256:969dedea923648504d825515b0e164ce48cb1c5ed6d6b8f94aa7dd8fd8ebfb2f/g' \
    -e '582s/sha256:0c6549375fee0dac0582b637ba5b0b0d28e63bdf30ff794949a3726577c99f8d/sha256:a02bd9a1ffa4804007895877d5dcb5936b1d896e72a929caed18291daacc293a/g' \
    "$wire" > "$work/rebound"
test "$(grep -c '3bda3724c8b25529eb936342e31b198ad0c90f3c189086215cbc5cbb6d5cfdf2' "$work/rebound")" -eq 724
awk -F '"' '$8 != $16 {exit 1} {print $12, $8}' "$work/rebound" > "$work/altered-ids"
test "$(shasum -a 256 < "$work/altered-ids" | cut -c1-64)" = 5323dcfdc77acb15afe6b8e726bc26c7fcab5410fdff3275d247edf31af4bbc3
"$d" export-model-v1 "$badroot" "$badpin" --ordinary > "$work/altered-archive"
test "sha256:$(shasum -a 256 < "$work/altered-archive" | cut -c1-64)" = "$(cut -d' ' -f4 "$badpin")"
refuse "$check" "$badroot" "$badpin" "$work/rebound" --build-checked
echo 'Verified 724 Ciborium statements and rejected negated claims, weakened premises, changed predicates, a false source postcondition and invalid selections.'
