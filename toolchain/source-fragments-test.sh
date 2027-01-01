#!/bin/sh
# Segment updates, Option transfers and independent checks on Torii.
set -eu
export LC_ALL=C
d=$1
driver=$2
kit=$3
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
pins=$here/source-pinned
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-fragments.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
model=source-model-v46
issue=issue-model-selections-v46
check=source-model-selections-v46

refuse() {
    expected=$1
    shift
    status=0
    "$d" "$@" > "$work/out" 2> "$work/err" || status=$?
    if [ "$status" != "$expected" ] || [ -s "$work/out" ]; then
        cat "$work/err" >&2
        echo "Expected refusal $expected without output from $*" >&2
        exit 1
    fi
}

# Compare ordered identities with independent S0 releases. The selection
# methods and all requested compiler outputs are checked separately.
verify_package() {
    source=$1
    name=$2
    count=$3
    pin=$pins/$name.pin
    wire=$work/$name.wire
    "$driver" lock "$source" > "$work/lock"
    refuse 3 source-model-candidate-v45 "$source" "$work/lock"
    grep -Fxq "open $4" "$work/err"
    "$d" source-model-candidate-v46 "$source" "$work/lock" > "$work/candidate"
    cmp "$pin" "$work/candidate"
    "$d" "$model" "$source" "$pin" > "$work/report"
    grep -Fxq "$count source model obligations verified, including 0 checked weakenings." "$work/report"
    "$d" "$issue" "$source" "$pin" > "$wire"
    test "$(wc -l < "$wire")" -eq "$count"
    test "$(grep -c '"profile":"makoto-model-selection/46","method":[1-9][0-9]*}$' "$wire")" -eq "$count"
    awk -F '"' '$8 != $16 {exit 1} {print $12, $8}' "$wire" > "$work/goals"
    test "$(shasum -a 256 < "$work/goals" | cut -d' ' -f1)" = "$5"
    "$d" "$check" "$source" "$pin" "$wire" > "$work/replayed"
    grep -Fxq "$count declared library source proofs independently replayed." "$work/replayed"
    for action in build build-checked; do
        "$d" "$check" "$source" "$pin" "$wire" "--$action" > "$work/verified.c"
        "$driver" "$action-locked" "$source" "$work/lock" > "$work/locked.c"
        cmp "$work/verified.c" "$work/locked.c"
        "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types -DMAKOTO_TEST "$work/verified.c" -o "$work/test"
        "$work/test"
    done
    refuse 1 source-model-selections-v45 "$source" "$pin" "$wire"
    sed '1s/"method":/"method":0/' "$wire" > "$work/malformed"
    if cmp -s "$wire" "$work/malformed"; then exit 1; fi
    refuse 1 "$check" "$source" "$pin" "$work/malformed" --build
}

verify_package "$pins/fragments" fragments 70 'fragments::gather#s6.invariant_preserved.2' 7a0a6390ea462e507569b7fca685f3bb5ea2a73066d98995d9bd03ba38d7577b

# Two preservation conditions have multiple proofs. Exercise each of
# the six methods directly and try a different selector on each row.
sed \
    -e '32s/"method":[0-9]*}/"method":1050}/' \
    -e '35s/"method":[0-9]*}/"method":1051}/' \
    -e '38s/"method":[0-9]*}/"method":1052}/' \
    -e '45s/"method":[0-9]*}/"method":1053}/' \
    -e '49s/"method":[0-9]*}/"method":1054}/' \
    -e '50s/"method":[0-9]*}/"method":1055}/' \
    "$wire" > "$work/explicit"
wire=$work/explicit
"$d" "$check" "$source" "$pin" "$wire" > "$work/replayed"
grep -Fxq '70 declared library source proofs independently replayed.' "$work/replayed"
for edit in '32s/1050}$/1051}/' '35s/1051}$/1050}/' '38s/1052}$/1053}/' '45s/1053}$/1052}/' '49s/1054}$/1055}/' '50s/1055}$/1054}/' ; do
    sed "$edit" "$wire" > "$work/crossed"
    if cmp -s "$wire" "$work/crossed"; then exit 1; fi
    refuse 1 "$check" "$source" "$pin" "$work/crossed" --build
done

# Freshly bind all 31 changed identities to the false loop invariant.
badroot=$work/altered
cp -R "$source" "$badroot"
sed 's/dest\[start + p\] == a\[p\]/dest[start + p] != a[p]/' "$source/src/fragments.mkt" > "$badroot/src/fragments.mkt"
other=$pins/fragments_wrong.pin
"$driver" lock "$badroot" > "$work/changed.lock"
test "$(cut -d' ' -f2 "$work/changed.lock")" = "$(cut -d' ' -f3 "$other")"
sed \
    -e 's/sha256:4458c7e8b3bc74065bd835d4a4d774efd98bd1ff6e57768dee887cbf0e616481/sha256:8d6a1612edec69558a4bbddb25eb9a17a85687d3d5130e8ddb184c54412067cb/g' \
    -e '16s/sha256:d1ef88190eaa08799302735b0cb6d642ea943c9be77873a8187c65d8459999b2/sha256:5f4b74c296ecca3d7df8cee14386b53c19c1388dd6805b89305201dce1f1954b/g' \
    -e '17s/sha256:340bc9dd70f59ba2c697e1a1db8ce009eec5707685aca5b71d0b92cf3ed6983d/sha256:ffe1c53eb6bd5373252c21483f71e080a19c402d75d92a73aa307750c3533cc1/g' \
    -e '18s/sha256:cbf9ccd16a52232af7a35f3b4419872d794b558f75285abb9f48f71126e44bf5/sha256:595f081148e895050aa427a864591b19582b0537082acabcb1662b825d209b27/g' \
    -e '19s/sha256:785e8083eae1390b91222f36eb501a1854c1f20ed92765c69f6ea4cba91e70b9/sha256:e80caa93cf645ab83d5b6e90645bcc54d274d0f97f2aef9ddda745cea39884af/g' \
    -e '20s/sha256:22b870d3339970fd9101bea070743eb7585b80257d6bc8638037dcf9117ee5ae/sha256:a32e0fdfdce414dae6b34d48667951cdd47246310eb37e699dcc2e0f6c423b34/g' \
    -e '21s/sha256:22b870d3339970fd9101bea070743eb7585b80257d6bc8638037dcf9117ee5ae/sha256:a32e0fdfdce414dae6b34d48667951cdd47246310eb37e699dcc2e0f6c423b34/g' \
    -e '22s/sha256:fac4e815511c59deac9df3090f32ee6bc82700f1bafc40d4198f169024851a0b/sha256:35d4b199c7696c325439e6ec95b053670db076837532e1ace94e7677f7df5ccb/g' \
    -e '25s/sha256:c29bcd644f090635663aa44d4587d85ac6cc3804c7e041641e7a07df57c0517c/sha256:cf730333e62a0200c7ad3fb90d0af12aae20fd9e6bb66ff53dd9eb6092c73aa8/g' \
    -e '26s/sha256:bb43e2dfb734b32a6a8a6fdd14903fea0bcf628068d979187e4fb689754539c9/sha256:079ebeafcbee8e9de8a64ada264d946a8db90a78f5f1ce076b3063f25927aafe/g' \
    -e '27s/sha256:5ccddf2a6f0f34a0ef8ec72a39a8e259fa86c21ab35f7b693f97bf4b8eda7fc1/sha256:af70eaebf8e51347b29bb8da183f326536615ff44ba8037f2c219f46627adb3c/g' \
    -e '28s/sha256:b6850e39feaa07250424ccea2dcb035558412275d16be9ca9ea5134791dead41/sha256:101ff7f20117681e10c8ce247a90766c9654ea430e0e6b5fe5c815ea8a48adbb/g' \
    -e '29s/sha256:3beec2d8d01724805bb177b03f02b45c278b62153ec438dcd2ea53c78e93f60a/sha256:7e9c73f92621150a926515d1c03399b0256fc9ae393bd2aeae088878a54c7f0d/g' \
    -e '30s/sha256:ba13c9ebef3c74b1b90fac7ae17e4d7a2bf201e24db1427614aa4bb81e78a5ec/sha256:0fd574150d68b6c3fc7cc40e97ff56e61c792db6ac8fd6ff5aa87b045939a738/g' \
    -e '31s/sha256:16a095d2d25e0c9627ec2f6f16394e15ae9040cc3393d7fe2dd055ee0671e66c/sha256:50a38486c336d8245d007d2dae796c4da1327dc6f6dc0c6112ad05e9e41e914a/g' \
    -e '32s/sha256:3e3e55126c278f61a14832dbb475305396bfededeade5803be7d9ca6fcedad5a/sha256:f3e269ac1bd2c8f5a351f9aafbe1d227d5035b34e26c0f857594b26245ea0207/g' \
    -e '33s/sha256:53e5e16fb6ac8847407344b44e33323c22de9a3263e48411ed1c320c6424f854/sha256:9f297bed39c5b1bbb7b79e0550721590b88f10b2799bcd8242834ae427ad10e2/g' \
    -e '34s/sha256:5e02dc3e9ecb1a5573caf0ad60d88ff02d5973b6d994f9906efb959e3b049bb1/sha256:59500b1295378a86a12f9b19bf9c5ab555ceb02cf4b6abf7fe147d843f9e88bc/g' \
    -e '35s/sha256:7dd559ef0a408bd7b4a6c12015a93372b2013afd2875b89d5044d5207d8265e1/sha256:4cd281d4f513a505c48edb54da6acd4f51c5b6beebb84b6c712790a9a944b3a3/g' \
    -e '36s/sha256:522a6c0ba651d1c4c38011edb258d9907979f997cc53b95ed52536f4959e0a92/sha256:3066562ca55b9aac772546507ef6a28255a233f16ed24dcb8fa997d1e15e0ab3/g' \
    -e '37s/sha256:b29f2239884329c5565fb7d707d20170ea2c38577376fb28238df3d6b8aa7dab/sha256:2e6f6d931e8cb4b0db51b656b026ec3c0211ba6a4a39d5549dbb74a647c631ec/g' \
    -e '38s/sha256:65c5c6624f7d14b1cd1db99e79820ac30c38b07b4295bf218da20fba57c86d91/sha256:dea69bec00f0da6c69571f0be267b3bd0bf33c3125ee811764cb8469089487bd/g' \
    -e '39s/sha256:886efeda5ef8968c0e328bb72ec01725dcd49fca2a89dbccbaa614ba727671fd/sha256:092fafb06af4067b16c8726d858991739e7e526a5d339310bdd2d0faa0cb6c43/g' \
    -e '40s/sha256:8e219d3d09b0edcfb51b22561b126ab21390ff68fdcf25d47c0140efe2e6c843/sha256:a6c4e6ab9adf18fd94829a444d2f6977f02f9588ea8ffd40b7815fa6a4c2d15c/g' \
    -e '41s/sha256:3379525b2bba2e02ce46a31b1af9d1ffdba7ef4bfed1c9f50cda77d78647e603/sha256:e21565874ac4ac8bb321e8ec90e6e7cac70c405152c0f1e20b614c3f3508a519/g' \
    -e '42s/sha256:780f4edb0ef75e9e6a64f720044df82a637daabbbce3f25135943e81daad6f0a/sha256:1834c4dae0f0cab5641b2469c9dd5169aa298d33ca92e4c3b87d025e8d45064f/g' \
    -e '43s/sha256:fe623c7940f27cbbb60ea3731ad281da859f1c08ffb1ee8691e9934a0f828356/sha256:967afb4b2bd8f54f7081f2575c9fff78812e25115ed0965c7cb7101aa18faca0/g' \
    -e '44s/sha256:1736d1a508dd2021535128af4aed16d5d9a1408b3d0698db0bd7fe633cdd536c/sha256:1862f1170d73c06ac0584056e4606ea899b6c1a2383f6cea7555803f91f28126/g' \
    -e '45s/sha256:dbc9dec9e87de1d3c7d14f52f3ab800877d17a9a09a111d676e447c45260c7f6/sha256:e121176fffbefaa46634c2eb1ab9dadb8f07e4dd855ce5656726e68c615dba7a/g' \
    -e '46s/sha256:2ca53c0adc424d2989adab361a01c1df4c07ce58e3cec78ba90ce9c3f540f776/sha256:637dd31966392d4503e159a0c7f90e20d72d3f786d06ef1510717b7f39ee2c12/g' \
    -e '47s/sha256:c8bbb3569caf1cc0b857a3a084927e314827710d9476951a7271bccf341ae344/sha256:da456230590742668e5cedd7afe9904dbc0f46e79a831e2aa1773123aa163824/g' \
    -e '48s/sha256:86129fe4920a4f280362e106abc8afd769ff0fe02cdf27ee82e0473e773a5b53/sha256:a19621ab9fb795d70b2cf8b653fc5367821369442932f8711e13fc3d20ca1c86/g' \
    "$wire" > "$work/rebound"
test "$(grep -c 'sha256:8d6a1612edec69558a4bbddb25eb9a17a85687d3d5130e8ddb184c54412067cb' "$work/rebound")" -eq 70
awk -F '"' '$8 != $16 {exit 1} {print $12, $8}' "$work/rebound" > "$work/goals"
test "$(shasum -a 256 < "$work/goals" | cut -d' ' -f1)" = e6a4e6cdde2ead0f70b40a531b78ddc9fc57b0339b9871ae0de1e6ec3f24ce6b
refuse 3 "$model" "$badroot" "$other" --build
grep -Fxq 'open fragments::gather#s6.invariant_preserved.2' "$work/err"
refuse 1 "$issue" "$badroot" "$other"
refuse 1 "$check" "$badroot" "$other" "$work/rebound" --build-checked

# These diagnostic subsets of Torii carry no build authority.
root=$kit/libraries/iroha_torii_shared
pin=$pins/torii-v46.pin
previous=$pins/torii-v45.open
"$driver" lock "$root" > "$work/lock"
cmp "$work/lock" "$kit/locks/iroha_torii_shared"
"$d" export-model-v1 "$root" "$pin" --ordinary > "$work/archive"
test "sha256:$(shasum -a 256 < "$work/archive" | cut -c1-64)" = "$(cut -d' ' -f4 "$pin")"
tr '\000\n' '\n\037' < "$work/archive" > "$work/rows"
tr '\n\037' '\000\n' < "$work/rows" | cmp - "$work/archive"
awk 'NR == FNR {want[$2] = 1; next}
     FNR == 1 {print; next}
     FNR % 2 == 0 {keep = ($0 in want)}
     keep {print}' "$previous" "$work/rows" > "$work/subset"
test "$(wc -l < "$work/subset")" -eq 23
coverage() {
    tr '\n\037' '\000\n' < "$1" > "$work/bytes"
    digest=$(shasum -a 256 < "$work/bytes" | cut -c1-64)
    status=0
    "$d" "archive-coverage-v$2" "$work/bytes" "$digest" > "$work/report" || status=$?
    test "$status" = "$3"
    grep -q "^total $4 .* open $5$" "$work/report"
}
coverage "$work/subset" 252 3 11 11
grep '^open ' "$work/report" | cmp - "$previous"
coverage "$work/subset" 254 0 11 0
for item in 'prefix_updates 1' 'tail_updates 1' 'outside_updates 1' 'retained_ranges 1' \
    'optional_bounds 1' 'optional_ranges 1' 'aligned_refusals 2' 'optional_joins 3'; do
    grep -q " $item " "$work/report"
done

# Reverse every newly discharged proposition, preserving premises.
awk -F '\037' 'BEGIN {OFS=FS} NR > 1 && NR % 2 == 1 {
    if (substr($NF,1,2)=="  ") $NF="  ¬(" substr($NF,3) ")"
    else $NF="¬(" $NF ")"
} {print}' "$work/subset" > "$work/negated"
coverage "$work/negated" 254 3 11 11
grep '^open ' "$work/report" | cmp - "$previous"

# Remove one necessary premise per statement. A tautology keeps
# the original row numbers intact.
awk -F '\037' 'BEGIN {OFS=FS; split("11 12 53 54 55 55 9 35 41 24 18", missing, " ")}
    NR > 1 && NR % 2 == 1 {
        row=missing[(NR-1)/2]
        if (index($(row+1), "  (h" row " : ") != 1) exit 1
        $(row+1)="  (h" row " : (0 : Int) = (0 : Int)) →"
    }
    {print}' "$work/subset" > "$work/weaker"
coverage "$work/weaker" 254 3 11 11
grep '^open ' "$work/report" | cmp - "$previous"

# Change the actual predicates and offset function used in four proofs.
awk -F '\037' 'BEGIN {OFS=FS}
    NR == 1 {
        found = 0
        for (i=1; i<NF; i++) {
            if (index($i, "def m_frame.sf_offset ")==1) {
                $(i+1)="  (41 : Int)"; found++
            }
            # True weakens the prefix premise. Requiring all bytes to
            # match strengthens the copy postcondition. Setting wrote to
            # True would instead make that postcondition a tautology.
            if (index($i, "def m_payload.sf_wrote ")==1) {
                $(i+1)="  x0_before = x0_after"; found++
            }
            if (index($i, "def m_payload.sf_prefix ")==1) {
                $(i+1)="  True"; found++
            }
        }
        if (found != 3) exit 1
    }
    NR == 1 || (NR >= 12 && NR <= 19) {print}' "$work/subset" > "$work/changed"
coverage "$work/changed" 254 3 4 4
sed -n '6,9p' "$previous" > "$work/four"
grep '^open ' "$work/report" | cmp - "$work/four"
echo 'Replayed all 70 Fragments statements and 11 selected Torii goals, including failure checks for weakened and negated claims, changed definitions, a false invariant and invalid selections.'
