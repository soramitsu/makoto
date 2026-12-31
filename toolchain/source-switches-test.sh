#!/bin/sh
# Conditional declarations, record reads and quantified frames.
set -eu
export LC_ALL=C
d=$1
driver=$2
kit=$3
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
pins=$here/source-pinned
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-switches.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
model=source-model-v37
issue=issue-model-selections-v37
check=source-model-selections-v37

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
    refuse 3 source-model-candidate-v36 "$source" "$work/lock"
    grep -Fxq "open $4" "$work/err"
    "$d" source-model-candidate-v37 "$source" "$work/lock" > "$work/candidate"
    cmp "$pin" "$work/candidate"
    "$d" "$model" "$source" "$pin" > "$work/report"
    grep -Fxq "$count source model obligations verified, including 0 checked weakenings." "$work/report"
    "$d" "$issue" "$source" "$pin" > "$wire"
    test "$(wc -l < "$wire")" -eq "$count"
    test "$(grep -c '"profile":"makoto-model-selection/37","method":[1-9][0-9]*}$' "$wire")" -eq "$count"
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
    refuse 1 source-model-selections-v36 "$source" "$pin" "$wire"
    sed '1s/"method":/"method":0/' "$wire" > "$work/malformed"
    if cmp -s "$wire" "$work/malformed"; then exit 1; fi
    refuse 1 "$check" "$source" "$pin" "$work/malformed" --build


    for method in 899 900 901 902 903 904 905 906 907 908 909 910 967 968; do
        sed '1s/"method":[0-9]*}/"method":'"$method"'}/' "$wire" > "$work/wrong"
        if cmp -s "$wire" "$work/wrong"; then exit 1; fi
        refuse 1 "$check" "$source" "$pin" "$work/wrong" --build-checked
    done
}

verify_package "$pins/switches" switches 46 'switches::check#s3.postcondition.1' \
    dd8d20f6cdd382ac50a020eb75b97dc2a0d7bb29c89f9e0997be96e8f7922708

# Some claims admit multiple proofs. Check the selected branch, read
# and frame methods directly, then cross their proof choices.
sed -e '2s/"method":[0-9]*}/"method":907}/' \
    -e '3s/"method":[0-9]*}/"method":901}/' \
    -e '8s/"method":[0-9]*}/"method":906}/' \
    -e '11s/"method":[0-9]*}/"method":909}/' \
    -e '18,19s/"method":[0-9]*}/"method":908}/' \
    -e '20s/"method":[0-9]*}/"method":909}/' \
    -e '21s/"method":[0-9]*}/"method":900}/' "$wire" > "$work/explicit"
wire=$work/explicit
"$d" "$check" "$source" "$pin" "$wire" > "$work/replayed"
grep -Fxq '46 declared library source proofs independently replayed.' "$work/replayed"
for edit in '2s/907}$/906}/' '3s/901}$/906}/' '8s/906}$/901}/' '11s/909}$/908}/' \
    '18s/908}$/909}/' '20s/909}$/908}/' '21s/900}$/908}/'; do
    sed "$edit" "$wire" > "$work/crossed"
    if cmp -s "$wire" "$work/crossed"; then exit 1; fi
    refuse 1 "$check" "$source" "$pin" "$work/crossed" --build
done

# Each mutation gets a fresh lock, pin and complete selection binding,
# including both goal identities on every changed line. Reuse only the
# original method choices. Check refusal at the exact changed claim.
check_false() {
    root=$work/$1
    cp -R "$source" "$root"
    sed "$3" "$source/src/$2" > "$root/src/$2"
    other=$pins/${name}_$1.pin
    "$driver" lock "$root" > "$work/changed.lock"
    test "$(cut -d' ' -f2 "$work/changed.lock")" = "$(cut -d' ' -f3 "$other")"
    test "$(grep -c "$5" "$work/rebound")" -eq "$count"
    awk -F '"' '$8 != $16 {exit 1} {print $12, $8}' "$work/rebound" > "$work/goals"
    test "$(shasum -a 256 < "$work/goals" | cut -d' ' -f1)" = "$6"
    refuse 3 "$model" "$root" "$other" --build
    grep -Fxq "open $4" "$work/err"
    refuse 1 "$issue" "$root" "$other"
    refuse 1 "$check" "$root" "$other" "$work/rebound" --build-checked
}

sed \
    -e 's/sha256:33218c0d665cc4a4e9f78c4ee3d9bb05c433b7379d3247992748fc442ea6bfcb/sha256:06320febf735c21119e7e901e443b94f5a1078ec9492ec2350afb06263336125/g' \
    -e '2s/sha256:b619def44b7d361977642d5e1db1d64b6d2014b91bf4b41f996b1fd3d590a334/sha256:d121741a9e170f62c94eaa434c4c251aecc9ad49842a86592345fc6c13a46f16/g' \
    "$wire" > "$work/rebound"
check_false left switches.mkt 's%let x = one(&s);%let x = two(\&s);%' 'switches::check#s3.postcondition.1' \
    06320febf735c21119e7e901e443b94f5a1078ec9492ec2350afb06263336125 43398dc81d28400088e44dd2b9dca29fcd087977c0d530a8ba5d2707c6825c9e

sed \
    -e 's/sha256:33218c0d665cc4a4e9f78c4ee3d9bb05c433b7379d3247992748fc442ea6bfcb/sha256:9f8a620cd4e24babc4ddb98be5dd36f17b3594ada74567632b88be1a0f94e89a/g' \
    -e '3s/sha256:e10f412acd5e9a710b7bba39d58967f258aafb60f8b871d1e4b9184670cf5c35/sha256:3ee58fd0308c21b6b553850c11815773ca103ccfd33d4633bff3db7c667b2512/g' \
    "$wire" > "$work/rebound"
check_false right switches.mkt 's%let y = two(&s);%let y = one(\&s);%' 'switches::check#s6.postcondition.1' \
    9f8a620cd4e24babc4ddb98be5dd36f17b3594ada74567632b88be1a0f94e89a b2f839d73239e326142ae35ba0154fae14675005b590834ea88e2f74d38e6da7

sed \
    -e 's/sha256:33218c0d665cc4a4e9f78c4ee3d9bb05c433b7379d3247992748fc442ea6bfcb/sha256:7b4763e99b6b3b3059f54a4c91ed784f24387ff870b35cb1c2dcf85aefb8ad8c/g' \
    -e '5s/sha256:b48deccc04cc659287b49c0139ee411ea533963d734013901a5d6bf5dbf439ab/sha256:a7c44e26ec2fc22c117e834aecea88fed0dafbc5975afc966c365e652e34b828/g' \
    -e '8s/sha256:c8e106999e12ef3f1706b00236fa8be53349be5a2fcc7455e2a9b1d3e83771fa/sha256:544ad967e10f2d2f6b37fadae52357e7346a34ebabfd31762262b2058dffca4b/g' \
    -e '35s/sha256:06eee7f0e94677454a494175523de40ce98b40f32a68bb629acdc0789188de17/sha256:69560fa4518ad7b7acab1fa8663564cab1457b4e8b84f15f5072c2ce367047f6/g' \
    -e '38s/sha256:1c5e680904410f856f02de969245420f4550c06b64e0c424fc50d93258056ca4/sha256:9ac87fd303dc308ce01cdf10d0727b2f2c8077a3b55fcb28fc967d695db1f524/g' \
    "$wire" > "$work/rebound"
check_false field switches.spec.mkt 's%out\[k\] == selected(s@, k)%out[k] != selected(s@, k)%' 'switches::copy#s3.postcondition.1' \
    7b4763e99b6b3b3059f54a4c91ed784f24387ff870b35cb1c2dcf85aefb8ad8c 97140b80b99d61911b1faff2a894a8cb8e6bc5ac8e47775b43947dc54dcf7efd

sed \
    -e 's/sha256:33218c0d665cc4a4e9f78c4ee3d9bb05c433b7379d3247992748fc442ea6bfcb/sha256:fe66b2480fcb3d6a5f09c0cbed3c8a7b720d8a3376ce3efcf17a529325599f41/g' \
    -e '11s/sha256:d1372f5c65d643d525f4c83a635d3c12bc1756c955020b0434a489fea42c5fa6/sha256:2af49afa25a7459915ae704cf55ab245001235b1717765e2b58c0323c6c367bb/g' \
    "$wire" > "$work/rebound"
check_false default switches.mkt 's%\[0; 4\]%[1; 4]%' 'switches::blank#s2.postcondition.1' \
    fe66b2480fcb3d6a5f09c0cbed3c8a7b720d8a3376ce3efcf17a529325599f41 b923ea916e29a812fdf5813dd2190b161b98854efa9b2972c9a67ff40695b4f9

sed \
    -e 's/sha256:33218c0d665cc4a4e9f78c4ee3d9bb05c433b7379d3247992748fc442ea6bfcb/sha256:ada90c11172f68aee7217c577256f71750261cea673831b34eb70d5cd2bb904b/g' \
    -e '17s/sha256:639954a5b128bafe34ea59fea0aadfdcd4232941d010d2e50586fe1ae792109e/sha256:1a6d1251b93f277253815d4d1efd75916c1d480f67c3b58557f2101fee03416a/g' \
    -e '18s/sha256:2cc7424231cccaa905fd05b76e2ef6803692efd619aea500eadd6e0fb1ad359c/sha256:98ef2135af72eb6d577ab40e26a17f8d5c597d09823cb1c0d0dcac28edaaf2c6/g' \
    -e '19s/sha256:81921d95dff35b06d946040d6dcb1d5c4ef65614d85b8400069046cea27f5f46/sha256:067d7aac9c0494d720b9552d1fe158da16e0528609d85a8a1903b9505a4945f8/g' \
    -e '20s/sha256:3af90ba2db83460daff6a89458070b99b5f3c638e0d5cc6a3a5b7fe6244d5e4c/sha256:48dec436cc46712785513667af8289c0396f75ecd0ab4fb1a714ba771cd18eae/g' \
    "$wire" > "$work/rebound"
check_false first switches.mkt 's%out\[1\] = 12;%out[1] = 13;%' 'switches::mark#s6.postcondition.1' \
    ada90c11172f68aee7217c577256f71750261cea673831b34eb70d5cd2bb904b 4090e41e7308494bc5f4acb502364e5d52f18ab3e4f7db989e884e4b8197c849

sed \
    -e 's/sha256:33218c0d665cc4a4e9f78c4ee3d9bb05c433b7379d3247992748fc442ea6bfcb/sha256:78dd6ebb400ec3f437af0ae9e2cb449c6950681e791016dcffab544ff94c412a/g' \
    -e '18s/sha256:2cc7424231cccaa905fd05b76e2ef6803692efd619aea500eadd6e0fb1ad359c/sha256:c8bdb51d8365c166aac491fd60dd6a38cee0f1797c94c92d775f1e4afd8a5ff6/g' \
    -e '19s/sha256:81921d95dff35b06d946040d6dcb1d5c4ef65614d85b8400069046cea27f5f46/sha256:2a35145069f2678509b67b1d0012c63c544c5abe43470b86a9ef8751c09e2f0a/g' \
    -e '20s/sha256:3af90ba2db83460daff6a89458070b99b5f3c638e0d5cc6a3a5b7fe6244d5e4c/sha256:d962caaf17aa25a406c82353dc4ecf2bb8397725ea8e956a12becbd1865c7e07/g' \
    "$wire" > "$work/rebound"
check_false last switches.mkt 's%out\[3\] = 19;%out[3] = 20;%' 'switches::mark#s6.postcondition.2' \
    78dd6ebb400ec3f437af0ae9e2cb449c6950681e791016dcffab544ff94c412a 33654fa7a4046d86d594981713fe96f570c3eb70efc637c94fc7fcb5f8e2c9c1

sed \
    -e 's/sha256:33218c0d665cc4a4e9f78c4ee3d9bb05c433b7379d3247992748fc442ea6bfcb/sha256:614ecc6af0e26234c669242286dafd2794e4b8e5402bb096057bcc6064b6984a/g' \
    -e '14s/sha256:e10651ae5bfc4833a2f9020063f4ce2a4c6da06d46950cdac6e6485198902bc1/sha256:bfc05776cb7fc0d578ecac81f39b7a2aee72b55a255f3041e9a459700b686254/g' \
    -e '15s/sha256:5c4cb239c04141bbb3393f40371412deb5da2d0006985373107a263104db49c0/sha256:a109700abf6d01ea6fcefc80f867098ed17038063d9ef2aeb5c53bac47610c16/g' \
    -e '20s/sha256:3af90ba2db83460daff6a89458070b99b5f3c638e0d5cc6a3a5b7fe6244d5e4c/sha256:5c27fb9dc059dbcc57a995019da2bdd0cd91a409466be2c37f4a65139d57c813/g' \
    -e '44s/sha256:bdd5da7d09d0677534f4dc85d7b72abf69ca97b96dcb4aa12dcc0a894e101727/sha256:e907d3cd413d8f788eccc57a24b02835b55a74d9cf6dce776c46dc76af1bb656/g' \
    -e '46s/sha256:d1f2c7cd998ebaf0a784279e6e732379a9914c25f708e4618146b5df218ed174/sha256:cfeabf1c5328cfd0646d60263c9cd4d00101e84f7b372ea33be7a93839a816f6/g' \
    "$wire" > "$work/rebound"
check_false guard switches.spec.mkt 's%i != 1 && i != 3%i != 1 \&\& i != 2%' 'switches::mark#s6.postcondition.3' \
    614ecc6af0e26234c669242286dafd2794e4b8e5402bb096057bcc6064b6984a 1c1667edc5b546cfcaaa01c1b7f739e19b1bb2432e281585b2af4dbf57752a51

# Change only definitions, keeping all 46 conclusions and hypotheses
# intact. These diagnostics never provide authority for a build.
"$d" export-model-v1 "$source" "$pin" --ordinary > "$work/original"
tr '\000' '\037' < "$work/original" > "$work/text"
tr '\037' '\000' < "$work/text" | cmp - "$work/original"
definition() {
    sed "$1" "$work/text" > "$work/changed"
    tr '\037' '\000' < "$work/changed" > "$work/changed.bin"
    if cmp -s "$work/original" "$work/changed.bin"; then exit 1; fi
    digest=$(shasum -a 256 < "$work/changed.bin" | cut -c1-64)
    status=0
    "$d" archive-coverage-v236 "$work/changed.bin" "$digest" > "$work/report" || status=$?
    test "$status" = 3
    grep -Fxq "open switches::$2" "$work/report"
}
definition '/^  ((x0_small = true)/s/m_switches.sf_short x0_s))/m_switches.sf_wide x0_s))/' 'check#s3.postcondition.1'
definition '/^  ((x0_small = true)/s/m_switches.sf_wide x0_s))/m_switches.sf_short x0_s))/' 'check#s6.postcondition.1'
definition 's/if (Makoto.Seq.len x0_s) = (1 : Int) then/if (Makoto.Seq.len x0_s) = (2 : Int) then/' 'copy#s3.postcondition.1'

# Compare the complete UUID list first. No code may be emitted for
# this root while any of the fourteen statements remains open.
root=$kit/libraries/uuid
pin=$pins/uuid-v37.pin
previous=$pins/uuid-v35.open
"$driver" lock "$root" > "$work/root.lock"
cmp "$work/root.lock" "$kit/locks/uuid"
refuse 3 "$model" "$root" "$pin" --build-checked
cmp "$pins/uuid-v37.open" "$work/err"
test "$(wc -l < "$work/err")" -eq 14

# Observe the new methods on the original declarations and the 41
# formerly open claims. These subsets have no build authority.
"$d" export-model-v1 "$root" "$pin" --ordinary > "$work/archive"
test "sha256:$(shasum -a 256 < "$work/archive" | cut -c1-64)" = "$(cut -d' ' -f4 "$pin")"
tr '\000\n' '\n\037' < "$work/archive" > "$work/rows"
tr '\n\037' '\000\n' < "$work/rows" | cmp - "$work/archive"
awk 'NR == FNR {want[$2] = 1; next}
     FNR == 1 {print; next}
     FNR % 2 == 0 {keep = ($0 in want)}
     keep {print}' "$previous" "$work/rows" > "$work/subset"
test "$(wc -l < "$work/subset")" -eq 83
coverage() {
    tr '\n\037' '\000\n' < "$1" > "$work/bytes"
    digest=$(shasum -a 256 < "$work/bytes" | cut -c1-64)
    status=0
    "$d" "archive-coverage-v$2" "$work/bytes" "$digest" > "$work/report" || status=$?
    test "$status" = "$3"
    grep -q "^total $4 .* open $5$" "$work/report"
}
coverage "$work/subset" 234 3 41 41
grep '^open ' "$work/report" | cmp - "$previous"
coverage "$work/subset" 236 3 41 14
grep '^open ' "$work/report" | cmp - "$pins/uuid-v37.open"
for item in 'declared_conclusions 1' 'selected_predicates 10' 'nested_predicates 2' \
    'predicate_splits 1' 'expanded_equations 1' 'universal_members 2' 'conditional_reads 5' \
    'boolean_policies 1' 'record_updates 2' 'record_frames 2'; do
    grep -q " $item " "$work/report"
done
echo 'Verified 46 claims and rejected seven false sources and three changed declarations. Checked 27 further UUID proofs and the 14 remaining open claims.'
