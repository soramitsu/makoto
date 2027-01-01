#!/bin/sh
# Quantified prefix contracts, nested records and guarded options.
set -eu
export LC_ALL=C
d=$1
driver=$2
kit=$3
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
pins=$here/source-pinned
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-prefixes.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
model=source-model-v22
issue=issue-model-selections-v22
check=source-model-selections-v22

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
    refuse 3 source-model-candidate-v21 "$source" "$work/lock"
    grep -Fxq "open $4" "$work/err"
    "$d" source-model-candidate-v22 "$source" "$work/lock" > "$work/candidate"
    cmp "$pin" "$work/candidate"
    "$d" "$model" "$source" "$pin" > "$work/report"
    grep -Fxq "$count source model obligations verified, including 0 checked weakenings." "$work/report"
    "$d" "$issue" "$source" "$pin" > "$wire"
    test "$(wc -l < "$wire")" -eq "$count"
    test "$(grep -c '"profile":"makoto-model-selection/22","method":[1-9][0-9]*}$' "$wire")" -eq "$count"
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
    refuse 1 source-model-selections-v21 "$source" "$pin" "$wire"
    sed '1s/"method":/"method":0/' "$wire" > "$work/malformed"
    if cmp -s "$wire" "$work/malformed"; then exit 1; fi
    refuse 1 "$check" "$source" "$pin" "$work/malformed" --build
    sed '8s/"method":[0-9]*}/"method":673}/' "$wire" > "$work/wrong"
    if cmp -s "$wire" "$work/wrong"; then exit 1; fi
    refuse 1 "$check" "$source" "$pin" "$work/wrong" --build-checked
}

verify_package "$pins/prefixes" prefixes 62 'prefixes::valid#s9.postcondition.1' \
    97e8f28bb73d4bee70971597c65008b8f12f5680baa168a55104b40f59d5a9da
# Select each new
# checker directly, then reuse those choices with the changed sources.
sed \
    -e '8s/"method":[0-9]*}/"method":678}/' \
    -e '35s/"method":[0-9]*}/"method":673}/' \
    -e '41s/"method":[0-9]*}/"method":674}/' \
    -e '52s/"method":[0-9]*}/"method":679}/' \
    -e '53s/"method":[0-9]*}/"method":675}/' \
    -e '55s/"method":[0-9]*}/"method":676}/' \
    -e '57s/"method":[0-9]*}/"method":676}/' \
    -e '58s/"method":[0-9]*}/"method":677}/' \
    "$wire" > "$work/full"
for method in 673 674 675 676 677 678 679; do
    grep -q '"method":'"$method"'}$' "$work/full"
done
"$d" "$check" "$source" "$pin" "$work/full" > "$work/full-report"
cmp "$work/replayed" "$work/full-report"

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
    -e 's/sha256:b9e1bf1cbeb70155f20a7f5fdd7f119d55e7b182a366205e3ac1403d87285799/sha256:870579e82d5f521a76b4f11aa79090c0e1d9f1fc3bc369560d2b98f814061c72/g' \
    -e '28s/sha256:53ed42a41f6688721f860b3676fe9c7a0078f2f0ba22b896dbb992bc89d2310c/sha256:63a3dfd44fb777e3306ecb21175ad0184c19212f226a88150cd6191c19302f1c/g' \
    -e '29s/sha256:3f3fbd405f44fe50107aa97f2cd70a4e5d77b6cdf843f909a2689f80a3703189/sha256:244f87b7b3ce582ea4595bf47845e4fe4825fa5527bdec5aaca4eecf4db910d3/g' \
    -e '30s/sha256:b870d28bab110090016c80ae20e0903ac89810443ae2c1265659405334d46ffb/sha256:38da91ecc61633a1f00223069bd8d7fc49e6b7d06670233cf09b45691b38cbb0/g' \
    -e '31s/sha256:28af2298c344b54866f3b4879c3c91a67fbde42176d6be34eb98a04d5c7130db/sha256:2507c0ffdd1de457092aea248445afcc84e012cc10c18a02747015e980ff5ce5/g' \
    -e '32s/sha256:726349306670ac4d819513c28ec5e90b98da4884062b8e378e32b39a2d848da1/sha256:dc01579c78e43b08ad65903338e2672535ad372df20d8a0b1f0d8dbafd155881/g' \
    -e '34s/sha256:4f6a6ca82b2ccbccbdcb25e2951781b021ae79e20bc02475becfa854e0f41de3/sha256:5dd9d08cde7bb680380fa4b593bb12d44fd2d410cc5fb9282b0888bb5b06e7d2/g' \
    -e '35s/sha256:c257e2fbf15cfc57ea658ef59e4a7b463fedd8c53d9e29b5072bcb7e8977b4bf/sha256:a2cb4b74c353d223777f22b4943431e636ebc67e98bccde4f361fd8ee64f2ce1/g' \
    -e '36s/sha256:c04f1e7f54d58e2bd270e99490d3c9c5dfbfd41e1e0eddbcf300d6250e93a2b1/sha256:bdad1604c583b0f620743bf992fae353ff37b0ab53b1b05e63d61d8fa1c728ed/g' \
    -e '37s/sha256:3a6372f4e60ed2aadbe02857aa3d3da2335938994b23939ccec78ad57acd5006/sha256:290b97b47331a3535f221841e0f722f9bf6c9861e6032bd042134063faa51fde/g' \
    -e '38s/sha256:7b65981f8547d6900c9e98053514ec305e31be0871497e37a7f042f3e08d72cd/sha256:a38f92da1edaa02c64219b5cad7e9e36fc970edd6b571d8328faaac5833bcd19/g' \
    -e '39s/sha256:585fff7d7af5ce47c82687b95e1c0ee275487cbf0546f10782f0a2fb76f57ccf/sha256:c3869567798ae60a2ce12830d6ddf03420f5bfc4d40cc2679a6b093e1f080f2d/g' \
    -e '40s/sha256:759c6bd3f0f1eccf482ad3ebe8c7ddcd5f1160e0a956df9d368332acc649f0dc/sha256:c848953565184b6cd622be7e922027c167d4da06bca30f11fbe9103afdd632b6/g' \
    -e '41s/sha256:fce5ccf9632322c9fa831ea4dac1376611984ffb2e04a044e98d51f78b0cbbd3/sha256:c34fdaf8ec8112c359eb242455114c177b046b062fc9e560c4dcabdd847f027d/g' \
    -e '42s/sha256:940e9ca6ebdbb1a18cf63fd2620e043a43fa2babceb22496d89b8dd3ca6ad0b1/sha256:75aab3a26b73e82b60c6f613c56e858c230da0ed9141094ed7ffbbe8aeff0734/g' \
    -e '43s/sha256:171bfa839156e848691af4d70242b477f7daf65d5da2475227757a6d88e4ab14/sha256:56e6bc3a568ed4873ff2571da3e260a70c00cb10f69bc5bd5c451c02e29b4f44/g' \
    "$work/full" > "$work/rebound"
check_false cell prefixes.mkt '/proof { assert header/s/== fields\[i\]/== fields[0]/' 'prefixes::read#s12.assert.1' \
    870579e82d5f521a76b4f11aa79090c0e1d9f1fc3bc369560d2b98f814061c72 65b2ea9eb2b98e423d49f410d498de1e2fb00325945459b754eac0aae8355e23

sed \
    -e 's/sha256:b9e1bf1cbeb70155f20a7f5fdd7f119d55e7b182a366205e3ac1403d87285799/sha256:2ea066c89fb3fbd4d5959564f968b2374e736e25c4b36262ecbe4120f2ba99f8/g' \
    -e '28s/sha256:53ed42a41f6688721f860b3676fe9c7a0078f2f0ba22b896dbb992bc89d2310c/sha256:3c27aa11afe15c6e12a67deb143878eab424e8503552d27ca11f1e4387392c89/g' \
    -e '29s/sha256:3f3fbd405f44fe50107aa97f2cd70a4e5d77b6cdf843f909a2689f80a3703189/sha256:32213e95c7c1cdcfcbb3d6e16aaf9adaba343499780ef322ea7eab21ab17d8d4/g' \
    -e '30s/sha256:b870d28bab110090016c80ae20e0903ac89810443ae2c1265659405334d46ffb/sha256:4a7a625257dfa1354f775b55374fef1e46b57c54b978f415323b668bed802d71/g' \
    -e '31s/sha256:28af2298c344b54866f3b4879c3c91a67fbde42176d6be34eb98a04d5c7130db/sha256:aa489b197c79d20fbc19c8085f00e4ca4ee5917e2ffd8ed9f237d487bbaa8473/g' \
    -e '32s/sha256:726349306670ac4d819513c28ec5e90b98da4884062b8e378e32b39a2d848da1/sha256:ed520a0fd079f9321c2bd8dec051461bb2566ba09ec6709482e78bbe47004694/g' \
    -e '39s/sha256:585fff7d7af5ce47c82687b95e1c0ee275487cbf0546f10782f0a2fb76f57ccf/sha256:ca8f1b71bd41fef1f9e13b415804e131d62774fdedac86f6f2857f68b86569ae/g' \
    -e '40s/sha256:759c6bd3f0f1eccf482ad3ebe8c7ddcd5f1160e0a956df9d368332acc649f0dc/sha256:76ea0e11496b4c307b4bde835b3499b4d32ba7b7534ad4b084eacc19c7ae5fe4/g' \
    -e '41s/sha256:fce5ccf9632322c9fa831ea4dac1376611984ffb2e04a044e98d51f78b0cbbd3/sha256:7109d7eb910843132329d5082d133b6c1451146a4ec7e66136564dc12a6667c9/g' \
    -e '42s/sha256:940e9ca6ebdbb1a18cf63fd2620e043a43fa2babceb22496d89b8dd3ca6ad0b1/sha256:2395109f8122aad5381b05a372044af31d7f5441d4f7cd1dcb0072f0290b3b4a/g' \
    -e '43s/sha256:171bfa839156e848691af4d70242b477f7daf65d5da2475227757a6d88e4ab14/sha256:fd4b0b7cc4e4b109a57ef4f421fde48d5a6685185396cc2be87866bcf544623d/g' \
    "$work/full" > "$work/rebound"
check_false decision prefixes.mkt 's/!= fields/== fields/' 'prefixes::read#s21.postcondition.3' \
    2ea066c89fb3fbd4d5959564f968b2374e736e25c4b36262ecbe4120f2ba99f8 2620eb0569f93964d31e4d38a114f88729509f512b4212b5022f1271a82a1ea9

sed \
    -e 's/sha256:b9e1bf1cbeb70155f20a7f5fdd7f119d55e7b182a366205e3ac1403d87285799/sha256:76c180677a212fcb2dd8f67fcaf47122a5478d57af5bb5e672532b7dac5356c9/g' \
    -e '15s/sha256:715f61bd50c26e5ba290d89f472c1bc67003b6ced2ac436f19b575c880af8894/sha256:0791d7a2dea9e6d8af49f5b13801a3efa864ee4fe13fa1b0b961cf70ea194e68/g' \
    -e '16s/sha256:ed55ccfece65637483b71036e37cdd722ded70dd67351182ed91938e42252228/sha256:c976a03eca6e85f232c4f8866bb525e4b34bf0f821c44d2b521ef8fcf7cfb04e/g' \
    -e '40s/sha256:759c6bd3f0f1eccf482ad3ebe8c7ddcd5f1160e0a956df9d368332acc649f0dc/sha256:e2d9669785100b4f4b98f990c64b37cf0084fafae46408d3d2c2de4ab99bae25/g' \
    -e '53s/sha256:4a55de207640d04028ffd5eca07529f91ce95b2a94254e15906a656123a00bd9/sha256:e1cc1d42e6d7c48585444bcad1b7b83fb9b30a922a7ae634bd74fc184c72c4cf/g' \
    "$work/full" > "$work/rebound"
check_false limit prefixes.mkt '/ensures result != None ==> header/s/input.end as int)/input.end as int + 1)/' 'prefixes::read#s35.postcondition.2' \
    76c180677a212fcb2dd8f67fcaf47122a5478d57af5bb5e672532b7dac5356c9 dc338d603dfd1de9b77ab5547de4b0b5d4170e3cc1535bb44b639ad8f7821784

sed \
    -e 's/sha256:b9e1bf1cbeb70155f20a7f5fdd7f119d55e7b182a366205e3ac1403d87285799/sha256:d5bfe9bdec9e724b92f137b5d7776c30ece6a34368193992366bb0580b4ca52c/g' \
    -e '42s/sha256:940e9ca6ebdbb1a18cf63fd2620e043a43fa2babceb22496d89b8dd3ca6ad0b1/sha256:c8f718f2d22b7999dd40e8b14ad8486aa74ec29b133b2ff04a5b739053bca535/g' \
    -e '55s/sha256:a6437b2cefc91237656b4dab55aec20d00b51402c8dcee8dc69d27c7065ef597/sha256:9f1c5c7d52d3e09e397f11eaecde4bddb1227322b1dd9a29552f65d983a86bf2/g' \
    "$work/full" > "$work/rebound"
check_false record prefixes.mkt 's/v.raw.end <= data.len()/v.raw.end < data.len()/' 'prefixes::read#s35.postcondition.4' \
    d5bfe9bdec9e724b92f137b5d7776c30ece6a34368193992366bb0580b4ca52c bb592d3faf0722a50bb40cabb7a8c9625e31a0142b813a83d27887a8ce806806

sed \
    -e 's/sha256:b9e1bf1cbeb70155f20a7f5fdd7f119d55e7b182a366205e3ac1403d87285799/sha256:3fc84fd4c1cfcf19551d21dff22e4331e9e1c47a95f2d7f38a2b7a09a0af015b/g' \
    -e '58s/sha256:85406683743fbebe61965257112db58dbc5f89822cb0cbe4ae6f410c77c0ea94/sha256:7f60dad5175bed50b57d01f17e42b384862bc61b8af1ce1463cb8b0db983a48e/g' \
    "$work/full" > "$work/rebound"
check_false difference prefixes.mkt 's/span.end - span.start/span.start - span.end/' 'prefixes::distance#s7.overflow.1' \
    3fc84fd4c1cfcf19551d21dff22e4331e9e1c47a95f2d7f38a2b7a09a0af015b 27b67c93e755e001bb31f24d6b6d860efa25555df2050f8fef7ef71d432cd157

sed \
    -e 's/sha256:b9e1bf1cbeb70155f20a7f5fdd7f119d55e7b182a366205e3ac1403d87285799/sha256:f97e916c86a7a50c6361f1277cb7d39b558918225eb47fd28fe8242421d62a7a/g' \
    -e '8s/sha256:75d094907ebb094ab076c61722c8b97a17722ca1fcd93d930e7554036a24fc96/sha256:753d98bbf2a05a644003295eebad720bfb6c6e0c762222a512eae56eb8124b9e/g' \
    "$work/full" > "$work/rebound"
check_false branch prefixes.mkt 's/input.start <= input.end/input.start < input.end/' 'prefixes::valid#s9.postcondition.1' \
    f97e916c86a7a50c6361f1277cb7d39b558918225eb47fd28fe8242421d62a7a ee9927810b25b98002491f4be0df3871478def53dd9f09963d2c035ffd54f746

sed \
    -e 's/sha256:b9e1bf1cbeb70155f20a7f5fdd7f119d55e7b182a366205e3ac1403d87285799/sha256:4468ade213b20571c74704193416a9d5ea331560d5cb826c4feb412258603d17/g' \
    -e '15s/sha256:715f61bd50c26e5ba290d89f472c1bc67003b6ced2ac436f19b575c880af8894/sha256:e40c76de9669d354f4a0697ff8c4a16dfacb41526130c5df336b46179636e7f0/g' \
    -e '16s/sha256:ed55ccfece65637483b71036e37cdd722ded70dd67351182ed91938e42252228/sha256:60d38aad550acae58674d7641da1d96c3511a9736f3dd0078314d672ecf7dd4c/g' \
    -e '39s/sha256:585fff7d7af5ce47c82687b95e1c0ee275487cbf0546f10782f0a2fb76f57ccf/sha256:69ffc32ed8a11353f2eb02c3b5e79ca976cff54fcdbeab25006bd40593a99255/g' \
    -e '52s/sha256:165bbbed4be31de918f8759f8af8c9b5b4e07b7a2cc3ee419f3fb579aa951824/sha256:d841c5cec2d0106b2563fe89f9a4ce4ceb5b8d3517dd19dcdd285292210c3a89/g' \
    "$work/full" > "$work/rebound"
check_false chain prefixes.mkt 's/input.start + 0\] == 1/input.start + 0] == 2/' 'prefixes::read#s35.postcondition.1' \
    4468ade213b20571c74704193416a9d5ea331560d5cb826c4feb412258603d17 ae026a94e66ecfadb040d05491b57963b63a1de06f9bc47776c9819b5b0c72bf

# Check the complete linked root. Its retained claims cannot authorize emission.
module=$kit/libraries/iroha_version
"$driver" lock "$module" > "$work/version.lock"
cmp "$kit/locks/iroha_version" "$work/version.lock"
refuse 3 "$model" "$module" "$pins/iroha_version-v22.pin" --build-checked
cmp "$pins/iroha_version-v22.open" "$work/err"
test "$(wc -l < "$work/err")" -eq 26
echo 'Verified 62 claims, rejected seven false variants and confirmed 26 open iroha_version obligations.'
