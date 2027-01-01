#!/bin/sh
# Bounded reads, writes, selected option payloads and returned constructors.
set -eu
export LC_ALL=C
d=$1
driver=$2
kit=$3
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
pins=$here/source-pinned
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-stripes.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
model=source-model-v21
issue=issue-model-selections-v21
check=source-model-selections-v21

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
    refuse 3 source-model-candidate-v20 "$source" "$work/lock"
    grep -Fxq "open $4" "$work/err"
    "$d" source-model-candidate-v21 "$source" "$work/lock" > "$work/candidate"
    cmp "$pin" "$work/candidate"
    "$d" "$model" "$source" "$pin" > "$work/report"
    grep -Fxq "$count source model obligations verified, including 0 checked weakenings." "$work/report"
    "$d" "$issue" "$source" "$pin" > "$wire"
    test "$(wc -l < "$wire")" -eq "$count"
    test "$(grep -c '"profile":"makoto-model-selection/21","method":[1-9][0-9]*}$' "$wire")" -eq "$count"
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
    refuse 1 source-model-selections-v20 "$source" "$pin" "$wire"
    sed '1s/"method":/"method":0/' "$wire" > "$work/malformed"
    if cmp -s "$wire" "$work/malformed"; then exit 1; fi
    refuse 1 "$check" "$source" "$pin" "$work/malformed" --build
    sed '9s/"method":[0-9]*}/"method":667}/' "$wire" > "$work/wrong"
    if cmp -s "$wire" "$work/wrong"; then exit 1; fi
    refuse 1 "$check" "$source" "$pin" "$work/wrong" --build-checked
}

verify_package "$pins/stripes" stripes 83 'stripes::make#s4.postcondition.1' \
    0880232776faec166a710768d610fc6129b541ba9f4f720f4e19c4c966d2d1ad
# Earlier methods also establish some prefix updates. Select each new
# checker directly, then reuse those choices with the changed sources.
sed \
    -e '9s/"method":[0-9]*}/"method":665}/' \
    -e '20s/"method":[0-9]*}/"method":668}/' \
    -e '28s/"method":[0-9]*}/"method":667}/' \
    -e '30s/"method":[0-9]*}/"method":666}/' \
    -e '42s/"method":[0-9]*}/"method":669}/' \
    -e '50s/"method":[0-9]*}/"method":667}/' \
    -e '52s/"method":[0-9]*}/"method":666}/' \
    -e '64s/"method":[0-9]*}/"method":672}/' \
    -e '67s/"method":[0-9]*}/"method":669}/' \
    -e '76s/"method":[0-9]*}/"method":671}/' \
    -e '79s/"method":[0-9]*}/"method":670}/' \
    "$wire" > "$work/full"
for method in 665 666 667 668 669 670 671 672; do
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
    -e 's/sha256:6f106a0d60c14c1e88adeb2ec9e1a4d9ee4d49119b8392f83947f91cceb0dd4e/sha256:fd2c5a9552fd84d1e021bb37f095a73ecf5da45248616b284773b18d32c9255f/g' \
    -e '6s/sha256:0a56d53fad355dfd478c5827102e012f04c2fb3e291d90b5ad4c871e193df90d/sha256:9d9c6f3690f14082b4acfaadecc71bea5037bf147e4420af4b1666efe7b4d9ce/g' \
    -e '7s/sha256:d645db1559100dd77e4dd5577927731f149c0cb11c0456e66cdaa780b2fab614/sha256:f244a5d574c968458190c9e2b14546efef2ac83de23b2e1a403b2680ef917018/g' \
    -e '8s/sha256:dca0f3d7079b1079784998432e521a8ef6398fcebd9834eb210cb6985eca66a6/sha256:782fa71ab6022cc981bcd85c12717cbe6104a499ccfa48eb21bd75b1d58bb9ce/g' \
    -e '9s/sha256:097f0ccffad11082a22d1831f2c17ac447638cf69b9d4cbd880e77d475844ba7/sha256:642703629bdc2ac3db5b89ee68551f7668e8e38d5e21f4f5fb6c811aa6baff73/g' \
    "$work/full" > "$work/rebound"
check_false list stripes.mkt 's/n + 15/n + 14/' 'stripes::make#s4.postcondition.1' \
    fd2c5a9552fd84d1e021bb37f095a73ecf5da45248616b284773b18d32c9255f e83b4d91bce55888ed178588016447adc63d944f01320b6bd41add00ff1a7df6

sed \
    -e 's/sha256:6f106a0d60c14c1e88adeb2ec9e1a4d9ee4d49119b8392f83947f91cceb0dd4e/sha256:e42c5bcdc5d0c41aa95010e4023f60b674e0725dd2f10655598dee3854e60c09/g' \
    -e '29s/sha256:a2726265629f2abea8bb959c0d10a4e8a5a3c966a9c12b6478ed09023b5378be/sha256:27c2bf6162b1c13ccaa753e073c3b0160b162022a6a65b558545481e43f4b5ec/g' \
    -e '30s/sha256:d250b1a25b7f6ec54ebaa6548184a967fb0d754cb8701e74d61b58ed6f3cd78c/sha256:910a99988761c55e432cc94d329cd1585aa90c65d14668a3e6a42a47d6e3c4b9/g' \
    "$work/full" > "$work/rebound"
check_false cell stripes.mkt '/fn test/,/fn copy/s/assert fields\[1\] == marker/assert fields[0] == marker/' 'stripes::test#s18.assert.1' \
    e42c5bcdc5d0c41aa95010e4023f60b674e0725dd2f10655598dee3854e60c09 50584440439a0d0a3fa1a48918f1501f91ed0502eda4c38cafb472eb01c3e576

sed \
    -e 's/sha256:6f106a0d60c14c1e88adeb2ec9e1a4d9ee4d49119b8392f83947f91cceb0dd4e/sha256:19cffe7cb9b8e3ffbb8066d8c978d7c3f159b22dbf6fa1a1f54e91946433ee08/g' \
    -e '27s/sha256:1c5a098c415ef553b372974d52a454d1e5904ad632bf03daca365783fb14e384/sha256:74e388718f580c5942c6d0d593f559743cb5d40f288018fc7a1997daa9974b20/g' \
    -e '28s/sha256:ca98244f27e0a49597eed399956ee035444eb494b91421ea93edea9d1e2b89f8/sha256:befdd991eff85553946532fbf9ca0ae050753a950700b799549592ed804c8cb6/g' \
    -e '29s/sha256:a2726265629f2abea8bb959c0d10a4e8a5a3c966a9c12b6478ed09023b5378be/sha256:49a27c95012b4f69885d5af4962b553ec1981c9ec357ed8728acb07ebcecf53c/g' \
    -e '30s/sha256:d250b1a25b7f6ec54ebaa6548184a967fb0d754cb8701e74d61b58ed6f3cd78c/sha256:f15bf43cd4cb5ab846395b889208e156463c3bf1e2ddb71addb11acb15265498/g' \
    "$work/full" > "$work/rebound"
check_false index stripes.mkt 's/assert data\[at + 1\] == fields\[1\]/assert data[at + 1] == fields[2]/' 'stripes::test#s17.assert.1' \
    19cffe7cb9b8e3ffbb8066d8c978d7c3f159b22dbf6fa1a1f54e91946433ee08 ed38705a3148117208a29e2645fae53c92876ad340bd555ef49a1db28599d1ec

sed \
    -e 's/sha256:6f106a0d60c14c1e88adeb2ec9e1a4d9ee4d49119b8392f83947f91cceb0dd4e/sha256:c26e523d461908cc8e3b92e191e92fa71a16854ad0a23314e0a2e4ddfe39990f/g' \
    -e '17s/sha256:bd9c52509d8cb71db76417d424e0e959928e3374b46f281924fa449e4febb3fe/sha256:6d05b5d25e9442927d0582e06d065e687f647f9f8b32f8c9a6e1df621aeacbaa/g' \
    -e '18s/sha256:62be70d265159a5a027e1763104ec103b28ef9521e04c2d621a940fe4f3d6483/sha256:25e6cea732162861ae93ca5579a01b1e0fcd3b613cdf6135a8ba374a2318a68a/g' \
    -e '19s/sha256:ac85ae8ff0b68e3b905e571d0d85367cd8b663c2bd0d0c2ef3a672625441c005/sha256:284948f30c1d264bf1afda211ce690b0b0e556275197f92baf6b8641a3e31f56/g' \
    -e '20s/sha256:89bac148e597bf9104a4ca0c5fbbfaebf7642c6a3810d19c2729fa6706f4b830/sha256:4a01cc69065f66b0d7ca36a6026a2038e04f2140eb9314cde223b8868c2137a9/g' \
    -e '21s/sha256:41a23dba33e6bfd3c6f2917acd40ff8122c175852e560ef8bbe3b123e2dd18bd/sha256:ad44e68b6af6f07aa34388c741b10129df2db42852f4ce9b814eae3ae7ec05ea/g' \
    -e '25s/sha256:4a14f39ed7cc69351332db06bfe251efe489fd96cd662245a749adc2054bf30f/sha256:4e84e60dccb0ae29e659ade7c835e21a65f0ae51abd4c7b8ec65ee6fddbd1354/g' \
    "$work/full" > "$work/rebound"
check_false compare stripes.mkt 's/!= fields/== fields/' 'stripes::test#s4.invariant_preserved.2' \
    c26e523d461908cc8e3b92e191e92fa71a16854ad0a23314e0a2e4ddfe39990f 88a3c40abf09a37433eeea2cb8e2593f3310b97db484199b7875688aab5fa22c

sed \
    -e 's/sha256:6f106a0d60c14c1e88adeb2ec9e1a4d9ee4d49119b8392f83947f91cceb0dd4e/sha256:b3b73e2a505971135f20ef9442a792d90eb743e3d803a1a4d1b1a9a94e4bfd38/g' \
    -e '62s/sha256:17126ea2aa4e2e14dabdcd2d5eeae91242ab8dbe6f448939feced6c15d618fda/sha256:900dcab3d8eacee57ffe44f9d5d31cd1773961d59d22a471497dc9686ad1e43e/g' \
    -e '63s/sha256:cf1d7a6674a9d98892c91f769d9e7c27cef28dc046980e13a3bffe6a148eb8a9/sha256:b4f214b20182543bb2e647836f41f96d5f1c0591b47521d36b640e0dc653ce14/g' \
    -e '64s/sha256:d26fc94c543c06367e08864c94ee774c942e297a0aa512c55e346d1ec35eb4c8/sha256:39b83d3f967295f1f7b844128f646ce5983fa3ad2356587f62adc429ba911a0d/g' \
    -e '65s/sha256:064f60b87daa91c856443862e2c0cead6006b0a66a73eab2e27494e0d951e9b5/sha256:124593a2b7dcf832da108e1a7a7e2769319a692be49af64c56094d6c7944dc2e/g' \
    -e '66s/sha256:037bf6986c87161a29f451dcbfc2eb0b7bc0aee4c5ee7dd0cade10d6f026473b/sha256:2c3c1aadca0a72af7a87bbdd076160d2e88d8846288ea57bc9dd437f1e7d9936/g' \
    -e '67s/sha256:090a48c2ff2c69f81efad3d707e5319efb977ffbad3f43b33814acc378f0f124/sha256:ae8cb9358aaa190233d8936d37c5821c4335b24649305f12588c01b2a30ddcbb/g' \
    -e '68s/sha256:681a0d88e5e89743979eaa26ec9ea79a2366173e5caf896f6359c277bbd5b9fe/sha256:986b56c09ab5f07be729f6ac5dade8d0d58722b1cee550b1d1470d3a93b405c5/g' \
    -e '72s/sha256:ddf67ceae89406cbcbb1ee01773089842fce4cf77f06ef2c75d77dd64f29cb0f/sha256:7012a5e9b300dc535ed2c88442efb9d78d792898b7937bef5e95fa7df4bc761c/g' \
    -e '73s/sha256:73cf33faa5bb09d73c6c87586098f497bd07fc5879f43c5d6959251946e245b8/sha256:a229a452d216cdba7bf5df8628b34bae37877132df19a39c77594245a9d313e2/g' \
    "$work/full" > "$work/rebound"
check_false write stripes.mkt 's/= data\[i\];/= out[i];/' 'stripes::copy#s17.invariant_preserved.3' \
    b3b73e2a505971135f20ef9442a792d90eb743e3d803a1a4d1b1a9a94e4bfd38 08ffc33efdc974cd3f5e8c480192adff89d13f8f4823a6fb9e1d97faae8527da

sed \
    -e 's/sha256:6f106a0d60c14c1e88adeb2ec9e1a4d9ee4d49119b8392f83947f91cceb0dd4e/sha256:6ec05480f4d01212c795834e0588c2919c05fb5cf39f7acf71d636517233a4a4/g' \
    -e '79s/sha256:25db974eb4eef86910a4a8be00b3a4d6384d5310b411741b78e1e275cb497e42/sha256:f825a35ee006245c7bc8fbee53957b6d9b29da6d36ac2cc6803d44335e026475/g' \
    "$work/full" > "$work/rebound"
check_false arm stripes.mkt 's/end - start/start - end/' 'stripes::guarded#s5.overflow.1' \
    6ec05480f4d01212c795834e0588c2919c05fb5cf39f7acf71d636517233a4a4 d2631e6467f8d3edadd8c16164d6beecc251937b8710bb10319e715cfbe70a0d

sed \
    -e 's/sha256:6f106a0d60c14c1e88adeb2ec9e1a4d9ee4d49119b8392f83947f91cceb0dd4e/sha256:d57bb9826351a870a8426d3298f6974786133526651ba436425140b13e1eee21/g' \
    -e '74s/sha256:f691cfe1c38bfd2cd9ec7b7f5e27011f2876d0db4e005f74dc67de4b5a737d71/sha256:c5d8e928a7180b3a4a6deb778f4abfc437bf23824c9ae311a6544aa8a124bb6e/g' \
    -e '75s/sha256:e771dd417ede5490ce6369e59961efe2ff2c8c12a1b5bc9dccd5470434e16910/sha256:2dd0d34a7ec6dacf8aeb7ba921a44058f8e494fd4411cfe7112702d69e1af266/g' \
    -e '76s/sha256:126a2082defaf80dc61c66656200289615746355da789f01cf8cdb86eddda513/sha256:47b3f102cef9ac1c3a6efd3f6da9e15fb2de1dcbedc20c6a9bce7ebd7e21879f/g' \
    "$work/full" > "$work/rebound"
check_false result stripes.mkt 's/Some(at + 4 + n)/Some(at + 3 + n)/' 'stripes::copy#s31.postcondition.1' \
    d57bb9826351a870a8426d3298f6974786133526651ba436425140b13e1eee21 9edae407f0fca26611a3a89c7726fa31428797b6e12c89987d905380f66b3d83

sed \
    -e 's/sha256:6f106a0d60c14c1e88adeb2ec9e1a4d9ee4d49119b8392f83947f91cceb0dd4e/sha256:53bba30ac833580e18d88e7535411125603d875eb2dad36fb1e15bb7f6a1b92d/g' \
    -e '62s/sha256:17126ea2aa4e2e14dabdcd2d5eeae91242ab8dbe6f448939feced6c15d618fda/sha256:b5453b37db8429b2069d88ace2649723e587f0ec7c86bbfce6d6130e5e32eb67/g' \
    -e '63s/sha256:cf1d7a6674a9d98892c91f769d9e7c27cef28dc046980e13a3bffe6a148eb8a9/sha256:101b1b29ddc91430b11a6251ad647c97750f5b2ea991f0a54cf363627c654edb/g' \
    -e '64s/sha256:d26fc94c543c06367e08864c94ee774c942e297a0aa512c55e346d1ec35eb4c8/sha256:48f2684e03d3a2713801a6f8d92ea83f5416b56f26bc35f03612649032db88fc/g' \
    -e '65s/sha256:064f60b87daa91c856443862e2c0cead6006b0a66a73eab2e27494e0d951e9b5/sha256:224d36fb0b425033136780e9ac319c3b695a665decba4565b12d30cb0fe7bd54/g' \
    -e '66s/sha256:037bf6986c87161a29f451dcbfc2eb0b7bc0aee4c5ee7dd0cade10d6f026473b/sha256:11058516f4c75c31c75abea3326da68118b7981c3dfac091cfa3db463e2a95d8/g' \
    -e '67s/sha256:090a48c2ff2c69f81efad3d707e5319efb977ffbad3f43b33814acc378f0f124/sha256:199cc114561aa6dc5f473bd3d6582551afc27a98274c7da9d3d3d0157f7ce47a/g' \
    -e '68s/sha256:681a0d88e5e89743979eaa26ec9ea79a2366173e5caf896f6359c277bbd5b9fe/sha256:407c70175cf52ff2aa77e041951d0fc2a23683ba77c73169d48641140713e7e9/g' \
    -e '69s/sha256:f366f76ddbd6769faecdc81ca61621c0323c34f5961e290eaf25e446fbd0d2d4/sha256:d36af14cd40b6ab24ebfed233b0efdf5d51d885938d8486a3fec36fd3fa75588/g' \
    -e '70s/sha256:cec3507f77595b3ec5ca28c710cf8998fc4200d72c206b3955abd4dc04fc1e77/sha256:17f7d023b2900b79b4deee8a53917fda5aac739bfbb8d7f74593e09e48cdf226/g' \
    -e '71s/sha256:b38464dee788e4470bbd8619515050c5b16868a4c4d149e639542efea09e412d/sha256:9b8adf6a40a1b240b022df9a5ac7631d0b62d53a37c64d6a4ee206be8a45cb97/g' \
    -e '72s/sha256:ddf67ceae89406cbcbb1ee01773089842fce4cf77f06ef2c75d77dd64f29cb0f/sha256:eb2ed1125961c9f9708af751ef9afb761af20bdbdc9fef57b6b51174f27389c6/g' \
    -e '73s/sha256:73cf33faa5bb09d73c6c87586098f497bd07fc5879f43c5d6959251946e245b8/sha256:cac2c1ed408065f7af32528f8e539b0d0b0683904148776e29aff7859238bc2b/g' \
    "$work/full" > "$work/rebound"
check_false prior stripes.mkt 's/out\[at + 4 + i\] = data/out[at + 1 + i] = data/' 'stripes::copy#s17.invariant_preserved.2' \
    53bba30ac833580e18d88e7535411125603d875eb2dad36fb1e15bb7f6a1b92d 2953a1270a2c2d12d7eeb34bff368e04cd9a853561173788b6b5eff03d2f88df

# Check the complete linked root. Its retained claims cannot authorize emission.
module=$kit/libraries/iroha_version
"$driver" lock "$module" > "$work/version.lock"
cmp "$kit/locks/iroha_version" "$work/version.lock"
refuse 3 "$model" "$module" "$pins/iroha_version-v21.pin" --build-checked
cmp "$pins/iroha_version-v21.open" "$work/err"
test "$(wc -l < "$work/err")" -eq 33
echo 'Verified 83 claims, rejected eight false variants and confirmed 33 open iroha_version obligations.'
