#!/bin/sh
# Exercise both returned Option shapes and closed conversions on
# independent names and values. The fixture and every changed
# statement identity were exported separately with S0.
set -eu
export LC_ALL=C
d=$1
driver=$2
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
p=$here/source-pinned/triad
pin=$p.pin
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-triples.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
wire=$work/proofs
refuse() {
    code=0
    "$d" "$@" > "$work/rejected" 2> "$work/err" || code=$?
    if [ "$code" != 1 ] || [ -s "$work/rejected" ]; then
        echo "Expected rejection for $*" >&2
        exit 1
    fi
}
"$driver" lock "$p" > "$work/source.lock"
"$d" source-archive-candidate-v15 "$p" "$work/source.lock" > "$work/candidate"
cmp "$pin" "$work/candidate"
"$d" issue-selections-v15 "$p" "$pin" > "$wire"
[ "$(wc -l < "$wire")" -eq 73 ]
for method in 315 316 318 319 320; do
    grep -Fq "\"method\":$method}" "$wire"
done
grep -Eq '"method":4(0[1-9]|[12][0-9]|3[0-8])}' "$wire"
for action in build build-checked; do
    "$d" source-selections-v15 "$p" "$pin" "$wire" "--$action" > "$work/verified.c"
    "$driver" "$action-locked" "$p" "$work/source.lock" > "$work/locked.c"
    cmp "$work/verified.c" "$work/locked.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -DMAKOTO_TEST "$work/verified.c" -o "$work/check"
    "$work/check"
done
for edit in 's/"method":315}/"method":215}/' 's/"method":316}/"method":315}/' \
    's/"method":319}/"method":320}/' 's/"method":320}/"method":439}/' \
    's/"method":4[0-9][0-9]}/"method":217}/' '1d' '2p'; do
    sed "$edit" "$wire" > "$work/edited"
    refuse source-selections-v15 "$p" "$pin" "$work/edited" --build
done
refuse source-selections-v14 "$p" "$pin" "$wire"

# Rebind each proposed proof to its edited program. The source and
# statement digests must pass before the false goal can be observed.
mutate() {
    pkg=$work/$1
    cp -R "$p" "$pkg"
    sed "$3" "$p/src/triad.$2" > "$pkg/src/triad.$2"
    IFS= read -r record
    printf '%s\n' "$record" > "$work/false.pin"
    cat > "$work/edit"
    sed -f "$work/edit" "$wire" > "$work/rebound"
    code=0
    "$d" source-archive-v15 "$pkg" "$work/false.pin" > "$work/report" || code=$?
    [ "$code" = 3 ]
    grep -Fqx "open $4" "$work/report"
    refuse issue-selections-v15 "$pkg" "$work/false.pin"
    refuse source-selections-v15 "$pkg" "$work/false.pin" "$work/rebound" --build-checked
}
mutate bad_digit mkt 's/48u8 + (num % 10)/47u8 + (num % 10)/' 'triad::encode#s20.postcondition.1' <<'EDIT'
makoto-source-archive/15 archive-coverage-v167 sha256:ad708e5a63d0007f647200c701d112256922517bccc56c472a2ec3d7710d41aa sha256:d7ff0fa6290d4254d199859fd53a7de7bfbcdf5699083fb799a68f335a024f8a 73
s/"base":"sha256:[0-9a-f]*"/"base":"sha256:22d6dbbe5de4bfdb6dc64b96f13223a3d310d0c4b09f43c8b8fabaf532c67ee2"/
58s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:bfcb1cffcfaab2e3e89ab904b35949e8e047ce8daa9d8a3b80d7087ce29766ab"/
59s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:3836874b2b48b8a484f20b0c92e17ff80e623f48ba6c435aa64e7d099f090eb7"/
EDIT
mutate bad_weight mkt 's/\* 100 +/* 101 +/' 'triad::decode#s57.postcondition.2' <<'EDIT'
makoto-source-archive/15 archive-coverage-v167 sha256:f036b4267a9b6526bd24a22353cf840a8b00dbe3fc862cd68390eba1d7cea8dd sha256:3dd4ff76cf6bb5da84f3374727e3df75583d7f1f83b1d46d91f9a8a95012bef5 73
s/"base":"sha256:[0-9a-f]*"/"base":"sha256:7dec77f20436cedeb8f5f6e662862c4dfbed68bf4e10a4ce419b041ef419c372"/
28s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:9ca806963324a73397cdda20e2472656fe8721eae4c408497e39f846e60d0995"/
29s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:109d0e4a2a4fc723c55298c1b456996bcf56b66f5d061483b05925304ddb9c57"/
30s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:6caa346a59cb85ca624a8e72774c36e5ffb56f0dd560eb8eb0807ece3a8f0878"/
31s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:fc1735fa477e8e43dd2a1e0493f5659741508cc0e35ae9d92aa8b8cb889724cf"/
32s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:b8320ac1b37a6203ceb964a1b256ae0cd8dabdad51aa05984394adf05479f14f"/
33s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:cb3f2ceaf35e9f55e34bebb694e1300540502df9bab839e70a1185e53861d395"/
34s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:a9d1b8d6cab77bfa70106bfa799fe860c87209c0f7b240e66a4148d650506580"/
35s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:b641eb7d8981124de79b40cc0a43ad74b1daf107b39d179b0f9ad2c9ceedfc5f"/
36s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:0c6fcc3a5363073485f666f8039da5af6cc072fc4351f5fe2ea2f8c41c0df658"/
37s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:a458a880de0c25a7322e3e6413c47d98743467eb02ffe1f68e682336ec060720"/
EDIT
mutate bad_guard mkt 's/c > 57/c > 56/' 'triad::decode#s45.postcondition.1' <<'EDIT'
makoto-source-archive/15 archive-coverage-v167 sha256:b1d073aa17403d48a205a9e9ebae148dd3cdd5dfcfc50d3d9eb576cb53d5160d sha256:2322f7372d6e96612802cd5c946c822966eb955fcd83b5eae16539f7662cfcaa 73
s/"base":"sha256:[0-9a-f]*"/"base":"sha256:9376b77c6d4edc4bb96678cc1e8293831766ca7398685abaac8ff56ed5b2b97e"/
24s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:831c713e25d415ba963417df14d4439298abb76458c6346373b434d588c02ec3"/
25s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:d6e55e7d6cf0e71d23f151f6674025895a0df10a620184831382073d22efb199"/
26s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:720668d979ef401f059ba65e059fbab92cc4ab1db91b186d62dce8296fc3bd96"/
27s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:2b09a70f4f38dbd887c8fb1fb7b01152d8faa714d22a7220873caf0cec8c8f6a"/
28s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:13b002859db3ac50d482a9481e8dd578f8e63306976071e06e578b940dd3cbda"/
29s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:41e87d405ae7a58441e8745f28ddbc331c039035fbadd5f6871140753f7139c8"/
30s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:beff1af418046c156550a52dbb369cdc775ca5e0d1deafb0daa6b61674611dbc"/
31s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:508409d26d3306c5425e1b427b5eed08b7d1c089369cf8fe0f5e2711e6ab6826"/
32s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:7df09980a1d1e46117011951f74f9c60adf429ec0936d03f2b07f8b013652cbe"/
33s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:c5ac00f4faa9ed683b75ce0b41af65981dbe7a43e2d0194e2857b637742de3fe"/
34s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:70f413bb5b5b104dd54ee92389d35857a0fc17d21e0f2e2b7c8b0f3a6a15f8d2"/
35s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:8b46fc2151d11fbc2bf810d3e0a549f7a66cdf146ad81a9ea489c53cc01cae22"/
36s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:548b28e15aa74137a233ae5bd68823105394d5a558a5e81e2c1142b01600d8ac"/
37s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:6f7e3d5b50854f5cd6ad2d1097c32000fbcbeb4d666bbadb02dc11a8a0fbcd60"/
EDIT
mutate bad_domain spec.mkt 's/== triple(bytes, lo, hi)/!= triple(bytes, lo, hi)/' 'triad::decode#s57.postcondition.1' <<'EDIT'
makoto-source-archive/15 archive-coverage-v167 sha256:0edd1aa38123a33c0ef88fbd688cde894c77ebef1bbda33b85a5cf5b64f871a0 sha256:8a00e4ea723a4a04a6959784ee93eadb8daddc93ab1cb9d44532180623117ec0 73
s/"base":"sha256:[0-9a-f]*"/"base":"sha256:ddde063a2d038c563c11a769056e429a5f740dce34a02162ea0202aaec922c7d"/
7s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:476f4bb3794196b2aaee8481228f2453fe34db9df67be64d51d08233288dcef5"/
8s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:8ee12c8f38c87bd70934bb6c2a6433e4294eada238da08c8ee691e037533f013"/
9s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:e6e31fc79c220778e65fd442346beafeb65269450a3ff43c2bbcd9cb418b94a1"/
10s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:85cd90a3cf1dd25970248dd075cacf2b3d9b9bb50cf632a7a7bfa0fc9092de34"/
11s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:02bb3bf2b74b6dd4561c8a00297f53421ac7a89020c38625dcc1e0bd8756530d"/
12s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:5810fd33b5f2641d68397f905bb903a5adb8023d3cc6c70b00921ceaa41ddc94"/
13s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:2e406dcae60cf14726c7bfcbec49648a4be3716a6e785af2d4489ba9bb603843"/
14s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:2da3dd55865f79aa192744ddd45556ad36fb3623304f048732f94b19fba39373"/
15s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:add33b583f1175f7900d7c18d5f399b447eb88e4274977a1243f2631749ac3bb"/
17s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:3143cf63ce251d7d5ccd12ececd418066b4a823eda9818f621e3445af5113206"/
24s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:f32aba7f4001dac8a4c800e1baed5482161383c96b8209a6caecc2060bb69f00"/
36s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:c56742d2851f205a116bbd9d523f4eb985c959a178bf2ae03473b205fb399ad8"/
60s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:a0ebd7d7acad2f78e00ac71746fbcef8025414dee5e0f0762a8450b34e695a19"/
61s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:7cdbcd7f4e33f858d27cf05629db18f8c89b41e50738a531302c7f5e2993077c"/
67s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:77dab19803a7fe6cbe2cc813e2ef03cd1652b4912a2f52a4ccd12361e362ed52"/
69s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:d4d80871e5485595799570f2f2f44fc10f251ad61ba8b61c4dfe5a4dee065554"/
EDIT
mutate bad_decode mkt 's/Some(821u16)/Some(822u16)/' 'triad::check_values#s17.assert.1' <<'EDIT'
makoto-source-archive/15 archive-coverage-v167 sha256:cb278903591ef5feb6277f290ecb02f6b2fdfce812e56e678990a4778fa6df0b sha256:b268c28f05637a2b1ad1a74fc4d593574806bcae6aa1f0ca1121d93c43cdf0ce 73
s/"base":"sha256:[0-9a-f]*"/"base":"sha256:41c942a649a5d35f5209c22e62fe00fbaee1278fb60a34f4a63ee9dffa4b8fe1"/
60s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:d0232b63b0e9802b3200889ce35ec298ef84ac9633dd9557a7ca081c069691c1"/
61s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:ea0392bfb7118cca278920fc5ce6043950bd912a9e6f817f3822596bfd575d1c"/
EDIT
mutate bad_encode mkt 's/56u8, 50, 49/56u8, 50, 48/' 'triad::check_values#s18.assert.1' <<'EDIT'
makoto-source-archive/15 archive-coverage-v167 sha256:cb6cd2e0c5b87dfcf11331c59b12d1ddb7bccf5c728727a83b824897f793eb57 sha256:a3760e1f31072d6942f2ba7967ad9eadc4d9420589bcd46e2256c8cd1964ba61 73
s/"base":"sha256:[0-9a-f]*"/"base":"sha256:e59c3329ec0c84c37d7a451536d4e8512853f00f2a741f945d95b873e4088e33"/
61s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:640ad1801b29f8f5b1058c1aae9b71d015e48f071532e27e9dca7fc6c783353c"/
EDIT
mutate bad_enum mkt 's/Some(Band::Outside)/Some(Band::Last)/' 'triad::check_values#s18.assert.1' <<'EDIT'
makoto-source-archive/15 archive-coverage-v167 sha256:7f647e84bbbc9f5d1089c7567bcaabdc80d2b56eb2da3af90c0cfdcd17d0d108 sha256:fc26d3e1ba89067fccb955a54a20a7553efc1db93f9d305ace4012df382c547b 73
s/"base":"sha256:[0-9a-f]*"/"base":"sha256:ad6e8a316c9b5f8d00b8b223033a16202e4ed64097a5915a50d4bb92fc871b28"/
61s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:d989e07fcdf1a0c98290650830314a33e0a323cdd4e8ffa200f18fdaee3404c3"/
EDIT
mutate bad_example spec.mkt 's/Some(821u16)/Some(820u16)/' 'triad::@example3#d.example.2' <<'EDIT'
makoto-source-archive/15 archive-coverage-v167 sha256:ecceda161d992caf543e1cdd6c4aa99a16f6aac00945cef7cbeedcc44750ac2a sha256:5921db53645ce3ed4394cefa56d1393a6f910efe4d09fd07b900e1fd84b22bc1 73
s/"base":"sha256:[0-9a-f]*"/"base":"sha256:01ebf283fbb7ed05f6eef633ad3e6258d149f1c21aac14192f8d7810744916e2"/
66s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:cec9ecf14ab115047426470f9fce5a0fdf6b2e9f1c40a0ba2570b55dcb62a9b1"/
67s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:3568b337c21bffb5a2b67cbdef4bec71ee24bb8ae43bf1bf8644eae9e1ddefa5"/
EDIT
echo 'Replayed 73 decimal conversion statements in both modes and refused eight rebound false sources.'
