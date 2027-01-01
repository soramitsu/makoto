#!/bin/sh
# Length guards, projected option clauses and singleton equality.
set -eu
export LC_ALL=C
d=$1
driver=$2
kit=$3
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
pins=$here/source-pinned
pin=$pins/lengths.pin
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-lengths.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
root=$work/lengths
wire=$work/proof
model=source-model-v16
issue=issue-model-selections-v16
check=source-model-selections-v16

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

cp -R "$pins/lengths" "$root"
"$driver" lock "$root" > "$work/lock"
refuse 3 source-model-candidate-v15 "$root" "$work/lock"
grep -Fxq 'open lengths::preserve#d.lemma.1' "$work/err"
"$d" source-model-candidate-v16 "$root" "$work/lock" > "$work/candidate"
cmp "$pin" "$work/candidate"
"$d" "$model" "$root" "$pin" > "$work/report"
grep -q '^total 15 established 8 .* length_facts 1 matched_projections 1 singleton_reads 1 .*open 0$' "$work/report"
grep -Fxq '15 source model obligations verified, including 0 checked weakenings.' "$work/report"
"$d" "$issue" "$root" "$pin" > "$wire"
test "$(wc -l < "$wire")" -eq 15
test "$(grep -c '"profile":"makoto-model-selection/16","method":[1-9][0-9]*}$' "$wire")" -eq 15
for method in 527 528 529; do
    test "$(grep -c '"method":'"$method"'}$' "$wire")" -eq 1
done
# Compare ordered identities against the fifteen independently verified S0 claims.
awk -F '"' '$8 != $16 {exit 1} {print $12, $8}' "$wire" > "$work/goals"
test "$(shasum -a 256 < "$work/goals" | cut -d' ' -f1)" = 97db9b5fa920cb8549ea046288e63bd1785706a64dfa34928f0812545ffdb803
"$d" "$check" "$root" "$pin" "$wire" > "$work/replayed"
grep -Fxq '15 declared library source proofs independently replayed.' "$work/replayed"
for action in build build-checked; do
    "$d" "$check" "$root" "$pin" "$wire" "--$action" > "$work/verified.c"
    "$driver" "$action-locked" "$root" "$work/lock" > "$work/locked.c"
    cmp "$work/verified.c" "$work/locked.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types -DMAKOTO_TEST "$work/verified.c" -o "$work/test"
    "$work/test"
done
refuse 1 source-model-selections-v15 "$root" "$pin" "$wire"
sed '4s/"method":/"method":0/' "$wire" > "$work/malformed"
if cmp -s "$wire" "$work/malformed"; then exit 1; fi
refuse 1 "$check" "$root" "$pin" "$work/malformed" --build

sed 's/"method":528}/"method":529}/' "$wire" > "$work/wrong"
refuse 1 "$check" "$root" "$pin" "$work/wrong" --build-checked

# Change one contract at a time. Each fresh pin binds
# the resulting source and claims, including the false proposition.
f=src/lengths.proof.mkt
check_false() {
    other=$pins/lengths_$1.pin
    sed "$2" "$pins/lengths/$f" > "$root/$f"
    "$driver" lock "$root" > "$work/changed.lock"
    test "$(cut -d' ' -f2 "$work/changed.lock")" = "$(cut -d' ' -f3 "$other")"
    refuse 3 source-model-candidate-v16 "$root" "$work/changed.lock"
    refuse 3 "$model" "$root" "$other" --build
    grep -Fxq "open lengths::$3" "$work/err"
    refuse 1 "$issue" "$root" "$other"
    test "$(grep -c "$4" "$work/rebound")" -eq 15
    refuse 1 "$check" "$root" "$other" "$work/rebound" --build-checked
}

sed \
    -e 's/sha256:63ca180974e97dd8d2ab9ddb35c57ea6d17dd5d69365c2f2690883e220536d78/sha256:2adb7a61691ef8ef505101a52db4694b32ecb58e100b16bfda7fdf817bd1c7c7/g' \
    -e '1s/sha256:b8960efdb64feb046c18c05083d6b0dd63d473f90b3bc98101c78e20934e2fd1/sha256:b8f044db44c311b9c73bf3f42e3f33378f8c5f90cb046a9c701930a05b117ea4/g' \
    -e '2s/sha256:3853e68dfbc9218bd146ce580a23fe9ef3a4ce0820b5b065af4ede8be4155da3/sha256:550fa4acc246019e40732c706a320633a9989b37b4cdb45d3200eff358eee2da/g' \
    -e '3s/sha256:ddccfd7ef35ec7512bf129de789dde175e5a536b8374c29978116ad754764cfd/sha256:b4ab44fb6302f9aa7e8b016a1f884612bfd790fe761260a366c291f69c349e84/g' \
    -e '4s/sha256:4ba75070cf6e18f8136e7eecc53e7dd2d63c6e55d2bda69e514a2f84e0fc3030/sha256:6a647eff861877190c1d3c45f904b99fbf4f90aa64a306ee20a0b54d3785894a/g' \
    "$wire" > "$work/rebound"
check_false wrong 's/requires output.len() == 3/requires output.len() == 1/' 'preserve#d.lemma.1' '2adb7a61691ef8ef505'

sed \
    -e 's/sha256:63ca180974e97dd8d2ab9ddb35c57ea6d17dd5d69365c2f2690883e220536d78/sha256:342df5c7b5923d6e52cf27b7893970c6b8b09517b42e0ae845c9f3261787f59d/g' \
    -e '5s/sha256:b8556dc0dcab03e36b7f779d866912643861aaa7897a3548f3e9dbd2b2e43224/sha256:da2ca602b4518f819c5dbd717449b36d5ec4e753671fa673951bba5453807d57/g' \
    "$wire" > "$work/rebound"
check_false branch 's/Some(e) => e.at == 2,/Some(e) => e.at == 3,/' 'locate#d.lemma.1' '342df5c7b5923d6e52c'

sed \
    -e 's/sha256:63ca180974e97dd8d2ab9ddb35c57ea6d17dd5d69365c2f2690883e220536d78/sha256:c14967982da3fec7133eccf9811297b245234ddb319aa0bca03ff4f8b30ab31f/g' \
    -e '6s/sha256:52f31e18f0f0a638196b91deca6d6bfc3ff4cbda3174dfab34b7b39ec68e2255/sha256:28c3f451a1c9a452e430ce7599640e252ce6854cae24f0feb6af07b725aa244c/g' \
    -e '7s/sha256:6c044e792e88cb2bc3ae1e5411cd3001de9e7081b18068d3d130d0190bb95236/sha256:82abaaa57edc499e66cf3c7c6f373262a9e4e6a1e73a5dd270b61d99bb8d2836/g' \
    -e '8s/sha256:59fcabde1292f7f1f59a60409d9b59892bd563a997f0eb9e4d05cce981aed6f7/sha256:d41e167906aaa9cbf1e5fb2b75ff3226b85e2bf33217d659abd640469fe01f38/g' \
    "$wire" > "$work/rebound"
check_false notsole '/^lemma singleton/,$s/requires output.len() == 1/requires output.len() == 2/' 'singleton#d.lemma.1' 'c14967982da3fec7133'

sed \
    -e 's/sha256:63ca180974e97dd8d2ab9ddb35c57ea6d17dd5d69365c2f2690883e220536d78/sha256:448613c4d0884ccc3ebc879f02563d4dd5f2a9c1b610a9186e784e981eace7c4/g' \
    -e '1s/sha256:b8960efdb64feb046c18c05083d6b0dd63d473f90b3bc98101c78e20934e2fd1/sha256:f79f4a43f65dbf57e006d7df234bff8ac2273d326cdda7cf3d0408ad845f9120/g' \
    -e '2s/sha256:3853e68dfbc9218bd146ce580a23fe9ef3a4ce0820b5b065af4ede8be4155da3/sha256:39e98a702c4035f3c5f1d3a44ef3304d1c9ae0c8acb5a3e0b56896d17a80d8c5/g' \
    -e '3s/sha256:ddccfd7ef35ec7512bf129de789dde175e5a536b8374c29978116ad754764cfd/sha256:3bddf44c844715633240143d634f5edca97c9b4465ac5faffb2a38236e07a379/g' \
    -e '4s/sha256:4ba75070cf6e18f8136e7eecc53e7dd2d63c6e55d2bda69e514a2f84e0fc3030/sha256:9ba0d8f6a88ea1f9af8b446672a1cd0301bd2ab3dce76e4006e5ce13cde6423d/g' \
    "$wire" > "$work/rebound"
check_false unknown 's/requires output.len() == 3/requires output.len() >= 1/' 'preserve#d.lemma.1' '448613c4d0884ccc3eb'

# Keep all unproved goals in the ordinary hex archive open by ID.
module=$kit/libraries/hex
"$driver" lock "$module" > "$work/hex.lock"
cmp "$kit/locks/hex" "$work/hex.lock"
sed 's@model/13 archive-coverage-v188@model/16 archive-coverage-v194@' "$pins/hex.pin" > "$work/hex.pin"
refuse 3 "$model" "$module" "$work/hex.pin" --build-checked
cmp "$pins/hex-v16.open" "$work/err"
test "$(wc -l < "$work/err")" -eq 26
echo 'Verified fifteen claims, rejected four false variants and confirmed the 26 open hex obligations.'
