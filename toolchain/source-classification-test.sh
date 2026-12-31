#!/bin/sh
# An alternate two-bin classification with a different width, enum and
# input name. Source and statement pins come from independent exports.
set -eu
d=$1
driver=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-classes.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
export LC_ALL=C
refuse() {
    rc=0
    "$d" "$@" > "$work/out" 2> "$work/err" || rc=$?
    if [ "$rc" != 1 ] || [ -s "$work/out" ]; then
        echo "Expected rejection for $*" >&2
        exit 1
    fi
}
p="$work/range"
mkdir -p "$p/src"
cat > "$p/Kamotsu.toml" <<'TOML'
[package]
name = "ranges"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.1.0"

[library]
modules = ["tier"]
TOML
cat > "$p/src/tier.spec.mkt" <<'SPEC'
pub enum Tier { Low, Medium, High }

pub fn classify(value: u16) -> Option<Tier>
    ensures result == (if value < 10 || value > 59 { None }
        else if value < 20 { Some(Tier::Low) }
        else if value < 30 { Some(Tier::Medium) }
        else { Some(Tier::High) });

example classify(29) == Some(Tier::Medium);
example classify(30) != Some(Tier::Medium);
SPEC
cat > "$p/src/tier.mkt" <<'SRC'
pub fn classify(value: u16) -> Option<Tier> {
    if value < 10 || value > 59 { return None; }
    Some(match value / 10 {
        1 => Tier::Low, 2 => Tier::Medium, _ => Tier::High,
    })
}
SRC
pin=$work/range.pin
wire=$work/proofs
cat > "$pin" <<'PIN'
makoto-source-archive/14 archive-coverage-v165 sha256:e569db06e991b86aed83e3f1caae1cb56899797496d58e97ad7937d75be1d50a sha256:a2bcf4ddc3650901a4e1abe1df6801193c720218498165223a2f69c52555fac1 7
PIN
"$driver" lock "$p" > "$work/source.lock"
"$d" source-archive-candidate-v14 "$p" "$work/source.lock" > "$work/candidate"
cmp "$pin" "$work/candidate"
"$d" issue-selections-v14 "$p" "$pin" > "$wire"
[ "$(wc -l < "$wire")" -eq 7 ]
[ "$(grep -c '"method":199}' "$wire")" -eq 2 ]
[ "$(grep -c '"method":200}' "$wire")" -eq 2 ]
awk -F '"' '{ print $4, $8, $12 }' "$wire" > "$work/rows"
cmp "$work/rows" - <<'IDS'
sha256:a59cab387a1fd1b573e1ead4ec6d6e923ccf4723222ea9b93a7425fc877bc336 sha256:f21d36b200c106b84c84760dcf6cb854c156024f4e5dac1311605b0e7540a838 tier::classify#s7.postcondition.1
sha256:a59cab387a1fd1b573e1ead4ec6d6e923ccf4723222ea9b93a7425fc877bc336 sha256:3c3927dbc53b5b67030d6c56dd5646749bde9d5aa6c5c57a67051f36f93491a0 tier::classify#s8.div_zero.1
sha256:a59cab387a1fd1b573e1ead4ec6d6e923ccf4723222ea9b93a7425fc877bc336 sha256:cec9f7aaeb4f149f1fb9221530cdc5aa0303f4792c8c41fe2ff674ea490af1bd tier::classify#s14.postcondition.1
sha256:a59cab387a1fd1b573e1ead4ec6d6e923ccf4723222ea9b93a7425fc877bc336 sha256:97d890fc6ed741148958cc000b1df4f6ad9830088fa8d55ea7e5ae3d7a31fe99 tier::@example1#d.example.1
sha256:a59cab387a1fd1b573e1ead4ec6d6e923ccf4723222ea9b93a7425fc877bc336 sha256:439b36d959a22c8c3e1cd89c6a3c6214cad800af19e4eb526aa0e4a1cdb9befa tier::@example1#d.example.2
sha256:a59cab387a1fd1b573e1ead4ec6d6e923ccf4723222ea9b93a7425fc877bc336 sha256:adeb01eb016ae73c58f3902739f8dd4477c2434bff8885b0c24a2c87b6395b58 tier::@example2#d.example.1
sha256:a59cab387a1fd1b573e1ead4ec6d6e923ccf4723222ea9b93a7425fc877bc336 sha256:4a908c7a503efebfd73cd026000b9e856511d7adb22c4513f5cd79f9e0e78a6e tier::@example2#d.example.2
IDS
for action in build build-checked; do
    "$d" source-selections-v14 "$p" "$pin" "$wire" "--$action" > "$work/verified.c"
    "$driver" "$action-locked" "$p" "$work/source.lock" > "$work/locked.c"
    cmp "$work/verified.c" "$work/locked.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -DMAKOTO_TEST "$work/verified.c" -o "$work/check"
    "$work/check"
done
sed 's/"method":199}/"method":200}/' "$wire" > "$work/changed"
refuse source-selections-v14 "$p" "$pin" "$work/changed" --build
refuse source-selections-v13 "$p" "$pin" "$wire"

# Rebind the source profile, every base and all changed statements.
# Confirm the independent pins describe the edited source by observing
# its open obligations before checking the old procedures against them.
mutate() {
    name=$1
    input=$2
    edit=$3
    bad=$work/$name
    cp -R "$p" "$bad"
    sed "$edit" "$p/src/$input" > "$bad/src/$input"
    IFS= read -r record
    printf '%s\n' "$record" > "$work/false.pin"
    cat > "$work/rebind"
    sed -f "$work/rebind" "$wire" > "$work/rebound"
    code=0
    "$d" source-archive-v14 "$bad" "$work/false.pin" > "$work/report" || code=$?
    [ "$code" = 3 ]
    grep -Fqx "open $4" "$work/report"
    refuse issue-selections-v14 "$bad" "$work/false.pin"
    refuse source-selections-v14 "$bad" "$work/false.pin" "$work/rebound" --build-checked
}
mutate bound tier.spec.mkt 's/value < 30/value < 31/' 'tier::classify#s14.postcondition.1' <<'EDIT'
makoto-source-archive/14 archive-coverage-v165 sha256:62da3796d1351c4ee2b9825a5cbb8e80f926ac64c98270e1400889f3722a08c1 sha256:63caa31ec2ce75c134249819bccdae2c0ac9afa43477e1826c11574211da954f 7
s/"base":"sha256:[0-9a-f]*"/"base":"sha256:bf17a83c6ec0cad86ef130a5f7205afadfd75638bd86389a4bbe06d3fe362221"/
1s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:53af06469c0a1ce3185fbb0aa749f91e87f6011c64d610b8d703b15a86a062a7"/
3s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:46f99f139929ba7290cfeb2f12f1db69c2fa8dce7aee6d0a6eb1fe7ea31a9548"/
5s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:91ad22db7961dd81fd6c03e03e41ac4309cde352e37ec3a70c06b6df3fc405c2"/
7s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:ebcaacc3aed944753311d97d67a9878290e488c863c3ead27dcaccade7f2a953"/
EDIT
mutate arm tier.mkt 's/2 => Tier::Medium/2 => Tier::Low/' 'tier::classify#s14.postcondition.1' <<'EDIT'
makoto-source-archive/14 archive-coverage-v165 sha256:7b697cf53473d291218169a03b1dfad1fe5da167294e24fa985019709e669ee6 sha256:c643d9afd1ca81ebcc20ad4b9415fbc7959464887ab5795e5cab42891b81d49d 7
s/"base":"sha256:[0-9a-f]*"/"base":"sha256:ac3f5e3db68cef681af85c54156f8cda073eccdba633ab76a4bd08f0569c274a"/
3s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:4e063d46e3b115bb55a7e26e3cc39c73294e0284e6a0ce53f36197edc4d5db04"/
EDIT
mutate default tier.mkt 's/_ => Tier::High/_ => Tier::Low/' 'tier::classify#s14.postcondition.1' <<'EDIT'
makoto-source-archive/14 archive-coverage-v165 sha256:b196be2e0dd44d814a8a014cc4971352ab52dcad72c51ed47915372c37a6b9ab sha256:33ea340759f1e1b8a6b4644defe8310d2a40734bf9fbbff9d7816b7514284d3f 7
s/"base":"sha256:[0-9a-f]*"/"base":"sha256:5d8ae6bb58813a15fad0413f566f4a34e3d91926cff9178b72df011a0c8abbc3"/
3s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:d9cfec994bc46ed948ad2395a7844b60b84f944c9b59d14f837805328489a9bf"/
EDIT
mutate example tier.spec.mkt 's/classify(30) !=/classify(30) ==/' 'tier::@example2#d.example.2' <<'EDIT'
makoto-source-archive/14 archive-coverage-v165 sha256:3f1eabd53211d5b20934a9a97bc1d3e809229709d4a3b38728cfc109e2c44bdc sha256:e6c76087ea35a9f695f8032047236857a5313902e17f5afb242a2820f28e1732 7
s/"base":"sha256:[0-9a-f]*"/"base":"sha256:9d6aa223598d857152f996da4793501e26491079b3d954efff29f0d6663cda68"/
7s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:059693361f05c6d9bf116f82966f0f0bdee387949d20c7abb265042a2a37296b"/
EDIT
mutate guard tier.mkt 's/value > 59/value > 58/' 'tier::classify#s7.postcondition.1' <<'EDIT'
makoto-source-archive/14 archive-coverage-v165 sha256:bdc64775842c2b774a7fbcdd3a400762867654e7e296f8c6fd657d03fd71c74c sha256:a12959c007a17e1605912bc21c682809e10e14c5c15d279dd56edca1a54c9912 7
s/"base":"sha256:[0-9a-f]*"/"base":"sha256:8080614e2a3f236425c0ee13d9aec708a80b9c07c56b0f04f352d4741f83d0f1"/
1s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:44b8f1f291bf5aa3f6c67171cc0cb89a0530e5b3b31ee4857aba479d74bee502"/
2s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:40ad8a244d6c4f1cb6570137b4ee922dbbbe597638c633abc9bc4ad30519b513"/
3s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:72cdaa92c0c97f7f6b5d7cc6c7c3809b0f7add245febe11d762b178f23c62729"/
EDIT
mutate division tier.mkt 's@value / 10@value / 11@' 'tier::classify#s14.postcondition.1' <<'EDIT'
makoto-source-archive/14 archive-coverage-v165 sha256:f62e122149bc050c25bf81d4cac7d5630e77a25ca5e2555755797dad63993cb1 sha256:b5e84af5d1ff0cbcd3213258b579ef57ce70be062a15ffaf89b5a588b45fe81c 7
s/"base":"sha256:[0-9a-f]*"/"base":"sha256:c64532085d0ad8c7bd3abf7c19e7a0b41d6b0ddfd6d75ba6fa478c3967348c7a"/
2s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:ee0ca8099565d36d63d4627240ee45c8ed113e2c159c015c98e69b94b5e53a5a"/
3s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:8892ccba62eb2575ec73d56e6ab98c5f78504711efec1efe3daf5504184f64af"/
EDIT
echo 'Verified ranged enum results and both translations. Refused six rebound classification errors.'
