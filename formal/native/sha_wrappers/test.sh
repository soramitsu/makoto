#!/bin/sh
# Exercise linked SHA wrappers against the reduced release projection.
set -eu
export LC_ALL=C
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/test-wrappers.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' INT HUP TERM
case $# in
    0) cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
       "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
       tool=$tmp/target/debug/sha_wrappers ;;
    1) case "$1" in /*) tool=$1 ;; *) tool=$PWD/$1 ;; esac ;;
    *) echo 'usage: test.sh [CHECKER]' >&2; exit 2 ;;
esac
cd "$tmp"
gzip -dc "$here/fixture/core.json.gz" >core
gzip -dc "$here/fixture/words.gz" >words
for f in ranges index linkage; do cp "$here/fixture/$f.json" "$f"; done
"$tool" final-fragment core >selected
printf %s 5a9a9efb7c13e78bdb74e68285f4d85023bc480040aed4ec726c0310aa9a1fba >digest
if [ -n "${MAKOTO_CORE_TABLES:-}" ]; then
    "$MAKOTO_CORE_TABLES" digest-no-spans core selected >resolved
    cmp digest resolved
fi
"$tool" final-compare words index linkage core ranges digest >packet
head -n 1 packet >got
cmp "$here/fixture/report.json" got
tail -n +2 packet >ShaFinal.lean
dd if=words of=sha2 bs=1 skip=2332 count=280 2>/dev/null
dd if=words of=sha512 bs=1 skip=5980 count=704 2>/dev/null
observe() {
    "$tool" "final-$1" words index linkage "$here/fixture/$2.json" "$3"
}
for name in sha2 sha512; do
    for mode in trace zero guard; do
        observe "$mode" "$name" "$name" >"$name-$mode"
    done
done
# Both changes must make it to their independent negative checks.
cp sha512 shifted
printf '\011' | dd of=shifted bs=1 seek=209 conv=notrunc 2>/dev/null
observe zero sha512 shifted >changed
cp sha2 overlap
printf '%b' '\0240\0243\0000\0321' | dd of=overlap bs=1 seek=96 conv=notrunc 2>/dev/null
observe overlap sha2 overlap >reason
printf %s 'bzero at 0x984: [-56,-48) intersects guard [-56,-48)' >expected
cmp expected reason
shasum -a 256 -c - <<'EXPECTED'
dda2335b8630b98f5a28f1e4075c0e34a72a0de5631f54fb05fd2139350f3a76  selected
a1dc95df4fc5272491152ebdcb1cf90cbab139073f8cde8f3c5d5b227554d3f5  ShaFinal.lean
df3c977b5599edc5d6246028fd5a07fa8ac762c7695d16e2cc1bd3a7ede6dd82  sha2-trace
8cbedeffc0ddd3ae67f56ea461a6a9c0d6ed47b0ebb2e465dadd63fafb077f03  sha2-zero
f4816a00c37c21057f51576cad936412617f23206955eef94eafefec95c47fe0  sha2-guard
32cd4345da521430a9f89ea667ba9dbe2b23fd638fc3d74515482a983d89e5f3  sha512-trace
213e03d6ddb998db3ccf34c6b1ae3d03e307777c8339343a8a868c1f8eaf400b  sha512-zero
1f250cdec74cec3f734aef9e9573962b1ace6af12726c6e4ef1de3cd8805da27  sha512-guard
ea4d33e6b0b232beff4cd99840d81fa11aaa571bae41bbbaa5f935649358b9e3  changed
EXPECTED

refuse() {
    status=0
    "$tool" "$@" >partial 2>error || status=$?
    if [ "$status" != 1 ] || [ -s partial ] || [ ! -s error ]; then
        echo "failed refusal: $*" >&2
        exit 1
    fi
}
# Original and substituted bytes are decimal. Check the original before
# each edit so that a layout change cannot silently move a control.
check=final
edit() {
    cp words altered
    test "$(od -An -tu1 -j "$1" -N1 words | xargs)" = "$2"
    printf '%b' "\\0$(printf '%03o' "$3")" | dd of=altered bs=1 seek="$1" conv=notrunc 2>/dev/null
    if [ "$check" = final ]; then
        refuse final-compare altered index linkage core ranges digest
    elif [ "$check" = digest ]; then
        refuse digest-compare altered index linkage core ranges iv pin
    else
        refuse fixture-compare altered index linkage core ranges available
    fi
}
edit 2333 131 135
edit 2368 168 40
edit 2397 48 52
edit 2412 9 41
edit 2433 22 18
edit 2441 226 230
edit 2456 36 37
edit 2478 125 124
edit 2481 13 9
edit 2496 26 27
edit 2513 38 34
edit 2568 137 169
edit 2604 192 193
edit 5981 67 71
edit 6020 168 40
edit 6056 192 193
edit 6172 9 41
edit 6189 5 1
edit 6201 194 198
edit 6216 240 241
edit 6241 106 110
edit 6245 245 241
edit 6261 253 249
edit 6384 198 199
edit 6393 0 4
edit 6456 43 11
edit 6520 246 214
edit 6552 0 32
edit 6573 1 5
edit 6632 168 136
edit 6676 192 193
refuse final-overlap words index linkage "$here/fixture/sha2.json" sha2
refuse final-guard words index linkage "$here/fixture/sha2.json" overlap
refuse final-compare words index linkage core ranges selected
refuse final-compare words index linkage core ranges digest extra
echo 'Matched 576 valid finalizer cases, 4 width failures, 31 changed instructions and two independent observer controls.'

# The closed fixtures have different code and reachable constant ranges.
# Compare the full ordered writes, incoming loans and static guard sites.
closed=$here/fixture/closed
gzip -dc "$closed/words.gz" >words
gzip -dc "$closed/core.json.gz" >core
cp "$closed/ranges.json" ranges
cp "$closed/available.json" available
"$tool" fixture-compare words index linkage core ranges available >packet
head -n 1 packet >got
cmp "$closed/report.json" got
tail -n +2 packet >ShaTests.lean
observe_fixture() {
    "$tool" "fixture-$1" words index linkage core ranges "$closed/$2.json" "$3"
}
closed_test() {
    dd if=words of=body bs=1 skip="$2" count="$3" 2>/dev/null
    observe_fixture writes "$1" body >"fixture-$1-writes"
    observe_fixture loans "$1" body >"fixture-$1-loans"
    if [ "$1" != 29 ]; then
        observe_fixture guard "$1" body >"fixture-$1-guard"
    fi
    # Check each domain control at the stage that owns its diagnosis.
    case $1 in
        17)  at=57;  bytes='\0147'; expected='overlapping SHA test loans' ;;
        27)  at=120; bytes='\0200'; expected='invalid SHA tag' ;;
        151) at=52;  bytes='\0340\0377\0077\0221'; expected='stack bounds' ;;
        *) at='' ;;
    esac
    if [ -n "$at" ]; then
        cp body wrong
        printf '%b' "$bytes" | dd of=wrong bs=1 seek="$at" conv=notrunc 2>/dev/null
        refuse fixture-loans words index linkage core ranges "$closed/$1.json" wrong
        test "$(head -n 1 error)" = "$expected"
    fi
    if [ "$1" = 17 ]; then
        refuse fixture-overlap words index linkage core ranges "$closed/17.json" body
        printf '%b' '\0223' | dd of=body bs=1 seek=57 conv=notrunc 2>/dev/null
        observe_fixture overlap 17 body >fixture-17-reason
        refuse fixture-guard words index linkage core ranges "$closed/17.json" body
    fi
}
closed_test 15 3276 1212
closed_test 16 4488 428
closed_test 17 4916 112
closed_test 27 7844 396
closed_test 28 8240 684
closed_test 29 8924 8
closed_test 151 39684 272
shasum -a 256 -c - <<'EXPECTED'
d3b726df5a684e4c8c828f35417a744720f9b941e931498a7c8175a36b196dc4  fixture-15-writes
e5ff1874fc2c5b7cecf42c8ff0799cdb7b4a8db9af05a62f57619c1fe49d9b6c  fixture-151-writes
9156e74ce3add428ea72d5b0cfec7228e806b344f8c9cbfe13d1151b9194897b  fixture-16-writes
f0f11e966bb0c35d06b08ea6502ec0e43ed73bab4ae0d529595ea38890e02a4a  fixture-17-writes
0df7da31b1e40b64f964d7bb483e355514aefaf672f099d1a7fdb94518b43ace  fixture-27-writes
cbaf9965a3565b74e38bdb6ffe73a550e9ff83f12dc8b0857bf6b3489afa36ac  fixture-28-writes
68b9354090c3fd392410b7c4924445a6303700433c9f1cbed1e4181b8e584b6d  fixture-29-writes
de0d6bde640c38b2eea61f80978a6a60fd1f08dcd0fe18cd1cd80c6693eda804  fixture-15-loans
9d8fb291f3b1a7377e69b3778137052e9381486cd0c4b6c03f8e3ef78b31524e  fixture-151-loans
ed74445771bbc72b652440758a4d8a635cb1f014b6185879afdbcc5b3d614298  fixture-16-loans
17edba9743b8ed46da98fcf5dd707af183835cc82b50f0e84040c2845daefdbe  fixture-17-loans
58fcffec69121e5101803ec2029c71115c88a2e32ab19ebac83ec960f16f3f97  fixture-27-loans
ca5f505ff0d4071e319b354b886bbd1dce2f00cab65f262e286a865b6d9570ad  fixture-28-loans
4f53cda18c2baa0c0354bb5f9a3ecbe5ed12ab4d8e11ba873c2f11161202b945  fixture-29-loans
d7dfef19e6a564d9b760f1abdc615f0f74396be311ec771230fc86eaee416d99  fixture-15-guard
3ddbdf69a071b8241d8792283d006c59c1ed32ac8fda56726d000f9ff26ff0ef  fixture-151-guard
f16e9b4df65f10a16cb4c7a1b46960cc7c798db123c46f433b487ac88fe9799f  fixture-16-guard
f06a15bec21c0cff079353eba2be472c2094b93cfda1e54f170b23485c8af5d4  fixture-17-guard
351e186896684416338d99c54436f8885e412eb9591c651eda615563aedd6b88  fixture-27-guard
e994d23c35d70f8a2aa062ac663bdd95e878f5e67cbe3d08ca946bc4634e8235  fixture-28-guard
b6a656b2e14d162a963a0b0513f1fe6ab9ca49502dd354363886262efe6a70e9  fixture-17-reason
30259dea801d89a437b66e767c200f1419eacaa83e4368efa084469b573c21b7  ShaTests.lean
EXPECTED
echo '[]' >empty
refuse fixture-compare words index linkage core ranges empty
grep -q 'unproved closed test return or callee' error
refuse fixture-compare words index linkage core ranges available extra
refuse fixture-compare words index linkage core empty available
check=fixture
edit 3277 87 83
edit 3360 255 254
edit 3452 232 233
edit 3624 189 188
edit 3784 149 148
edit 3964 104 105
edit 4060 147 146
edit 4116 66 67
edit 4220 107 106
edit 4276 26 27
edit 4380 67 66
edit 4432 243 242
edit 4460 0 32
edit 4489 3 7
edit 4752 163 162
edit 4804 217 216
edit 4856 137 136
edit 4884 0 32
edit 4917 67 71
edit 4980 236 237
edit 5008 0 32
edit 7845 79 75
edit 7968 191 190
edit 8040 173 172
edit 8116 154 155
edit 8188 136 137
edit 8216 0 32
edit 8241 111 107
edit 8664 97 96
edit 8764 115 114
edit 8864 47 46
edit 8892 0 32
edit 8925 0 4
edit 8928 192 193
edit 8924 0 32
edit 39685 67 71
edit 39740 154 155
edit 39784 143 142
edit 39820 134 135
edit 39856 125 124
edit 39900 114 115
edit 39928 0 32
grep -q 'unproved closed test return or callee' error
echo 'Matched seven closed tests, six guarded entries, 42 instruction edits and the SHA-224 overlap control.'

# The same projection includes four production callers, their source
# definitions and the constant tables read before the stream cut.
fixtures=$here/fixture/digest
gzip -dc "$fixtures/baselines.gz" >iv
"$tool" digest-fragment core >selected
printf %s 6efa932bc5aa819f198a0bc2ba6930b348a988f6cf4a9a8ae5b38606963267b9 >pin
if [ -n "${MAKOTO_CORE_TABLES:-}" ]; then
    "$MAKOTO_CORE_TABLES" digest-no-spans core selected >resolved
    cmp pin resolved
fi
if [ -n "${MAKOTO_INITIAL_EFFECTS:-}" ]; then
    "$MAKOTO_INITIAL_EFFECTS" baselines core >resolved
    cmp iv resolved
fi
"$tool" digest-compare words index linkage core ranges iv pin >packet
head -n 1 packet >got
cmp "$fixtures/report.json" got
tail -n +2 packet >ShaDigest.lean
digest_case() {
    dd if=words of=body bs=1 skip="$2" count="$3" 2>/dev/null
    "$tool" digest-guard words index linkage core ranges iv "$fixtures/$1.json" body >"guard-$1"
}
digest_case 11 2852 352
digest_case 22 6684 484
digest_case 150 39332 352
digest_case 10 2612 240
refuse digest-overlap words index linkage core ranges iv "$fixtures/10.json" body
printf '%b' '\0250\0343\0000\0321' | dd of=body bs=1 seek=180 conv=notrunc 2>/dev/null
"$tool" digest-overlap words index linkage core ranges iv "$fixtures/10.json" body >reason
printf %s 'finalizer at 0xaec overlaps guard [-72,-64)' >expected
cmp reason expected
refuse digest-guard words index linkage core ranges iv "$fixtures/10.json" body
"$tool" digest-domains words index linkage core ranges iv >loans
# Passing the context as the result buffer is locally in bounds. The
# domain observer must expose the alias for the separate Lean control.
cp words alias
printf '%b' '\0350\0003\0000\0252' | dd of=alias bs=1 seek=2792 conv=notrunc 2>/dev/null
"$tool" digest-domains alias index linkage core ranges iv >alias-loans
cp words tail
printf '%b' '\0027' | dd of=tail bs=1 seek=2799 conv=notrunc 2>/dev/null
refuse digest-domains tail index linkage core ranges iv
grep -q 'uncertified tail' error
shasum -a 256 -c - <<'EXPECTED'
44bec80f3e51e49bef1136afc902fb01f2e5f5d8be448362d5d7d095bb3a9d92  iv
02a5329ea6a20acf3e8d08b7494aa51a8d82feae27d1ccd74ffc8665c64e9a19  selected
dfdf0dcc84942b40637a65e163091077f52d0b16e4fd248c1b71b97b60d1fc5e  ShaDigest.lean
e07b9642ed634908c2ced4320b6411b6238bf801313e0e2a377f614a3add04de  guard-10
98b4bc8589955c20ae3f7734e81b549ae08410a26d6fa7c509770f356a17e9a1  guard-11
f7a2a77d031911464943a12ec807127ce8b670061f973eeb58027ad0d48db9c9  guard-150
dd847c4e3c7eeedcd12e4a1c5aa4b8e759a1f9cb78a93a9a3675afd8f5991d6a  guard-22
7a757cae8b78a9e0d1e93eaabacf4cc00692879cd7da881280c1448a18796454  loans
10007787f1f88433944365bc09c8d5f4d03da99b359a3ee581d30b90782afb29  alias-loans
EXPECTED
refuse digest-compare words index linkage core ranges iv digest
grep -q 'review signed digest composition' error
refuse digest-compare words index linkage core ranges iv pin extra
refuse digest-compare words index linkage core ranges empty pin
refuse digest-domains words index linkage core empty iv
check=digest
edit 2613 131 135
edit 2712 128 160
edit 2717 21 17
edit 2729 5 1
edit 2733 1 5
edit 2736 33 1
edit 2748 219 218
grep -q 'compressor or block argument mismatch' error
edit 2756 244 212
edit 2796 140 141
edit 2844 192 193
edit 2853 195 199
edit 2960 128 160
edit 2965 21 17
edit 2977 5 1
edit 2981 1 5
edit 2984 33 1
edit 2996 157 156
edit 3004 244 212
edit 3048 77 76
edit 3196 192 193
edit 6685 95 91
edit 6980 128 160
edit 6985 25 29
edit 6997 5 1
edit 7001 1 5
edit 7004 33 1
edit 7016 40 41
edit 7024 244 212
edit 7112 229 228
edit 7160 192 193
edit 39333 195 199
edit 39500 128 160
edit 39505 21 17
edit 39517 5 1
edit 39521 1 5
grep -q 'incorrect block fill or compression threshold' error
edit 39524 33 1
edit 39536 238 239
edit 39544 244 212
edit 39588 158 159
edit 39676 192 193
echo 'Matched four digests, 33 domains at 26 calls, four guard traces and 40 changed instructions.'
