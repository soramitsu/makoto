#!/bin/sh
# Use sparse data and recorded solver observations. Never execute image bytes.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
finished=
trap 'status=$?; rm -rf "$dir"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/vector_checks
else
    bin=$(CDPATH="" cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64
    else shasum -a 256 "$1" | cut -c1-64
    fi
}

cd "$dir"
reject() {
    reason=$1
    shift
    if "$bin" "$@" >out 2>err; then exit 1; fi
    test ! -s out
    test "$(cat err)" = "$reason"
}

fixtures=$here/fixtures
gzip -dc "$fixtures/caller.gz" >caller
test "$(digest caller)" = 2deffcebddc40846031afce45bb73a0da660c6fd2ba1f3227c78b078da0e932b
test "$("$bin" canonical caller)" = '[13536,289416,289424,289432,279948,290536,290556,290592,290596,290720,137512,137516]'
"$bin" sweep caller >edits
test "$(digest edits)" = b99d3e4997e9acb8be140be7ccefebdce2aec800e75e0c98eb92f014bf78bf54
printf x >short
reject 'short grouped chain' canonical short
cp caller changed
printf '\000' | dd of=changed bs=1 seek=13536 conv=notrunc 2>/dev/null
reject 'branch 0x34e0' canonical changed

# The independent SLEIGH replay and Sail decoder supply these observations.
gzip -dc "$fixtures/caller-isa.json.gz" >isa
jq '.fetches' isa >fetches
jq '.decoded' isa >decoded
table=$here/../sail_masks/spellings.json
"$bin" caller-plan caller >jobs.json
test "$(digest jobs.json)" = 97573ced3cb2fe6d338e44f0e5bfb269a1bf11cf3b5ed697c582b3423a0c5920
jq -e '(.jobs | length) == 17 and ([.jobs[] | range(.[1];.[2])] == [range(479)]) and
       ([.regions[][]] | unique | length) == 479' jobs.json >/dev/null
"$bin" caller-fetch caller fetches "$table" >request
test "$(digest request)" = a0cf17554424fa6be2c72b4f503c045ecb7b6952fde2e7918ca20c1b86088fa1
"$bin" caller-masks decoded >masks
test "$(digest masks)" = 502c1d9952d34b499ddc2c80f8a89374a8e00ece8f90b7f9d70b57d2d1c743eb
printf 'modeled batch' >modeled
"$bin" caller-report caller modeled isa >summary
test "$(digest summary)" = 2b78238e06dedd3dbc8611e73ff9ad11c269866f884449cbf7a65e103e2f131a
# The Makoto observer names the SLEIGH sources and the solver only.
jq '.versions = {pypcode:"4.1.0",z3:"5.5.0"}' isa >sources
"$bin" caller-report caller modeled sources >out
jq -cj '.versions = {pypcode:"4.1.0",z3:"5.5.0"}' summary | cmp - out
reject '' caller-plan short
reject '' caller-fetch caller fetches short
reject '' caller-fetch changed fetches "$table"
reject '' caller-report changed modeled isa
for change in 'del(.[0])' '.[2][0]+=4' '.[3][1]=2' '.[4][2]=3' '.[5][3]+=1' '.[6][4]=""'; do
    jq "$change" fetches >bad
    reject '' caller-fetch caller bad "$table"
done
for change in 'del(.[0])' '.[0][0]=[661]' '.[1][0]=[83,84]' '.[2][0]=[525]' \
              '.[459][1].Rn=8' '.[459][1].extra=1' '.[467][1].A=1' '.[477][0]=[1]'; do
    jq "$change" decoded >bad
    reject '' caller-masks bad
done
for change in 'del(.costs[2])' '.costs[0][1]=0' '.costs[478][2]=1' '.model.language="other"' \
              'del(.certificates["closure-0-31"])' '.certificates["counter-0-19"][0]="wrong"' \
              '.certificates.other=[]' 'del(.versions.capstone)' '.decoded[459][1].Rt=8' \
              'del(.versions.pypcode)' '.versions = {pypcode:"4.1.0",capstone:"5.0.9"}' '.versions = {pypcode:"",z3:"5.5.0"}'; do
    jq "$change" isa >bad
    reject '' caller-report caller modeled bad
done
echo 'Checked all 479 fetches, 17 proof jobs and 30 altered caller inputs.'

gzip -dc "$fixtures/linked.gz" >chain
gzip -dc "$fixtures/bodies.gz" >bodies
index=$fixtures/linked.json
test "$("$bin" link-layout chain "$index")" = ok
reject 'wrong grouped callee' link-bodies chain bodies
sed 's/12412,12416/12412,12417/' "$index" >bad
reject 'outside instruction section' link-layout chain bad
sed 's/376832,5,5/376832,5,3/' "$index" >bad
reject 'chain mappings' link-layout chain bad
sed 's/305184,2104/305180,2104/' "$index" >bad
reject 'unexpected grouped text' link-layout chain bad
sed 's/13864,40/13864,36/' "$index" >bad
if "$bin" link-layout chain bad >out 2>err; then exit 1; fi
cp chain edited
printf '!' | dd of=edited bs=1 seek=160 conv=notrunc 2>/dev/null
if "$bin" link-layout edited "$index" >out 2>err; then exit 1; fi

accesses=$fixtures/accesses.json
test "$("$bin" layout "$accesses" 1088)" = '[1456,816,1088]'
reject 'wrong batch depth' layout "$accesses" 544
edit_access() {
    sed "$1" "$accesses" >changed
    reject "$2" layout changed 1088
}
edit_access 's/"stack",144,8,true/"stack",160,8,true/' 'caller frame escape'
edit_access 's/"header",16,8,false/"header",16,8,0/' 'caller access shape'
edit_access 's/"header",16,8,false/"header",0,8,false/' 'column header read'
edit_access 's/"output",0,8,true/"output",8,8,true/' 'tuple write'
edit_access 's/"output",0,8,true/"output",96,8,true/' 'tuple transfer'
edit_access 's/"capture",0,8,false/"capture",8,8,false/' 'capture read'

observe() {
    "$bin" requests "$1" >requests.json
    test "$(digest requests.json)" = "$2"
    "$bin" check "$1" "$fixtures/$1.json" >out
    cmp out "$fixtures/$1.json"
    sed "$3" "$fixtures/$1.json" >changed
    reject 'unexpected vector observation' check "$1" changed
}
observe caller 6099cb98d9efaf36781b669d7d8cae9209517bc5c3767b10be7aac7d4e3b9d45 's/358/357/'
observe selector 5cb98ee44441ee8fa6292b91b2990c7ea006dceddc8fe508b77e2afe9b8a8d20 's/false/true/'
observe result 5f54a4e0e7d65f19c5daf598de10e9705df91a24fba2f72a53fd766f2466946b 's/counterexample/accepted/'

# Independent symbolic substitutions captured on the synthetic selector.
gzip -dc "$fixtures/selector-wire.gz" >wire
"$bin" selector <wire >bindings
test "$(digest bindings)" = 8bf32f79b9a8fa726caee1f259ca2e35e89c5cd2a55fea9a7e2d450f45e74905
bad_wire() {
    cp wire edited
    printf '%b' "$2" | dd of=edited bs=1 seek="$1" conv=notrunc 2>/dev/null
    if "$bin" selector <edited >partial 2>err; then exit 1; fi
    test "$(cat err)" = "$3"
}
bad_wire 8 '\001' 'selector branch'
bad_wire 24 '\143' 'uninitialized selector register'
bad_wire 72 '\377' 'selector read'
bad_wire 736 '\010' 'selector spill'
bad_wire 792 '\300' 'uninitialized selector spill'
head -c 23895 wire >truncated
if "$bin" selector <truncated >partial; then exit 1; fi
gzip -dc "$fixtures/selector-code.gz" >code
head -c 6108 code >scalar
tail -c 1688 code >batch.bin
printf 'selector fixture' >image
test "$("$bin" selector-plan 1 scalar)" = '[350,927,257,1024,957,1012,[[64,4044357343,false],[924,1323336704,true],[927,4043406623,false]]]'
"$bin" selector-report 1 "$fixtures/selector-observations.json" image batch.bin scalar >summary
cmp "$fixtures/selector-report.json" summary
sed 's/(sat)/(unknown)/' "$fixtures/selector-observations.json" >bad
reject 'unexpected selector failure' selector-report 1 bad image batch.bin scalar
sed 's/\[1,1,1\]/[1,0,1]/' "$fixtures/selector-observations.json" >bad
reject 'unreachable scalar header' selector-report 1 bad image batch.bin scalar
printf '\000' | dd of=scalar bs=1 seek=256 conv=notrunc 2>/dev/null
reject 'stale selector mutation' selector-plan 1 scalar

# Both sparse pairs preserve the eight calls. Slices also changes the
# location pages. The identity and signature checks need a whole archive.
gzip -dc "$fixtures/before.gz" >before
change() {
    cp "$kind" changed
    printf '%b' "\\0$2" | dd of=changed bs=1 seek="$1" conv=notrunc 2>/dev/null
    reject "$3" compare "$kind" before "$fixtures/before.json" changed "$index"
}
for kind in chain slices; do
    index=$fixtures/$kind.json
    gzip -dc "$fixtures/$kind.gz" >"$kind"
    "$bin" compare "$kind" before "$fixtures/before.json" "$kind" "$index" >out
    cmp "$fixtures/$kind-report.json" out
    "$bin" edits "$kind" "$index" >plan
    : >errors
    i=0
    while test "$i" -lt 10; do
        "$bin" mutate "$kind" plan "$i" >control
        if "$bin" compare "$kind" before "$fixtures/before.json" control "$index" >extra 2>>errors; then exit 1; fi
        test ! -s extra
        i=$((i+1))
    done
    "$bin" mutate "$kind" plan 10 >control
    test "$(od -An -tu1 -j3000 -N1 control | tr -d ' ')" = 1
    # The sparse fixtures have no signature. Supply the final observation
    # from image_fields here. The archive driver checks the actual page.
    if "$bin" observed out plan errors >extra 2>/dev/null; then exit 1; fi
    printf 'code slot 0\n' >>errors
    "$bin" observed out plan errors >result
    grep -q 'code slot 0' result
    sed 's/code slot 0/code slot 1/' errors >wrong
    if "$bin" observed out plan wrong >extra 2>/dev/null; then exit 1; fi
    if "$bin" mutate "$kind" plan 11 >extra 2>/dev/null; then exit 1; fi
    if [ "$kind" = chain ]; then
        test "$(digest plan)" = 22cf3e617450ee9ba8859b4bd7ce1a45ab2637dae746bb53971835108f00ac66
        line=36880
    else
        test "$(digest plan)" = b0c6c16b5fd68aa57f0560a2d5688fcd92c80975d98d8b06b92e71761a86e65c
        line=53264
    fi
    change 5408 330 'unexpected Rust loop difference'
    change 8812 064 'different Rust call destination'
    change 8790 040 'Rust location outside constants'
    change 8788 050 'different pointer calculation'
    change "$line" 145 'different Rust location metadata'
    change 34112 162 'wrong Rust location file'
    change 26176 020 'different Rust number formatter'
    change 34137 144 'different Rust panic text'
    change 17224 022 'unexpected slice failure instructions'
    change 17280 361 'different Rust call destination'
    sed 's/true,\[[0-9]*,/true,[/' "$index" >missing
    reject 'Rust location fixups' compare "$kind" before "$fixtures/before.json" "$kind" missing
done
echo 'Checked 479 instruction edits, 146 accesses, 36 observations and both Rust layouts.'
finished=yes
