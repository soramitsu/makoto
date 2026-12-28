#!/bin/sh
# Complete synthetic banks and drivers frozen against the Python reference.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    bin=$work/target/debug/predicate_trials
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
f=$here/fixtures
c=$here/../count_trials
cd "$work"
reject() {
    if "$bin" "$@" >bad 2>error || [ -s bad ]; then
        echo "accepted damaged input $*" >&2
        exit 1
    fi
    grep -q 'invalid predicate trial' error
}
matches() {
    expected=$1
    shift
    "$bin" "$@" >actual
    test "$(shasum -a 256 actual | cut -d ' ' -f1)" = "$expected"
}
printf reset >reset
set -- reset "$c/ABI.c.in" "$c/PRE.c.in" "$here/BODY.c.in" "$c/TRAPS.c.in"
matches 1fac1ac7fbb5711f3f6388b905bfa65f93d38b38882114c9838faf221f7920f7 harness "$f/rows.json" "$f/model.c.in" "$@"
matches 4bddb0eeab5e69014951b2b9338f561ceb219d2c377b2f0f37da5f505a0008af harness "$f/single.json" "$f/single.c.in" "$@"
matches 1f491018cc049329cb172411f96a25e3bed3cbaca22016fee4c1595b5a83478b cases "$f/rows.json"
matches c0ac883174e42ebc7fe21dc2c53594349e6180b4696d54dab938d84551521331 search "$f/search.json"
sed 's/zT42(/zT42_bad(/' "$f/model.c.in" >changed
reject harness "$f/rows.json" changed "$@"
sed 's/enum kind_zexception/enum other/' "$f/model.c.in" >changed
reject harness "$f/rows.json" changed "$@"
sed 's/enum zSVECmp/float/g' "$f/rows.json" >types
sed 's/enum zSVECmp/float/g' "$f/model.c.in" >changed
reject harness types changed "$@"
sed 's/"d":\[0,1,3,15\]/"d":[0,1,3]/' "$f/rows.json" >changed
reject cases changed
sed 's/"pAnd"/"unknown"/' "$f/rows.json" >changed
reject cases changed
sed 's/128,256,512/128,256/' "$f/rows.json" >changed
reject cases changed
sed 's/8,16,32,64/8,16,32,0/' "$f/search.json" >changed
reject search changed
sed 's/14,15/14,16/' "$f/search.json" >changed
reject search changed
sed 's/128,256,512/128,256/' "$f/search.json" >changed
reject search changed
reject cases "$f/single.json"
echo 'Matched 7,440 predicate trials, 5,120 searches and two C drivers. Rejected ten changes.'

set -- reset "$c/ABI.c.in" "$c/PRE.c.in" "$here/VECTOR.c.in" "$c/TRAPS.c.in"
matches 2b1127c7c6136a4c07f55967cb8a8e4ebfb575d70ed24eaf9a1b692cd3c39523 vector-harness "$f/remaining.json" "$f/remaining.c.in" "$@"
matches ce8aa20cb006860e4d9c43d6cf1b7bb068807026fbfb558c7b7915e6c8857d5b remaining "$f/remaining.json"
sed 's/unit zD0(/unit zBad(/' "$f/remaining.c.in" >changed
reject vector-harness "$f/remaining.json" changed "$@"
sed 's/"s_esize":\[16\]/"s_esize":[65]/' "$f/remaining.json" >changed
reject remaining changed
sed 's/"rsqrt"/"unknown"/' "$f/remaining.json" >changed
reject remaining changed
sed '/"source":"recip"/s/1024,2048/1024,1024/' "$f/remaining.json" >changed
reject remaining changed
sed 's/"n":\[1,2,31\]/"n":[1,2]/' "$f/remaining.json" >changed
reject remaining changed
echo 'Matched the 21-target driver and 4,800 full vector answers. Rejected five changes.'
matches 1e79a750b967254a4ac187145f35d247bf2ec3e8130082311b411396f36c0883 full-harness "$f/projected.json" "$f/projected.c.in" "$@"
matches ed6c3883f31c1d39e2d36c1db9392597be4082a84698212bc9c35fde9d0f4b3d vector "$f/projected.json"
for change in 's/zR30;/zR99;/' 's/zSP_EL0;/zSP_EL1;/' 's/unit zexecute_/unit other_/'; do
    sed "$change" "$f/projected.c.in" >changed
    reject full-harness "$f/projected.json" changed "$@"
done
for change in 's/"cond"/"bad"/' 's/"arg",3/"arg",8/' 's/"z",\["arg",3\],\["lane"\]/"z",["arg",3],-1/' \
              's/"merging":\[0,1\]/"merging":[1]/' 's/"swsize":\[32\]/"swsize":[0]/'; do
    sed "$change" "$f/projected.json" >changed
    reject vector changed
done
echo 'Matched the projected vector driver and 468 register transfers. Rejected eight changes.'
