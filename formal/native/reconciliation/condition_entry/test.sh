#!/bin/sh
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    checker=$tmp/target/debug/condition_entry
else
    checker=$(CDPATH='' cd "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$tmp"

reject() {
    if "$checker" "$@" > out 2> err || [ -s out ]; then
        echo "accepted $*" >&2
        exit 1
    fi
    grep -qx "invalid decoder condition" err
}

matches() {
    test "$(shasum -a 256 "$1" | cut -d' ' -f1)" = "$2"
}

# The C and Sail bodies are hashed independently, before any rewriting.
# Braces inside C comments and strings have no control-flow effect.
cat > source <<'SAIL'
    if ConditionPassed() then {
        execute_f()
    };
    ()
SAIL
cat > compiled <<'C'
unit zdecode_f(unit zu)
{
 __label__ end_function_18,end_block_exception_19;
 unit zcbz36;
 { bool zgaz32; zgaz32 = zConditionPassed(UNIT);
   unit zgsz37; if (zgaz32) {
     /* } */ zexecute_f(UNIT); print_string("{");
   } else {zgsz37=UNIT;}
 }
 zcbz36=UNIT;
 end_function_18:;return zcbz36;
 end_block_exception_19:;return UNIT;
}
C
jq -cn --rawfile s source --rawfile c compiled '[[$s,($c|rtrimstr("\n"))]]' > sample
outer="$here/OUTER.c.in"
test "$("$checker" outer sample "$outer")" = '[["16f46a6323f64993669fb2371fb866925380323637a263b5d40eb317a085762f","c23a295873530abd53d5fd5148bf05cd101ded1bf93f242ff460050a1e2a780c"]]'
for edit in 's/ConditionPassed()/true/' 's/        execute/    execute/' \
            's/execute_f()/unknown()/' 's/zConditionPassed(UNIT)/true/' \
            's/if (zgaz32)/if (!zgaz32)/' 's/return zcbz36/return zcbz37/' \
            's/zexecute_f(UNIT)/} zexecute_f(UNIT) {/' 's/zexecute_f(UNIT)/other(UNIT)/'; do
    sed "$edit" sample > changed
    reject outer changed "$outer"
done

# Exercise the production domain sizes, including repeated targets and
# the distinction between calls and parameter positions.
jq -c '
  .[0] as [$s,$c] |
  [range(1022) as $i |
    "zdecode_d\($i)" as $key | "zexecute_f\($i%433)" as $target |
    [range(if $i<157 then 6 else 5 end)] as $args |
    ([$args]+(if $i<56 then [[0,1,2,3,4]] else [] end)) as $xs |
    [$key,$target,($xs+[["extra"]]),$s,($c|sub("zdecode_f";$key)),
     {target:$target,calls:($xs|map([.,[],0])),pruned:[["extra"]]}]
  ]' sample > rows
"$checker" domain rows "$outer" > gates
jq -e '.[2:]==[433,1078,5547] and (.[0]|length)==1022 and (.[1]|length)==1022 and .[1].zdecode_d42=="unit zu"' gates >/dev/null
for edit in '.[0][5].target="other"' '.[0][5].pruned=[]' '.[0][5].calls[0][0]=[]' \
            '.[1]=.[0]' '.[0][0]="other"' '.[1:]'; do
    jq -c "$edit" rows > changed
    reject domain changed "$outer"
done

# The decoder, trace and reply requirement must all agree.
jq -cn '
  [{"f":[]},
   ([range(811) as $i | ["f",0,$i,"x","zx",0,["ConditionPassed"],[]]]
    +[["u",0,0,"x","zx",1,[],[]]]),
   [range(46) as $i | ["f","x\($i)","zx\($i)",0,2,["ConditionPassed"]]],
   [[true],[false]]]
' > usage
"$checker" uses usage > seen
jq -e '(.bindings|length)==811 and .bindings[-1]==["f",0,810] and
       (.locals|length)==46 and .locals[0]==["f","x0","zx0"]' seen >/dev/null
for edit in '.[0]={}' '.[1][0][6]=[]' '.[2][0][3]=1' '.[3][0][0]=false' \
            '.[2]=.[2][1:]' '.[1][0][5]=99'; do
    jq -c "$edit" usage > changed
    reject uses changed
done

cat > base <<'SAIL'
register __currentCond : bits(4)
function ConditionPassed () = {
    return(ConditionHolds(AArch32_CurrentCond()))
}
SAIL
cat > fetch <<'SAIL'
function AArch32_CurrentCond () = {
    return(__currentCond)
}
SAIL
pass="$here/PASS.c.in"
get="$here/GET.c.in"
sed 's/zcbz31/zcbz366/g' "$get" > renamed
test "$("$checker" support base fetch "$pass" "$pass" renamed "$get")" = true
sed 's/bits(4)/bits(5)/' base > changed
reject support changed fetch "$pass" "$pass" renamed "$get"
reject support base base "$pass" "$pass" renamed "$get"
sed 's/zConditionHolds(zgaz31)/zConditionHolds(z__currentCond)/' "$pass" > changed
reject support base fetch changed "$pass" renamed "$get"
reject support base fetch "$pass" "$pass" "$pass" "$get"

cat > prototypes <<'C'

uint64_t zAArch32_CurrentCond(unit);
bool zConditionHolds(uint64_t);
bool zConditionPassed(unit);
C
echo 'extern unit ready;' > layout
echo '{"zdecode_z":"unit zu","zdecode_a":"uint64_t zn, uint64_t zm"}' > parameters
"$checker" harness prototypes layout parameters "$here/NATIVE.c.in" > driver.c
matches driver.c 390ac9533637de2981f15f3c75581a68ccae71dda11f5cdb8f030277caac8954
sed 's/zAArch32_CurrentCond/zOther/' prototypes > changed
reject harness changed layout parameters "$here/NATIVE.c.in"
reject harness prototypes layout parameters layout
echo 1022 > count
"$checker" observations count > expected
matches expected 099137e389371e7f4792e52f1b92293758b8ac4fed9f49447b2531b5fdec8f1a
echo 1 > count
"$checker" observations count > expected
matches expected a503ceea3404e5c8485fffdd3b209569d5fbeaae05305f1206e1f93a0e0a3cdf
echo 1023 > count
reject observations count
echo 'decoder conditions, 256 flag and condition pairs, 114464 skip records and 27 rejected changes'
