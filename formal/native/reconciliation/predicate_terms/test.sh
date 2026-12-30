#!/bin/sh
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    checker=$tmp/target/debug/predicate_terms
else
    checker=$(CDPATH='' cd "$(dirname "$1")" && pwd)/$(basename "$1")
fi
mkdir "$tmp/cases"
cd "$tmp/cases"

reject() {
    if "$checker" "$@" > out 2> err || [ -s out ]; then
        echo "accepted $*" >&2
        exit 1
    fi
    grep -qx "invalid decoder predicates" err
}

echo '{}' > tags
cat > src <<'JSON'
["ConditionPassed()","HaveFP16Ext()","A | B | C","UInt(PSTATE.EL) >= 1",["flag","[bitone, _, bitzero]"],"constraint('size in {16, 32, 64})"]
JSON
cat > flow <<'JSON'
[{"zflag":1,"zRn":5},{
 "zgsz31":[[[0,"=","zHaveSME(UNIT)"]],[],[]],
 "zgsz32":[[[1,"=","(zflag == UINT64_C(0b0))"]],[],[]],
 "zghz33":[[[2,"=","zFPSCR_read__1(UNIT)"]],[],[]],
 "zn":[[[3,"sail_unsigned","zRn"]],[],[]]
},[[],[],[],[],[],[]],["feature","flag","register","bind","assert","call"]]
JSON
jq -c '["demo",.,[["zgsz31",1],["zgsz32",2],["z_get_FPSCR_Type_N(zghz33)",3],["z_get_HCR_EL2_Type_TGE(zHCR_EL2)",4]]]' flow > reads
jq -c '[.,{"zflag":[3,1],"zRn":[8,5]},{"n":["UInt(Rn)"]},{},{"n":[[[],2,"UInt(Rn)"]]},[
  [[["assert","HaveSME()"],[["HaveFP16Ext()",1,true],[["flag","0b0"],2,false],[["flag","0b1"],2,true]],3],
   [["assert","zgsz31"],[["zgsz32",2,false]],4]],
  [[["SetBTypeCompatible","SetBTypeCompatible(true)"],[],4],
   [["SetBTypeCompatible","zSetBTypeCompatible(true);"],[],5]]
]]' flow > batch
jq -c '.[5]=[["n","flag"],["zn","zflag"],4,5]' batch > args

# Check association, masked bits, register reads and erased case evidence.
test "$("$checker" terms src)" = '[["condition"],["bool","true"],["or",["id","zA"],["or",["id","zB"],["id","zC"]]],["ge",["unsigned",["state","EL"]],["lit","1"]],["and",["eq",["slice",["id","zflag"],["lit","2"],["lit","2"]],["lit","0b1"]],["eq",["slice",["id","zflag"],["lit","0"],["lit","0"]],["lit","0b0"]]],["or",["or",["eq",["id","zsizze"],["lit","16"]],["eq",["id","zsizze"],["lit","32"]]],["eq",["id","zsizze"],["lit","64"]]]]'
test "$("$checker" compiled reads)" = '[["state","zHaveSME"],["eq",["id","zflag"],["lit","0b0"]],["get","zFPSCR_read__1","N"],["state","HCR_EL2[TGE]"]]'
test "$("$checker" aligned batch)" = '[[[[["eq",["id","zflag"],["lit","0b0"]],false,2,2]],[["fp16"],["final",1,[[1,0],[1,1]]]],["state","zHaveSME"]],[[],[],null]]'
test "$("$checker" projection batch tags)" = '[[["eq",["eq",["field",3,1],["bits",1,0]],["num",0]],[["fp16"],["final",1,[[1,0],[1,1]]]],[["reply","state.zHaveSME"],"assert"]],[["num",1],[],["true",null,null]]]'
test "$("$checker" arguments args tags)" = '[["field",8,5],["field",3,1]]'

# Five initializations are only a Boolean switch for a particular shape.
jq -c '.[1][1].zgaz390=[[[0,"=","INT64_C(8)"],[1,"=","INT64_C(8)"],[2,"=","INT64_C(16)"],[3,"=","INT64_C(32)"],[4,"=","INT64_C(64)"]],[],[]] | .[2]=[["zgaz390",5]]' reads > five
test "$("$checker" compiled five)" = '[["writes",["lit","8"],["lit","8"],["lit","16"],["lit","32"],["lit","64"]]]'

echo '["UnknownHelper(x)"]' > changed
reject terms changed
echo '["UInt(A"]' > changed
reject terms changed
jq -c '.[2][0][1]=0' reads > changed
reject compiled changed
jq -c '.[2][2][1]=2' reads > changed
reject compiled changed
sed 's/zFPSCR_read__1/zEDSCR_read/' reads > changed
reject compiled changed
sed 's/Type_TGE/Type_UNKNOWN/' reads > changed
reject compiled changed
jq -c '.[1][1].zgaz390[0] |= [to_entries[]|.value[2]=(if .key<4 then "true" else "false" end)|.value]' five > changed
reject compiled changed

# An erased final arm must exhaust the scrutinee at that exact source site.
sed 's/"0b1"/"0b0"/' batch > changed
reject aligned changed
jq -c '.[0][0].zflag=2' batch > changed
reject aligned changed
jq -c '.[5][0][0][1][2][1]=3' batch > changed
reject aligned changed
jq -c '.[5][0][1][1][0][2]=true' batch > changed
reject projection changed tags
sed 's/zHaveSME/zHaveSVE/' batch > changed
reject projection changed tags
sed 's/zSetBTypeCompatible(true)/zSetBTypeCompatible(zmissing)/' batch > changed
reject projection changed tags
jq -c '.[5][1]|=reverse' args > changed
reject arguments changed tags
jq -c '.[5][2]=2' args > changed
reject arguments changed tags
jq -c '.[5][3]=3' args > changed
reject arguments changed tags
jq -c '.[0][1].zn[0][0][2]="zflag"' args > changed
reject arguments changed tags
jq -c '.[5][1]=["zn"]' args > changed
reject arguments changed tags
jq -c '.[0][2]|=del(.[0])' batch > changed
reject projection changed tags
cat batch changed > mixed
reject projection mixed tags

# Resolve a guarded integer store and its initializer.
cat > updates <<'JSON'
[{"zflag":1},{
 "zgsz32":[[[1,"=","(zflag == UINT64_C(0b0))"]],[],[]],
 "zx":[[[0,"=","INT64_C(8)"],[2,"=","INT64_C(16)"]],[],[]]
},[[],[],[["zgsz32",2,true]],[]],["init","test","store","zexecute_t(zx);"]]
JSON
jq -c '[.,{"zflag":[3,1]},{"x":["8","16"]},{},{"x":[[[],0,"8"],[[["flag == 0b0",1,true]],2,"16"]]},[["x","zx",3,3,["x","zx","int","int64_t"]]]]' updates > stores
test "$("$checker" writes stores tags)" = '[[[[[],0,0,["lit","8"],[]],[[[["eq",["id","zflag"],["lit","0b0"]],true,1,2]],2,2,["lit","16"],[]]],[[["num",1],["num",8]],[["eq",["field",3,1],["bits",1,0]],["num",16]]],["integer"]]]'
jq -c '.[2].x[1]="8"' stores > changed
reject writes changed tags
jq -c '.[0][1].zx[0][1][2]="INT64_C(32)"' stores > changed
reject writes changed tags
jq -c '.[5][0][3]=2' stores > changed
reject writes changed tags
jq -c '.[4].x[1][0][0][2]=false' stores > changed
reject writes changed tags
jq -c '.[0][1].zgsz32[0][0][2]="(zflag == UINT64_C(0b1))"' stores > changed
reject writes changed tags
jq -c '.[5][0][4][2:]=["bits(5)","lbits"]' stores > changed
reject writes changed tags
jq -c '.[5][0][4]=null' stores > changed
reject writes changed tags
# Preserve both raw histories for the archive and resolve named selectors.
test "$("$checker" histories stores tags | jq -c '.[0][3]')" = '[["writes",["lit","8"],["lit","16"]],["writes",["lit","8"],["lit","16"]]]'
jq -c '.[0][0].zsizze=4 | .[0][1].zx[0][0]=[0,"sail_unsigned","zsizze"] |
       .[1].zsizze=[6,4] | .[2].x[0]="UInt(size)" | .[4].x[0][2]="UInt(size)"' stores > names
test "$("$checker" histories names tags | jq -c '.[0][3]')" = '[["writes",["unsigned",["id","size"]],["lit","16"]],["writes",["unsigned",["id","zsizze"]],["lit","16"]]]'
jq -c '["selector",.,[["zx",3]]]' updates > selector
test "$("$checker" trees selector)" = '[["writes",["lit","8"],["lit","16"]]]'
jq -c '.[2][0][1]=2' selector > changed
reject trees changed
jq -c '.[4].x[1][0][0][2]=false' stores > changed
reject histories changed tags

# The same exhaustive check is used for the final arm and the negative controls.
echo '["[bitzero, _]","0b10","0b11"]' > patterns
test "$("$checker" coverage patterns)" = '["final",2,[[2,0],[3,2],[3,3]]]'
echo '["0b00","0b01","0b11"]' > changed
reject coverage changed
echo '["0b0","0b10","0b11"]' > changed
reject coverage changed
echo '["[bitzero, _]","[bitone, bitx]"]' > changed
reject coverage changed
echo 'decoder predicate terms, write traces and 32 rejected changes'
