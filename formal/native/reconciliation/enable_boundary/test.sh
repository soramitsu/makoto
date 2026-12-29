#!/bin/sh
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    checker=$tmp/target/debug/enable_boundary
else
    checker=$(CDPATH='' cd "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$tmp"

reject() {
    if "$checker" "$@" > out 2> err || [ -s out ]; then
        echo "accepted $*" >&2
        exit 1
    fi
    grep -qx "invalid SVE exception boundary" err
}

cat > sail <<'SAIL'
function __IMPDEF_boolean x = {
    return(ImpDefBool(x))
}
function ImpDefBool x = {
    if x == "first" then { return(true) }
    else if x == "EL3 trap priority when SDD == '1'" then {
        return(false)
    }
}
function HaveEL(el) = true
bitfield EDSCR_Type : bits(32) =
{
    SDD : 16..16,
    STATUS : 5..0
}
SAIL
template="$here/getter.c.in"
sed -e 's/@0@/EDSCR/g' -e 's/@1@/STATUS/g' -e 's/@2@/0/g' -e 's/@3@/6/g' \
    -e 's/zgaz31/zgaz333/g' "$template" > getter
jq -Rn '[["HaveEL"],[["EDSCR","STATUS",0,6,([inputs]|join("\n"))]]]' < getter > fields
"$checker" project fields sail "$template" > actual
jq -e '.==[{"HaveEL":"function HaveEL(el) = true"},{"z_get_EDSCR_Type_STATUS":[0,6]}]' actual >/dev/null
for edit in 's/5\.\.0/4..0/' 's/return(false)/return(true)/' 's/(el) = true/(el) = false/'; do
    sed "$edit" sail > bad
    reject project fields bad "$template"
done
sed 's/INT64_C(0)/INT64_C(1)/' fields > bad
reject project bad sail "$template"

# Two short, independently written C statement lists exercise the result
# of the EDSCR patch and the destination of the PC selection.
jq -cn '
def lit($v): ["lit",($v|tostring)];
def arg($v): ["var",$v];
def bits($v;$n): ["call","CONVERT_OF:lbits:fbits",[arg($v),lit($n),arg("true")]];
[
 "function EDSCR_read () = { r : EDSCR_Type = _EDSCR; r.bits[30 .. 29] = Slice(MDCCSR_EL0.bits, 29, 2); return(r) }",
 "function ThisInstrAddr N = { assert(N == 64 | N == 32 & UsingAArch32()); return(_PC[N - 1 .. 0]) }",
 "function ExceptionSyndrome exceptype = { r : ExceptionRecord = undefined; r.exceptype = exceptype; r.syndrome = Zeros(25); r.syndrome2 = Zeros(24); r.vaddress = Zeros(64); r.ipavalid = false; r.NS = 0b0; r.ipaddress = Zeros(56); r.paddress.paspace = __UNKNOWN_PASpace(); r.paddress.address = __UNKNOWN_bits(56); r.trappedsyscallinst = false; return(r) }",
 "zghz31121 = z_EDSCR; return zghz31121;",
 "zghz33691.zexceptype = zexceptype; zghz33691.zsyndrome = UINT64_C(0b0000000000000000000000000); return zghz33691;",
 ["EDSCR",[["unit","arg"]],[
    ["assign","zghz31121",arg("z_EDSCR"),false],
    ["assign","zghz31121.zbits",["call","vector_update_subrange_lbits",
       [bits("zghz31121.zbits";32),lit(30),lit(29),lit(0)]],false],
    ["return",arg("zghz31121")]
 ]],
 ["void",[["lbits*","output"],["sail_int","zN"]],[
    ["test",["call","eq_int",[arg("zN"),lit(64)]],2],
    ["eval",["call","vector_subrange_lbits",[["ref","output"],bits("z_PC";64),
       ["call","sub_int",[arg("zN"),lit(1)]],lit(0)]]]
 ]]
]' > reads
"$checker" boundary reads > actual
test "$(cat actual)" = ok
for edit in 's/30 \.\. 29/31 .. 29/' 's/Zeros(25)/Zeros(24)/' 's/00000);/00001);/' \
            's/"lit","30"/"lit","29"/' 's/"lit","1"/"lit","2"/' 's/"lit","64"/"lit","63"/' \
            's/"ref","output"/"ref","zghz31999"/'; do
    sed "$edit" reads > bad
    reject boundary bad
done

jq -cn '
def stop: ["assign","x",["call","zEndOfInstruction",[]],false];
def ret: ["return",["var","UNIT"]];
def pending: ["test",["var","have_exception"],3];
[
 ["function EndOfInstruction () = { throw(Error_ExceptionTaken()) }",[
    [],[],[],
    ["eval",["call","zError_ExceptionTaken",[["ref","zgaz3123"],["var","UNIT"]]]],
    ["eval",["call","COPY:zexception",[["var","current_exception"],["var","zgaz3123"]]]],
    ["assign","have_exception",["var","true"],false],
    [],[],["jump",11],[],[],ret]],
 ["debug\n    EndOfInstruction()\n}",[stop,pending,ret,ret]],
 ["AArch64_TakeExceptionInDebugState(target_el, exception_in);\n        return()\n    EndOfInstruction()\n}",
  [["test",["var","choice"],3],
   ["assign","x",["call","zAArch64_TakeExceptionInDebugState",[]],false],
   ["jump",4],stop,ret]]
]' > exits
"$checker" exits exits > actual
jq -e '.AArch64_TakeException == [5,5,[4],["AArch64_TakeExceptionInDebugState","EndOfInstruction"]] and
       .AArch64_TakeExceptionInDebugState == [4,3,[2],["EndOfInstruction"]]' actual >/dev/null
for edit in '.[0][1][5][2][1]="false"' '.[1][0]="return()"' '.[1][1][0][1]="have_exception"' \
            '.[1][1][0][2][1]="zAArch64_TakeExceptionInDebugState"' '.[1][1][1][1][1]="other"' \
            '.[2][1][0][2]=4' '.[2][1][2][1]=1' '.[2][1][3][2][1]="other"'; do
    jq -c "$edit" exits > bad
    reject exits bad
done
echo "Checked SVE fields, two symbolic reads, exception transfers and 19 rejections."
