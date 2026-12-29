#!/bin/sh
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    checker=$tmp/target/debug/observations
else
    checker=$(CDPATH='' cd "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$tmp"

reject() {
    if "$checker" "$@" > out 2> err || [ -s out ]; then
        echo "accepted $*" >&2
        exit 1
    fi
    grep -qx "invalid decoder observations" err
}

# Six one-bit fields. Require the temporary, result and exit labels to
# agree throughout each emitted getter.
cat > base <<'SAIL'
bitfield HCR_EL2_Type : bits(64) = { TGE : 27..27, E2H : 34..34 }
bitfield HCRX_EL2_Type : bits(64) = { MSCEn : 11..11 }
bitfield SCTLR_EL2_Type : bits(64) = { MSCEn : 33..33 }
bitfield SCTLR_EL1_Type : bits(64) = { MSCEn : 33..33, UMA : 9..9 }
SAIL
jq -c '[., [range(6) as $i | .[$i] as [$r,$f] | [27,34,11,33,33,9][$i] as $n |
 "uint64_t z_get_\($r)_Type_\($f)(struct z\($r)_Type zv) { __label__ end_function_2, end_block_exception_3; uint64_t zret; uint64_t ztmp; ztmp = zv.zbits; zret = (safe_rshift(UINT64_MAX, 64 - 1) & (ztmp >> INT64_C(\($n)))); end_function_2: ; return zret; end_block_exception_3: ; return UINT64_C(0xdeadc0de); }"]]' "$here/fields.json" > raw
"$checker" getters raw base > fields
jq -e 'length==6 and .[1]==["state.HCR_EL2[E2H]","HCR_EL2",34]' fields > /dev/null
sed 's/34\.\.34/34..35/' base > moved
reject getters raw moved
sed 's/return zret/return ztmp/' raw > changed
reject getters changed base

# The constrained source choice and the concrete fallback.
cat > sail <<'SAIL'
function ConstrainUnpredictable which = {
    return(__UNKNOWN_Constraint())
}
function __UNKNOWN_Constraint () = undefined
let EL0 : bits(2) = 0b00
let EL1 : bits(2) = 0b01
let EL2 : bits(2) = 0b10
let EL3 : bits(2) = 0b11
SAIL
cat > c <<'MODEL'
zgsz30 = UINT64_C(0b00);
  zEL0 = zgsz30;
zgsz31 = UINT64_C(0b01);
  zEL1 = zgsz31;
zgsz32 = UINT64_C(0b10);
  zEL2 = zgsz32;
zgsz33 = UINT64_C(0b11);
  zEL3 = zgsz33;
MODEL
jq -nc 'def reply($fn;$rhs): "enum zConstraint \($fn)(unit zarg) { __label__ end_function_1, end_block_exception_2; enum zConstraint zret; zret = \($rhs); end_function_1: ; return zret; end_block_exception_2: ; return zConstraint_ADDITIONAL_DECODE; }";
 [[range(7) | "zUnpredictable_\(.)"],
 [reply("zundefined_Constraint";"zConstraint_NONE"),
  reply("z__UNKNOWN_Constraint";"zundefined_Constraint(UNIT)"),
  "enum zConstraint zConstrainUnpredictable(enum zUnpredictable zwhich) { __label__ cleanup_1, end_cleanup_2, end_function_3, end_block_exception_4; enum zConstraint zret; zret = z__UNKNOWN_Constraint(UNIT); goto cleanup_1; /* exit */ goto end_cleanup_2; cleanup_1: ; goto end_function_3; end_cleanup_2: ; end_function_3: ; return zret; end_block_exception_4: ; return zConstraint_ADDITIONAL_DECODE; }"],
 "Constraint_NONE"]' > choices
"$checker" choices choices sail c > constants
jq -e 'length==11 and .zEL2==2 and .zUnpredictable_1==0' constants > /dev/null
sed 's/zConstraint_NONE/zConstraint_UNKNOWN/g' choices > changed
reject choices changed sail c
sed 's/goto cleanup_1/goto cleanup_2/g' choices > changed
reject choices changed sail c
sed 's/zEL2 = zgsz32/zEL2 = zgsz31/' c > changed
reject choices choices sail changed

# Source conditions and resolved C paths are separate inputs.
cat > source <<'SAIL'
function CheckMOPSEnabled () = {
    if not_bool(IsHCRXEL2Enabled()) | HCR_EL2[E2H] == 0b0 then {
        throw(Error_Undefined())
    };
    if (PSTATE.EL == EL0 & EL2Enabled()) & SCTLR_EL1[MSCEn] == 0b0 then {
        throw(Error_Undefined())
    };
    if IsInHost() then {
        throw(Error_Undefined())
    };
    ()
}
SAIL
printf '  zret = UNIT;\nend_function_1: ;\n' > unit
jq -nc 'def state($k):["state",$k];
 def guard($t):["Undefined","",true,$t];
 def zero($k):["eq",state($k),["lit","0b0"]];
 [[[3,6,9] | map(["Undefined","","src/v8_base.sail:\(.).8-\(.).32",0]),[]],
  [guard(["or",["not",state("zIsHCRXEL2Enabled")],zero("HCR_EL2[E2H]")]),
   guard(["and",["and",["eq",state("EL"),["id","zEL0"]],state("zEL2Enabled")],zero("SCTLR_EL1[MSCEn]")]),
   guard(state("zIsInHost"))]]' > flow
"$checker" gate flow source unit > events
jq -e 'length==3 and .[2][0]==["reply","state.zIsInHost"]' events > /dev/null
sed 's/E2H/TGE/' source > changed
reject gate flow changed unit
sed 's/6\.8-6/3.8-3/' flow > changed
reject gate changed source unit
jq '.[1][0][2]=false' flow > changed
reject gate changed source unit
printf '"PSTATE.EL == EL0"\n' > value
"$checker" predicate value > tree
jq -e '.==["eq",["state","EL"],["id","zEL0"]]' tree >/dev/null

jq -nc --slurpfile g fields --slurpfile c constants '
  [range(70)|"Have\(.)"] + ["HaveSVE"] | . as $names |
  [($names | map("state.z"+.)) + ["feature","condition","state.zLeft","zEL2"],
   (($names|to_entries|map({key:.value,value:.key})|from_entries)+{HaveSME:233,HaveSVE:81}),
   {decoder:[false,1,([range(40)|[.,.,"e0",["helper","CheckMOPSEnabled",.]]] +
                     [[41,41,"e0",["helper","CheckSPAlignment",41]]]),[],[]]},
   $g[0],($c[0]|to_entries|map([.key,.value])),["state.EL","zEL0"]]' > inputs
"$checker" summary inputs > summary
jq -e '(.[0]|length)==71 and .[1]==["state.EL","state.zLeft"] and .[2]==["CheckSPAlignment"]' summary > /dev/null
for edit in 'del(.[0][0])' '.[1].HaveSME=234' 'del(.[2].decoder[2][0])'; do
    jq "$edit" inputs > changed
    reject summary changed
done

# The original expression generator supplies these exact declarations.
cat > terms <<'LEAN'
def e0 : Expr := .num (0)
def e1 : Expr := .oracle "state.zIsHCRXEL2Enabled" 0 e0 e0 e0 e0 e0
def e2 : Expr := .bin .eq e1 e0
def e3 : Expr := .oracle "state.HCR_EL2[E2H]" 0 e0 e0 e0 e0 e0
def e4 : Expr := .num (0)
def e5 : Expr := .bin .eq e3 e4
def e6 : Expr := .bin .disj e2 e5
def e7 : Expr := .oracle "state.EL" 0 e0 e0 e0 e0 e0
def e8 : Expr := .oracle "zEL0" 0 e0 e0 e0 e0 e0
def e9 : Expr := .bin .eq e7 e8
def e10 : Expr := .oracle "state.zEL2Enabled" 0 e0 e0 e0 e0 e0
def e11 : Expr := .bin .conj e9 e10
def e12 : Expr := .oracle "state.SCTLR_EL1[MSCEn]" 0 e0 e0 e0 e0 e0
def e13 : Expr := .bin .eq e12 e4
def e14 : Expr := .bin .conj e11 e13
def e15 : Expr := .oracle "state.zIsInHost" 0 e0 e0 e0 e0 e0
LEAN
jq -nc --slurpfile s summary --slurpfile t inputs --slurpfile e events '
  [($s[0][0]|to_entries|map([.key,.value])),$t[0][4],$t[0][3],
   [range(3) as $i|[["e6","e14","e15"][$i],$e[0][$i][1]]]]' > render
template="$here/ObservationRows.lean.in"
"$checker" render render terms "$template" > module
test "$(shasum -a 256 module|cut -d' ' -f1)" = cf2ca21a6824af02897777980ee1b30464f2a30e0764f311447202c4df4437f1
sed 's/@ALIASES@/missing/' "$template" > bad
reject render render terms bad
echo 'Checked six register getters, eleven constants, three guards, 71 feature aliases and twelve rejections.'
