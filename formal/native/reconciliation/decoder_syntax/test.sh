#!/bin/sh
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    checker=$tmp/target/debug/decoder_syntax
else
    checker=$(CDPATH='' cd "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$tmp"

reject() {
    if "$checker" "$@" > out 2> err || [ -s out ]; then
        echo "accepted $*" >&2
        exit 1
    fi
    grep -qx "invalid decoder syntax" err
}

# Both forms of case tests, nested else, and a final unguarded case.
cat > switch <<'C'
__label__ case_7, case_8, case_9, finish_match_4;
{
  if (!(zok)) {  goto case_7;  }
  zx = 1; goto finish_match_4;
}
case_7: ;
{
  if ((zf != zt)) goto case_8;
  if (zp) { zx = 2; } else { zx = 3; }
  goto finish_match_4;
}
case_8: ;
{
  zx = 4; goto finish_match_4;
}
case_9: ;
finish_match_4: ;
execute(zx);
C
jq -Rsc . switch > generated
"$checker" prepare generated > prepared
"$checker" c generated > result
jq -c '.[0]' result | cmp - prepared
jq -e '
  .[0] | split("\n") | .[2]=="@unless zok case_7" and .[8]=="@unless zt=zf case_8"
' result >/dev/null
jq -e '
  .[1] as $rows |
  [["zok",2,true]] as $first |
  [["zok",2,false]] as $skip |
  ($skip+[["zt=zf",8,true]]) as $second |
  ($second+[["zp",9,true]]) as $yes |
  ($second+[["zp",9,false]]) as $no |
  ($skip+[["zt=zf",8,false]]) as $last |
  $rows==[[],[],$first,$first,$first,[],[],
          $skip,$second,$yes,$yes,$second,$no,$no,$second,$second,[],[],
          $last,$last,$last,[],[],[],[]]
' result >/dev/null
cat > raw <<'JSON'
" /* a\n b */u;{v();}/**/\r\n /* a*b */w;"
"if (have_exception) { goto end_block_exception_12; }"
JSON
cat > expected <<'JSON'
"u;\n{\nv();\n}\n/* a*b */w;"
"if (have_exception) {\ngoto end_block_exception_12;\n}"
JSON
"$checker" expand raw | cmp - expected
tail -1 raw > last
test "$("$checker" c last | jq -c '.[1]')" = '[[["have_exception",0,true]],[["have_exception",0,true]],[]]'

# Retain blank lines and the sites of earlier failed match arms. Tuple
# assignments create a write for each component. A let-copy is ignored.
cat > source <<'SAIL'
match x {
  0b00 => ()
  [bitone, _] => {
    if pass then {
      let v = if p then 1 else 2;
    } else if q then {
      (v, w) = pair;
    } else {
      let v = v;
      execute_a(v);
    };
  },
  _ => {
    execute_b(0)
  },
}
SAIL
jq -Rsc . source > input
"$checker" sail input > result
jq -e '
  [[["x","0b00"],0,false]] as $skip |
  ($skip+[[["x","[bitone, _]"],0,true]]) as $arm |
  ($skip+[[["x","[bitone, _]"],0,false]]) as $last |
  [$arm+[["pass",3,false],["q",5,true]],6,"pair"] as $write |
  .[1]=={
    "#calls":[[$arm+[["pass",3,false],["q",5,false]],9,"execute_a(v)"],[$last,13,"execute_b(0)"]],
    "v":[[$arm+[["pass",3,true],["p",4,true]],4,"1"],
         [$arm+[["pass",3,true],["p",4,false]],4,"2"],$write],
    "w":[$write]
  }
' result >/dev/null
printf '%s\n' '"\r\nlet y = if a then 1 else if b then 2 else 3;"' > nested
test "$("$checker" sail nested | jq -c '.[1].y[2]')" = '[[["a",1,false],["b",1,false]],1,"3"]'
cat > folded <<'SAIL'
regs : {'regs, 'regs == 1. int('regs)} = 1;
if (match L @ imm6 {
 [bitzero, _] => true,
 _ => false
}) : bool then
   1 else
   3;
let (__tup_0 : bits('esize), _) =
   DecodeBitMasks(a, b)
 in
let x = if p then {
 assert(constraint('esize in {16, 32, 64}));
 FPPointFive(0b0, esize)
} else {
 assert(constraint('esize in {16, 32, 64}));
 FPOne(0b0, esize)
};
let y = if p then a
    else
       b;
let z = if p then 2 else 5;
SAIL
cat > expected <<'SAIL'
regs : int = 1;
if pattern(L @ imm6, [bitzero, _]) then 1 else 3;
let (__tup_0 : bits('esize), _) = DecodeBitMasks(a, b) in
let x = if p then FPPointFive(0b0, esize) else FPOne(0b0, esize);
let y = if p then a else b;
let z = if p then 2 else 5;
SAIL
jq -Rsc . folded > raw
"$checker" normal raw | jq -jr . | cmp - expected
printf '%s\n' '"let x = if p then { assert(constraint(\u0027esize in {16, 32, 64})); FPOther(0b0, esize) };"' > other
"$checker" normal other > unchanged
jq -c . other | cmp - unchanged

for edit in '1s/case_8/case_7/' 's/goto case_7/goto case_8/' \
            's/case_7: ;/case_8: ;/' 's/goto finish_match_4;/goto finish_match_5;/' \
            's/goto finish_match_4;/goto finish_match_4; x();/' 's/goto finish_match_4;//' \
            's/finish_match_4: ;//' 's/if (zp)/if (x)/' 's/execute(zx);/goto other;/' \
            's/^case_9: ;/}/' 's/execute(zx);/{/'; do
    sed "$edit" switch | jq -Rsc . > changed
    reject c changed
done
for invalid in 'else {}' '}' 'goto finish_match_0;' 'finish_match_0: ;' \
               '__label__ case_1, finish_match_0; finish_match_0: ;' \
               '__label__ case_1, finish_match_0; __label__ case_2, finish_match_0;'; do
    jq -cn --arg s "$invalid" '$s' > changed
    reject c changed
done
for invalid in '} else {' '0b11 => {' 'a => ()' 'if p then x' 'if p then {' \
               'unrecognized {' 'unrecognized => 3' '}' '} else if p then {'; do
    jq -cn --arg s "$invalid" '$s' > changed
    reject sail changed
done
cat input changed > mixed
reject sail mixed
echo '["not a text"]' > changed
reject sail changed
reject unknown input
echo 'decoder syntax, both lexical projections and 29 rejected changes'
