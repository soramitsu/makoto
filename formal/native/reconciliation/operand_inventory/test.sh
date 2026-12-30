#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    checker=$dir/target/debug/operand_inventory
else
    checker=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$dir"
jq -cnf "$here/corpus.jq" > corpus
for name in reports sites shapes named anonymous dimensions; do
    jq -c ".$name" corpus > "$name"
done
run() {
    "$checker" reports sites shapes named anonymous dimensions
}
run > actual
# Digest of every ordered row and family from the independent reader.
test "$(shasum -a 256 actual | cut -d' ' -f1)" = da6b46c2891c88ed7f18a217d430eb25d578c133f0a95fe0dae4007f44c45b88
while read -r name edit; do
    mv "$name" original
    jq -c "$edit" original > "$name"
    if run > refused 2> reason || [ -s refused ]; then
        echo "accepted $name $edit" >&2
        exit 1
    fi
    grep -qx 'invalid operand inventory' reason
    mv original "$name"
done < "$here/edits.txt"

# Reordering either lookup table leaves the caller order untouched.
jq -c 'to_entries|reverse|from_entries' sites > changed
mv changed sites
jq -c '.d0000 |= reverse' anonymous > changed
mv changed anonymous
run > reordered
cmp actual reordered
echo 'Matched 5,848 open positions in 2,901 calls, subtracted 195 dimensions and checked 29 refusals.'

jq -cnf "$here/dimensions.jq" > fixture
for mode in computed folded; do
    jq -c ".$mode" fixture > "$mode"
    "$checker" :dimension "$mode" > "$mode.row"
done
test "$(cat computed.row folded.row | shasum -a 256 | cut -d' ' -f1)" = 773d3ae71ddc9a18b83d0b0bf0a18b2b85faf8dca4b915a99e4072a71a310813

refuse() {
    if "$checker" "$@" > refused 2> reason || [ -s refused ] || [ ! -s reason ]; then
        echo "unexpected result for $*" >&2
        exit 1
    fi
}
while read -r mode edit; do
    jq -c "$edit" "$mode" > changed
    refuse :dimension changed
done <<'EDITS'
computed .[0]|=sub("not_bool";"other")
computed .[0]|=sub("128 =>";"256 =>")
computed .[0]|=sub("esize = 32";"esize = 64")
computed .[0]|=sub("DIV";"REM")
computed .[0]|=sub("_ =>";"64 =>")
computed .[9][2][0][1]="zB"
computed .[16][2][2][1]="zCurrentSVL_read"
computed .[16][7][2][1]="zHaveSME2"
computed .[16][15][2][1]="false"
computed .[16][16][1][2][1][1]="other"
computed .[16][25][2][2][0][1]="64"
computed .[16][28][1][2][2][2][0][1]="2"
computed .[16][37][2][0]="!="
computed .[12].x0="lbits"
computed .[16][49][1][1]="mult_int"
computed .[16][47][1][2][1]=["var","zVL"]
computed .[16][57][1][2][1][1]="x0"
computed .[16][64][1][1]="ediv_int"
computed .[16][69][1][2][1]=["var","product128"]
computed .[16][73][2][2][1][1]="product128"
computed .[16][74][1][1]="false"
computed .[16][77][1]=257
computed .[16][255][1]=257
computed .[16][257][1]=260
computed .[16][259][1][1]="out"
computed .[14][0][1]=["integer_literal",512]
folded .[11][0][2][1]="INT64_C(513)"
folded (.[6][0][1][1],.[11][0][2][1])="INT64_C(513)"
EDITS
# Exact token pairs are part of the report. Derive them from each edit.
jq -c '.[16][45][1][2][1][2][0][1]="777"' computed > changed
refuse :dimension changed
grep -Fxq "different tokens (b'128', b'777')" reason

# Exercise the projection separately, using the distribution of operation
# counts from the real 33 recomputed and six folded decoder bodies.
jq -cs '
  . as $m |
  ([range(4)|298] + [range(8)|312] + [range(4)|314] + [range(16)|316] +
   [256] + [range(6)|146]) as $sizes |
  [range(39) as $i |
   {key:"decode\($i)",value:($m[if $i < 33 then 0 else 1 end] +
     {instructions:$sizes[$i],target:"execute\($i)"})}] | from_entries' computed.row folded.row > rows
cat > prelude <<'END'
type is_VL('vl : Int) -> Bool = ('vl in {128, 256, 512, 1024, 2048})
c: "ediv_int",
  coq: "ZEuclid.div",
  lean: "Int.ediv"
overload DIV = {ediv_nat, fdiv_int}
END
cat > runtime <<'END'
if (mpz_sgn(op2) >= 0) {
    mpz_fdiv_q(*rop, op1, op2);
}
void mult_int(sail_int *rop, const sail_int op1, const sail_int op2)
{
  mpz_mul(*rop, op1, op2);
}
END
"$checker" :dimension-rows rows "$here/DimensionRows.lean.in" prelude runtime > table
test "$(shasum -a 256 table | cut -d' ' -f1)" = c19ccded406ff7bdc83a9aa692ea0e4ff65e8f1f60afb9c3c5d451b3efe01efd
jq -c '.decode1.target = .decode2.target' rows > changed
refuse :dimension-rows changed "$here/DimensionRows.lean.in" prelude runtime
sed 's/Int.ediv/Int.div/' prelude > changed
refuse :dimension-rows rows "$here/DimensionRows.lean.in" changed runtime
sed 's/mpz_mul/mpz_add/' runtime > changed
refuse :dimension-rows rows "$here/DimensionRows.lean.in" prelude changed
jq -c 'group_by(.[1]) | map({key:.[0][1],value:map(.[2])|join("\n")}) | from_entries' \
    "$here/dimension-edits.json" > examples
"$checker" :dimension-edits examples "$here/dimension-edits.json" > mutations
jq -e 'length == 20 and ([.[][0]] | unique | length == 20)' mutations > /dev/null
jq -c '.Sail = ""' examples > changed
refuse :dimension-edits changed "$here/dimension-edits.json"
echo 'Matched recomputed and folded SME calls, 39 Lean rows and 20 active edits. Rejected 33 changes.'
