#!/bin/sh
# Original reader output on synthetic register maps and procedures.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    bin=$tmp/target/debug/register_programs
else
    bin=$1
fi
cd "$tmp"
reject() {
    if "$bin" "$@" > out 2> err || [ -s out ]; then
        echo "unexpected acceptance of $*" >&2
        exit 1
    fi
    grep -q 'invalid register' err
}
matches() {
    test "$(shasum -a 256 "$1" | cut -d' ' -f1)" = "$2"
}
wrappers=$here/wrappers.json
specs=$here/procedures.json
# The synthetic C maps dispatch in reverse order. Every guard and
# destination differs from its counterpart in the pinned register model.
jq -ncs --slurpfile wrappers "$wrappers" --slurpfile specs "$specs" --slurpfile bodies "$here/bodies.json" '
def arm($i; $write):
    (if $write then 960 else 890 end) as $first |
    (if $write then 3838 else 3774 end) as $flag |
    (if $write then 57 else -1 end) as $tmp |
    (if $i == 0 then "zp0z3" else "zuz3\($tmp+$i)" end) as $arg |
    "zgsz\($flag+$i)" as $cond |
    "case_\($first+$i)" as $label |
    "{ " + (if $i == 30 then "" else
        "int64_t \($arg); \($arg) = zn; bool \($cond); " +
        "\($cond) = (\($arg) == INT64_C(\(30-$i))); if (!(\($cond))) { goto \($label); } "
    end) + (if $write then "zR\(30-$i) = zv; zcbz3188 = UNIT;" else "zcbz3186 = zR\(30-$i);" end) +
    " goto finish_match_\($first-1); } \($label): ; ";
def table($write):
    (if $write then 960 else 890 end) as $first |
    (if $write then "unit zwrite_gpr(int64_t, uint64_t); unit zwrite_gpr(int64_t zn, uint64_t zv)"
               else "uint64_t zread_gpr(int64_t); uint64_t zread_gpr(int64_t zn)" end) +
    " { __label__ " + ([range(31) | "case_\($first+.)"] | join(", ")) +
    (if $write then ", finish_match_959, end_function_991, end_block_exception_992; unit zcbz3188;"
               else ", finish_match_889, end_function_921, end_block_exception_922; uint64_t zcbz3186;" end) +
    " /* Case with num_cases: 31 */ " + ([range(31) | arm(.;$write)] | join("")) +
    (if $write then "sail_match_failure(\"write_gpr\"); finish_match_959: ; end_function_991: ; return zcbz3188; end_block_exception_992: ; return UNIT; }"
               else "sail_match_failure(\"read_gpr\"); finish_match_889: ; end_function_921: ; return zcbz3186; end_block_exception_922: ; return UINT64_C(0xdeadc0de); }" end);
reduce $wrappers[0][] as $row ($bodies[0]; .[$row[0]]=$row[1]) |
reduce $specs[0][] as $spec (.; .[$spec[0]] = $spec[1] + .[$spec[0]]) |
.registers = ([range(31) | "register R\(.) : bits(64)"] | join(" ")) |
.cRegisters = ([range(31) | "// register R\(.)\nuint64_t zR\(.);"] | join("\n\n")) |
.zread_gpr = table(false) | .zwrite_gpr = table(true)
' > sample
project() {
    "$bin" project "$1" "$wrappers" "$specs"
}
project sample > observed
matches observed 47e0cade14193e5fd6d22b6ba3584976f6ea4ece431263344be01a615b2e7a1d
jq -c '.zX_read |= gsub("zgaz1"; "zgaz101")' sample > renamed
project renamed > other
cmp observed other
jq -c '.V_set |= sub("then VL else 128";"then VL else 256")' sample > altered
project altered > changed
jq -e '.[] | select(.sail) | .sail.vSet | contains("(.lit 256)")' changed >/dev/null

# Structural edits must be refused, even if later branches are unchanged.
for edit in \
    '.unknown += " extra"' \
    '.registers |= sub("R0";"R100")' \
    '.zread_gpr += " other"' \
    '.zwrite_gpr |= sub("goto case_960";"goto case_961")' \
    '.read_gpr |= sub("4 =>";"04 =>")' \
    '.V_set |= sub("CurrentVL_read";"Unknown")' \
    '.X_read |= sub("n >= 0";"width > 0")' \
    '.Vpart_read |= sub("width < 128";"width < 0128")' \
    '.zX_read |= sub("sbits zcbz1";"unit zcbz1")' \
    '.zX_read |= sub("KILL\\(lbits\\)\\(&zghz2\\);";"KILL(lbits)(&zghz1);")' \
    '.zX_read |= sub("CREATE\\(lbits\\)\\(&zghz1\\);";"")' \
    '.zX_read |= sub("goto cleanup_1";"goto cleanup_2")' \
    '.zX_read |= sub("cleanup_1: ;";"cleanup_2: ;")' \
    '.zX_set |= sub("zvalue_name, true";"zvalue_name, false")' \
    '.zX_set |= sub("zgaz3 = CONVERT";"zgaz3 = zgaz3; zgaz3 = CONVERT")' \
    '.zX_set |= sub("end_cleanup_3: ;";"end_cleanup_3: ; zcbz2 = UNIT;")' \
    '.zV_read |= sub("RECREATE\\(lbits\\)\\(&zghz4\\);";"")' \
    '.zV_read |= sub("RECREATE\\(lbits\\)\\(&zghz4\\);";"RECREATE(lbits)(&zghz4); RECREATE(lbits)(&zghz4);")' \
    '.zV_read |= gsub("zghz4";"zghz3")' \
    '.zVpart_read |= sub("eq_int\\(zn, zpart\\)";"eq_int(zn, zgaz8)")' \
    '.zV_set |= sub("zPSTATE.zEL";"zPSTATE.zSM")' \
    '.zV_set |= sub("zvalue_name";"other")' \
    '.zV_set |= sub("zcbz5 = UNIT;";"zcbz5 = UNIT; zcbz5 = UNIT;")' \
    '.zV_set |= sub("zIsSVEEnabled";"zIsOriginalSVEEnabled")'
do
    jq -c "$edit" sample > bad
    reject project bad "$wrappers" "$specs"
done
jq -cs '[range(11) as $i | .[]]' bad renamed altered > cases
"$bin" controls cases "$wrappers" "$specs" > results
jq -cs '[range(11) as $i | null,.[0][0],.[1][0]]' observed changed > expected
cmp expected results
jq -c '.[1:]' cases > short
reject controls short "$wrappers" "$specs"

# The optional independent C oracle must report every observation.
echo '{"max_vl":2048,"current_vl":128,"enabled":0,"sve":1,"sme":1,"X_read":128,"X_set":64,"V_read":160,"Vpart_read":192,"V_set":160,"synthetic_bit128":1}' > probe
"$bin" probe probe > report
cmp report probe
for edit in '.current_vl=256' '.Vpart_read=191' '.extra=1' '.synthetic_bit128=0' 'del(.sve)'
do
    jq -c "$edit" probe > bad
    reject probe bad
done
echo "register_programs matched both models, seven scratch cells and 33 controls. Rejected 30 changes."
