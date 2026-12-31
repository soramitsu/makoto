#!/bin/sh
# Validate both report formats, including full-width results and refusal paths.
# report-check.sh [DIRECTORY_WITH_THE_SELF_HOSTED_TOOLS]
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
tools=${1:-$here/../../../target/toolchain}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/report-check.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
export LC_ALL=C

id=$(printf '%064x' 1)
saved=$(printf '%064x' 255)
printf '%s\n' '1 0' '2 1' > "$tmp/x"
printf '%s\n' '-128 1 3 -3 10' '0 1 -128 1 0' > "$tmp/y"
printf '%s\n' '127 0 3 -3 -10000' '0 1 -128 1 0' > "$tmp/z"
outputs='i8 bool i8 i8 i128'
cat > "$tmp/plain" <<'TEXT'
m::f(1, false) = [-128, true, 3, -3, 10]
m::f(2, true) = [0, true, -128, 1, 0]
TEXT
cat > "$tmp/compare" <<'TEXT'
input [1, false]
  original [-128, true, 3, -3, 10]
  learned  [127, false, 3, -3, -10000]
  error    [255, -1, 0, 0, -10010]
input [2, true]
  original [0, true, -128, 1, 0]
  learned  [0, true, -128, 1, 0]
  error    [0, 0, 0, 0, 0]
1 of 2 inputs exact, maximum error 10010, total error 10266.
TEXT

# Every pair of signed bytes. The row number covers the full u16 domain.
(
    cd "$tmp"
    awk 'BEGIN {
        for (i=-128; i<=127; i++) for (j=-128; j<=127; j++) print n++, i, j
    }' > pairs
    cut -d ' ' -f1 pairs > index
    cut -d ' ' -f2 pairs > first
    cut -d ' ' -f3 pairs > second
    awk '{
        printf "input %d\n  original %d\n  learned  %d\n  error    %d\n", $1, $2, $3, $3-$2
        if ($2 == $3) exact++
        total += ($2 < $3 ? $3-$2 : $2-$3)
    } END {
        printf "%d of %d inputs exact, maximum error 255, total error %d.\n", exact, NR, total
    }' pairs > expected
)
printf '1\n' > "$tmp/one"
printf '0\n' > "$tmp/zero"
printf '%s\n' '-170141183460469231731687303715884105728 0' > "$tmp/lo"
printf '%s\n' '170141183460469231731687303715884105727 340282366920938463463374607431768211455' > "$tmp/hi"

# The signed error crosses 65,536 digits and multiple read buffers.
huge=$(awk 'BEGIN {for (i=0;i<65536;i++) printf "9"}')
printf '%s\n' "$huge" > "$tmp/huge"
printf '%s\n' -1 > "$tmp/minus"
awk 'BEGIN {printf "1"; for (i=0;i<65536;i++) printf "0"; print ""}' > "$tmp/power"
wide=$(awk 'BEGIN { for (i=1;i<=256;i++) printf "%su8", (i==1 ? "" : " ") }')
awk 'BEGIN { for (i=0;i<256;i++) printf "%s%d", (i ? " " : ""), i; print "" }' > "$tmp/full"

run() {
    want=$1
    shift
    status=0
    "$tool" "$@" > "$tmp/out" 2> "$tmp/err" || status=$?
    if [ "$status" -ne "$want" ]; then
        cat "$tmp/err" >&2
        echo "expected status $want but got $status from report $1 $2" >&2
        exit 1
    fi
    case "$want" in
        0) [ ! -s "$tmp/err" ] ;;
        1) grep -Fq 'exceeds --max-error' "$tmp/err" ;;
        2) grep -Fq 'invalid evaluation' "$tmp/err" ;;
    esac
}
single() {
    run "$1" json m::f - - u8 "$2" "$tmp/one" "$3" - "$id" -
}
for compiler in seed checked; do
    tool="$tmp/report-$compiler"
    sh "$here/report-build.sh" "$tools/makoto-$compiler" "$tool"
    run 0 human m::f - - 'u8 bool' "$outputs" "$tmp/x" "$tmp/y" - "$id" -
    cmp "$tmp/plain" "$tmp/out"
    run 0 human m::f m::g 10010 'u8 bool' "$outputs" "$tmp/x" "$tmp/y" "$tmp/z" "$id" "$saved"
    cmp "$tmp/compare" "$tmp/out"
    run 1 human m::f m::g 10009 'u8 bool' "$outputs" "$tmp/x" "$tmp/y" "$tmp/z" "$id" "$saved"
    cmp "$tmp/compare" "$tmp/out"
    run 0 human m::f m::g 255 u16 i8 "$tmp/index" "$tmp/first" "$tmp/second" "$id" "$saved"
    cmp "$tmp/expected" "$tmp/out"
    run 0 json m::f m::g - 'u8 bool' "$outputs" "$tmp/x" "$tmp/y" "$tmp/z" "$id" "$saved"
    jq -e --arg id "$id" --arg saved "$saved" '. == {
      schema:"makoto-evaluate/1", original:{item:"m::f",source_lock_digest:("sha256:"+$id)},
      learned:{item:"m::g",source_lock_digest:("sha256:"+$saved)},
      input_types:["u8","bool"], output_types:["i8","bool","i8","i8","i128"],
      rows:[
        {input:["1",false],original:["-128",true,"3","-3","10"],learned:["127",false,"3","-3","-10000"],
         signed_error:["255","-1","0","0","-10010"],absolute_error:["255","1","0","0","10010"],exact:false},
        {input:["2",true],original:["0",true,"-128","1","0"],learned:["0",true,"-128","1","0"],
         signed_error:["0","0","0","0","0"],absolute_error:["0","0","0","0","0"],exact:true}],
      comparison:{inputs:2,exact:1,max_error:"10010",total_error:"10266",limit:null,within_limit:null}
    }' "$tmp/out" >/dev/null
    run 0 json m::f m::g - u8 u8 "$tmp/one" "$tmp/one" "$tmp/zero" "$id:$saved:$id" "$saved:$id:-"
    jq -e --arg a "sha256:$id" --arg b "sha256:$saved" '
        .original == {item:"m::f",source_lock_digest:$a,sources:$b,review_digest:$a} and
        .learned == {item:"m::g",source_lock_digest:$b,sources:$a,review_digest:null}
    ' "$tmp/out" >/dev/null
    for bad in "$id:$saved" "$id:$saved:?" "$id:${saved%?}G:-" "$id:$saved:A${id#?}" "$id-$saved:$id"; do
        run 2 json m::f - - u8 u8 "$tmp/one" "$tmp/one" - "$bad" -
        test ! -s "$tmp/out"
    done
    run 2 json m::f m::g - u8 u8 "$tmp/one" "$tmp/one" "$tmp/zero" "$id:$saved:-" "$saved"
    run 2 human m::f - - u8 u8 "$tmp/one" "$tmp/one" - "$id:$saved:-" -
    run 0 json m::f m::g - u8 'i128 u128' "$tmp/one" "$tmp/hi" "$tmp/lo" "$id" "$saved"
    jq -e '.rows[0].signed_error == ["-340282366920938463463374607431768211455","-340282366920938463463374607431768211455"]
        and .comparison.total_error == "680564733841876926926749214863536422910"' "$tmp/out" >/dev/null
    run 1 json m::f m::g "$huge" u8 BigInt "$tmp/one" "$tmp/minus" "$tmp/huge" "$id" "$saved"
    jq -e --rawfile p "$tmp/power" --rawfile limit "$tmp/huge" '
        .comparison == {inputs:1,exact:0,max_error:$p[:-1],total_error:$p[:-1],limit:$limit[:-1],within_limit:false}
        and .rows[0].signed_error == [$p[:-1]]' "$tmp/out" >/dev/null
    run 0 json m::f m::g - u8 BigUint "$tmp/one" "$tmp/power" "$tmp/one" "$id" "$saved"
    jq -e --rawfile x "$tmp/huge" '.rows[0].signed_error == ["-"+$x[:-1]] and .comparison.total_error == $x[:-1]' "$tmp/out" >/dev/null
    run 0 json m::f - - "$wide" "$wide" "$tmp/full" "$tmp/full" - "$id" -
    jq -e '.rows == [{input:[range(256)|tostring],output:[range(256)|tostring]}]' "$tmp/out" >/dev/null
    run 2 json m::f - - "$wide u8" u8 "$tmp/full" "$tmp/one" - "$id" -
    run 2 json 'm::f"' - - u8 u8 "$tmp/one" "$tmp/one" - "$id" -
    run 2 json m::f - - u8 u8 "$tmp/one" "$tmp/one" - "A${id#?}" -
    run 2 json m::f - - u8 u8 "$tmp/one" "$tmp/one" - "$id" - extra
    run 2 json m::f - 0 u8 u8 "$tmp/one" "$tmp/one" - "$id" -
    run 2 json m::f m::g -1 u8 u8 "$tmp/one" "$tmp/one" "$tmp/one" "$id" "$saved"
    run 2 json m::f m::g - u8 u8 "$tmp/one" "$tmp/one" - "$id" "$saved"
    run 2 json m::f m::g - u8 u8 "$tmp/one" "$tmp/one" "$tmp/absent" "$id" "$saved"
    : > "$tmp/empty"
    run 2 json m::f - - u8 u8 "$tmp/empty" "$tmp/empty" - "$id" -
    run 2 json m::f m::g - u8 u8 "$tmp/one" "$tmp/one" "$tmp/empty" "$id" "$saved"
    run 2 json m::f m::g - u8 u8 "$tmp/one" "$tmp/one" "$tmp/index" "$id" "$saved"
    cat "$tmp/index" "$tmp/zero" > "$tmp/many"
    run 2 human m::f - - u16 u16 "$tmp/many" "$tmp/many" - "$id" -
    for data in '' '1' '\n' '-0\n' '01\n' '+1\n' '1.0\n' '1 2\n' '1 \n' '1\n2' '1\n2\n' '1\r\n' '1\t\n'; do
        printf '%b' "$data" > "$tmp/bad"
        single 2 BigInt "$tmp/bad"
    done
    single 2 BigUint "$tmp/minus"
    single 2 bool "$tmp/minus"
    single 2 u128 "$tmp/power"
    single 2 i128 "$tmp/power"
    single 2 i08 "$tmp/one"
    printf '2\n' > "$tmp/bad"
    single 2 bool "$tmp/bad"
    printf '128\n' > "$tmp/bad"
    single 2 i8 "$tmp/bad"
    printf '256\n' > "$tmp/bad"
    single 2 u8 "$tmp/bad"
    echo "$compiler matched both report formats, every signed byte pair, wide errors and malformed stream refusals"
done
