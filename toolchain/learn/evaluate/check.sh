#!/bin/sh
# Check the public command against fixed answers and independent package locks.
# check.sh [DIRECTORY_WITH_THE_SELF_HOSTED_TOOLS]
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../.." && pwd -P)
MAKOTO_TOOLS=${1:-$root/target/toolchain}
export MAKOTO_TOOLS
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-evaluate.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ -z "${EVALUATE_PARTS:-}" ]; then
    EVALUATE_PARTS=$tmp/parts
    sh "$here/build.sh" "$MAKOTO_TOOLS/makoto-seed" "$EVALUATE_PARTS"
fi
export EVALUATE_PARTS

basic=$here/cases/basic
wide=$here/cases/wide
sensor=$root/examples/learn-general
pin() {
    "$MAKOTO_TOOLS/makoto-package" lock "$1" > "$tmp/lock" || exit 1
    grep -Eq '^makoto-seed/1 sha256:[0-9a-f]{64}$' "$tmp/lock" || exit 1
    cut -d' ' -f2 "$tmp/lock"
}
basic_id=$(pin "$basic")
sensor_id=$(pin "$sensor")
[ "$basic_id" != "$sensor_id" ]

unexpected() {
    echo "unexpected result for $*" >&2
    cat "$tmp/err" "$tmp/out" >&2
    exit 1
}
run() {
    wanted=$1 status=0
    shift
    sh "$here/evaluate.sh" "$@" >"$tmp/out" 2>"$tmp/err" || status=$?
    [ "$status" -eq "$wanted" ] || unexpected "status $status, expected $wanted: $*"
    if [ "$wanted" -ne 0 ]; then
        [ -s "$tmp/err" ] || unexpected "missing diagnostic: $*"
    fi
}
refuse() {
    run "$@"
    [ ! -s "$tmp/out" ] || unexpected "partial output: $*"
}
reason() { grep -Fq -e "$1" "$tmp/err" || unexpected "missing diagnostic: $1"; }

# A scalar, an array result and a private function without a companion.
run 0 "$basic" --item sample::narrow --input 4294967295
printf '%s\n' 'sample::narrow(4294967295) = 1431655765' | diff -u - "$tmp/out"
run 0 "$basic" --item sample::parts --input '["173"]'
printf '%s\n' 'sample::parts(173) = [17, 3]' | diff -u - "$tmp/out"
run 0 "$basic" --item sample::private_copy --input 7
echo 'sample::private_copy(7) = 7' | diff -u - "$tmp/out"
run 0 "$basic" --item sample::extent --input '[1,2,3]'
echo 'sample::extent(1, 2, 3) = 3' | diff -u - "$tmp/out"
# The long branch is pure and its 65,537 iterations fit the per-call budget.
run 0 "$basic" --item sample::indirect --input 7
echo 'sample::indirect(7) = 3' | diff -u - "$tmp/out"
run 0 "$basic" --item sample::indirect --input 0
echo 'sample::indirect(0) = 0' | diff -u - "$tmp/out"
refuse 1 "$basic" --item sample::indirect --input 5
reason 'sample::indirect failed at input [5]: a runtime check does not hold'
run 0 "$basic" --item sample::offset --input 1 --message-format json
jq -e --arg id "$basic_id" '. == {
    schema:"makoto-evaluate/1", original:{item:"sample::offset",source_lock_digest:$id},
    input_types:["u8"], output_types:["i16"], rows:[{input:["1"],output:["-99"]}]
}' "$tmp/out" >/dev/null

# Exercise every input and output slot at the coordinate limit. Check both
# limits independently on programs the compiler can otherwise run.
packet=$(jq -cn '[range(256) | (. * 97) % 256]')
run 0 "$basic" --item sample::packed --input "$packet" --message-format json
jq -e --argjson packet "$packet" '
    ($packet | map(tostring)) as $digits |
    .rows == [{input:$digits,output:$digits}] and
    .input_types == [$packet[] | "u8"] and .output_types == .input_types
' "$tmp/out" >/dev/null
refuse 1 "$basic" --item sample::extra --input "$(jq -cn '[range(257) | 0]')"
refuse 1 "$basic" --item sample::bigger --input 0

# A nested record and a fixed array have the same scalar coordinates.
# The exact count uses rows. Maximum and total use individual components.
printf '%s\n' '[[2,5,true,-7],[9,3,true,7],[3,2,false,0],[49,5,1,0]]' > "$tmp/readings.json"
run 0 "$basic" --item sample::measure --as sample::estimate --inputs "$tmp/readings.json" \
    --max-error 7 --message-format json
jq -e --arg id "$basic_id" '. == {
    schema:"makoto-evaluate/1",
    original:{item:"sample::measure",source_lock_digest:$id},
    learned:{item:"sample::estimate",source_lock_digest:$id},
    input_types:["u8","u8","bool","i16"], output_types:["i32","bool"],
    rows:[
      {input:["2","5",true,"-7"],original:["-10",false],learned:["-3",true],
       signed_error:["7","1"],absolute_error:["7","1"],exact:false},
      {input:["9","3",true,"7"],original:["13",true],learned:["6",true],
       signed_error:["-7","0"],absolute_error:["7","0"],exact:false},
      {input:["3","2",false,"0"],original:["1",false],learned:["1",false],
       signed_error:["0","0"],absolute_error:["0","0"],exact:true},
      {input:["49","5",true,"0"],original:["44",true],learned:["44",true],
       signed_error:["0","0"],absolute_error:["0","0"],exact:true}],
    comparison:{inputs:4,exact:2,max_error:"7",total_error:"15",limit:"7",within_limit:true}
}' "$tmp/out" >/dev/null
run 1 "$basic" --item sample::measure --as sample::estimate --input '[9,3,true,7]' --max-error 6
diff -u - "$tmp/out" <<'TEXT'
input [9, 3, true, 7]
  original [13, true]
  learned  [6, true]
  error    [-7, 0]
0 of 1 inputs exact, maximum error 7, total error 7.
TEXT
reason 'maximum error 7 exceeds --max-error 6'

# Reproduce the sensor comparison from the walkthrough across two packages.
printf '%s\n' '[[0],[100],[255]]' > "$tmp/sensor.json"
compare_sensor() {
    run "$1" "$sensor" --item calibration::corrected --as sample::line --model "$basic" \
        --inputs "$tmp/sensor.json" --message-format json --max-error "$2"
    jq -e --arg a "$sensor_id" --arg b "$basic_id" --arg limit "$2" --argjson met "$3" '
        .original == {item:"calibration::corrected",source_lock_digest:$a} and
        .learned == {item:"sample::line",source_lock_digest:$b} and
        [.rows[].original] == [["10"],["209"],["520"]] and
        [.rows[].learned] == [["10"],["210"],["520"]] and
        [.rows[].signed_error] == [["0"],["1"],["0"]] and
        .comparison == {inputs:3,exact:2,max_error:"1",total_error:"1",limit:$limit,within_limit:$met}
    ' "$tmp/out" >/dev/null
}
compare_sensor 0 1 true
compare_sensor 1 0 false
reason 'maximum error 1 exceeds --max-error 0'

# The two builds may finish in either order. Neither failure can be
# hidden by a successful compiler exit on the other side.
cat > "$tmp/compile" <<'SH'
#!/bin/sh
for arg in "$@"; do
    case $arg in */"$REFUSE".c) exit 1 ;; esac
done
exec "$REAL_CC" "$@"
SH
chmod +x "$tmp/compile"
(
    REAL_CC=${CC:-cc}
    CC=$tmp/compile
    export CC REAL_CC REFUSE
    for REFUSE in a b; do
        refuse 1 "$sensor" --item calibration::corrected --as sample::line --model "$basic" --input 100
        reason 'cannot compile the checked call'
    done
)

# Exact decimal arithmetic well past 128 bits. At x=10^270, the difference
# between 2*x and x+1 has 270 nines. The other errors are -7 and zero.
zeros=$(printf '%0269d' 0)
power=1${zeros}0
nines=$(printf '%0270d' 0 | tr 0 9)
printf '[[5,7],["%s",1],[9,0]]\n' "$power" > "$tmp/huge.json"
run 0 "$wide" --item wide::cost --as wide::guess --inputs "$tmp/huge.json" --message-format json
jq -e --arg n "$nines" --arg sum "1${zeros}6" --arg y "2${zeros}0" '
    .input_types == ["BigInt","u8"] and .output_types == ["BigInt"] and
    .rows[1].learned == [$y] and
    [.rows[].signed_error] == [["-7"],[$n],["0"]] and
    .comparison == {inputs:3,exact:1,max_error:$n,total_error:$sum,limit:null,within_limit:null}
' "$tmp/out" >/dev/null
run 0 "$wide" --item wide::empty --input "$power"
printf 'wide::empty(%s) = false\n' "$power" | diff -u - "$tmp/out"
# Exercise odd and even group counts and the full digit budget through
# the runner. Compare against decimal strings without floating point.
jq -cn '[17,18,19,35,36,37,53,54,55,72,90,108,145,287,513,1024,65536]
    | [(.[] | [("9" * .),1]), ["-" + ("9" * 65535),1]]' > "$tmp/limits"
run 0 "$wide" --item wide::cost --inputs "$tmp/limits" --message-format json
jq -e --slurpfile input "$tmp/limits" '
    [.rows[].input[0]] == [$input[0][][0]] and
    all(.rows[:-1][]; .output == ["1" + ("0" * (.input[0] | length))]) and
    .rows[-1].output == ["-" + ("9" * 65534) + "8"]
' "$tmp/out" >/dev/null
jq -cn '[range(65536)]' > "$tmp/many"
run 0 "$basic" --item sample::narrow --inputs "$tmp/many" --message-format json
jq -e '(.rows | length) == 65536 and
    all(.rows[]; (.output[0] | tonumber) == ((.input[0] | tonumber) / 3 | floor))
' "$tmp/out" >/dev/null
for word in unsigned signed; do
    case $word in
        unsigned) value=340282366920938463463374607431768211455 ;;
        signed) value=-170141183460469231731687303715884105728 ;;
    esac
    run 0 "$wide" --item "wide::echo_$word" --input "$value"
    printf 'wide::echo_%s(%s) = %s\n' "$word" "$value" "$value" | diff -u - "$tmp/out"
done

# A failure after a valid first row must leave no partial comparison.
run 0 "$basic" --item sample::half --input 6
printf '%s\n' 'sample::half(6) = 3' | diff -u - "$tmp/out"
printf '%s\n' '[6,5]' > "$tmp/requires.json"
refuse 1 "$basic" --item sample::half --inputs "$tmp/requires.json"
reason 'input row 1 violates the precondition of sample::half'
cp -R "$basic" "$tmp/bad"
sed 's/ensures result == x \/ 2;/ensures result == 3;/' "$basic/src/sample.spec.mkt" > "$tmp/bad/src/sample.spec.mkt"
bad_id=$(pin "$tmp/bad")
[ "$basic_id" != "$bad_id" ]
run 0 "$basic" --item sample::half --as sample::half --model "$tmp/bad" \
    --input 6 --max-error 0 --message-format json
jq -e --arg a "$basic_id" --arg b "$bad_id" '
    .original.source_lock_digest == $a and .learned.source_lock_digest == $b and
    .rows[0].original == ["3"] and .rows[0].learned == ["3"] and
    .comparison.within_limit == true
' "$tmp/out" >/dev/null
printf '%s\n' '[6,8]' > "$tmp/ensures.json"
refuse 1 "$basic" --item sample::half --as sample::half --model "$tmp/bad" --inputs "$tmp/ensures.json"
reason 'sample::half failed at input [8]: sample::half#s1.postcondition.1 does not hold'
cp -R "$basic" "$tmp/impure"
printf '\n[capabilities]\nio = true\n' >> "$tmp/impure/Kamotsu.toml"
echo 'fn log(x: u8) -> u8 uses io { print_uint(x as u64); x }' >> "$tmp/impure/src/sample.mkt"
echo 'fn relay(x: u8) -> u8 uses io { if x == 0 { return log(x); } x }' >> "$tmp/impure/src/sample.mkt"
refuse 1 "$tmp/impure" --item sample::log --input 6
reason 'cannot measure sample::log'
refuse 1 "$tmp/impure" --item sample::relay --input 6
reason 'cannot measure sample::relay'
refuse 1 "$basic" --item sample::missing --input 6
refuse 1 "$basic" --item sample::half --as sample::line --input 6
reason 'matching input and output coordinates'
refuse 1 "$wide" --item wide::empty --input -1
reason 'outside the range of BigUint'
refuse 1 "$basic" --item sample::half --input 256
reason 'outside the range of u8'
refuse 1 "$basic" --item sample::half --input '[6,7]'
reason 'expected 1 input coordinates, got 2'
refuse 1 "$basic" --item sample::half --input '[6.0]'
reason '6.0 is not an exact integer'
printf '%s\n' '[[6],["6"]]' > "$tmp/duplicate.json"
refuse 1 "$basic" --item sample::half --inputs "$tmp/duplicate.json"
reason 'duplicate --inputs rows 0 and 1'

# The path and length checks must also reject files with valid row data.
printf '[6]' > "$tmp/row.json"
ln -s "$tmp/row.json" "$tmp/link"
refuse 1 "$basic" --item sample::half --inputs "$tmp/link"
dd if=/dev/zero bs=4096 count=4096 2>/dev/null | LC_ALL=C tr '\000' ' ' >> "$tmp/row.json"
[ "$(wc -c < "$tmp/row.json")" -eq 16777219 ]
refuse 1 "$basic" --item sample::half --inputs "$tmp/row.json"

refuse 2 "$basic" --input '[1]'
refuse 2 "$basic" --item sample::half
refuse 2 "$basic" --item sample::half --input 6 --inputs "$tmp/sensor.json"
refuse 2 "$basic" --item sample::half --input 6 --max-error 1
refuse 2 "$basic" --item sample::half --input 6 --model "$sensor"
refuse 2 "$basic" --item sample::half --input 6 --as sample::half --max-error -1
refuse 2 "$basic" --item sample::half --input 6 --item sample::half
refuse 2 "$basic" --item sample::half --input 6 --samples 5
[ "$(pin "$basic")" = "$basic_id" ] && [ "$(pin "$sensor")" = "$sensor_id" ] || unexpected 'source lock changed'
echo 'Checked evaluation of saved functions, comparisons, contract failures and invalid requests.'
