#!/bin/sh
# Verify decimal spelling, coordinate ranges and canonical duplicate checks.
# rows-check.sh [DIRECTORY_WITH_SELF_HOSTED_TOOLS]
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
tools=${1:-$here/../../../target/toolchain}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/evaluate-rows-check.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
export LC_ALL=C

accept() {
    "$tool" "$@" > "$tmp/actual" 2> "$tmp/error" || { cat "$tmp/error" >&2; exit 1; }
    test ! -s "$tmp/error"
    cmp "$tmp/expected" "$tmp/actual"
}

reject() {
    wanted=$1
    shift
    code=0
    "$tool" "$@" > "$tmp/actual" 2> "$tmp/error" || code=$?
    if [ "$code" -ne 1 ] || [ -s "$tmp/actual" ] || ! grep -Fq -e "$wanted" "$tmp/error"; then
        echo "expected refusal for $* containing $wanted" >&2
        cat "$tmp/error" >&2
        exit 1
    fi
}

# Each generated file has an independent expected answer. Include the
# last accepted row, byte and digit, then exceed each bound by one.
awk 'BEGIN {
    for (i=65535; i>=0; i--) printf "%s[%d,%s]",(i==65535 ? "[" : ","),i,(i%2 ? "true" : "false")
    print "]"
}' > "$tmp/all"
awk 'BEGIN {for (i=65535; i>=0; i--) print i,i%2}' > "$tmp/answer"
sed 's/]$/,[65536,true]]/' "$tmp/all" > "$tmp/too-many"
awk 'BEGIN {s="8"; for(i=0;i<16;i++) s=s s; print s}' > "$tmp/digits"
awk 'BEGIN {s="\\u0038"; for(i=0;i<16;i++) s=s s; print "\"" s "\""}' > "$tmp/quoted"
{ printf '%s' '-'; cat "$tmp/digits"; } > "$tmp/long"
printf '%16777216d' 1 > "$tmp/padded"
{ cat "$tmp/padded"; printf ' '; } > "$tmp/large"
ln -s "$tmp/all" "$tmp/link"
long_path=$(awk 'BEGIN {for(i=0;i<4097;i++)printf "x"}')
types=$(awk 'BEGIN {for(i=0;i<256;i++) printf "%sBigUint",(i ? " " : "")}')
excess=$(awk 'BEGIN {for(i=0;i<257;i++) printf "%su8",(i ? " " : "")}')
awk 'BEGIN {for(i=0;i<256;i++) printf "%s%d",(i ? "," : "["),i; print "]"}' > "$tmp/wide"
awk 'BEGIN {for(i=0;i<256;i++) printf "%s%d",(i ? " " : ""),i; print ""}' > "$tmp/coords"

for kind in seed checked; do
    tool=$tmp/rows-$kind
    sh "$here/rows-build.sh" "$tools/makoto-$kind" "$tool"
    printf '255 1 -128 65535 -32768 4294967295 -2147483648\n0 0 127 0 32767 0 2147483647\n' > "$tmp/expected"
    accept batch 'u8 bool i8 u16 i16 u32 i32' <<'JSON'
[ [ "00255", true, "\u002D128", 65535, -32768, 4294967295, "-2147483648" ],
  [ -0, "0", "+127", "-000", 32767, 0, 2147483647 ] ]
JSON
    printf '18446744073709551615 -9223372036854775808 18446744073709551615 340282366920938463463374607431768211455 -170141183460469231731687303715884105728\n' > "$tmp/expected"
    accept single 'u64 i64 usize u128 i128' <<'JSON'
[18446744073709551615,"-9223372036854775808",18446744073709551615,340282366920938463463374607431768211455,-170141183460469231731687303715884105728]
JSON
    printf '1\n0\n' > "$tmp/expected"
    printf '%s\n' '["\\u002b00\\u0031",[false]]' | reject 'expected an integer' batch bool
    printf '%s\n' '["\u002b00\u0031",[false]]' | accept batch bool
    printf '1\n' > "$tmp/expected"
    accept single bool < "$tmp/padded"
    reject 'exceeds 16 MiB' single bool < "$tmp/large"
    cp "$tmp/answer" "$tmp/expected"
    accept batch 'u32 bool' < "$tmp/all"
    accept batch 'u32 bool' "$tmp/all" </dev/null
    reject 'cannot read a stable' batch 'u32 bool' "$tmp/link"
    reject 'cannot read a stable' batch 'u32 bool' "$tmp/missing"
    reject 'at most 16 MiB' batch bool "$tmp/large"
    reject 'usage' batch bool "$long_path"
    reject 'usage' batch bool "$tmp/all" extra
    reject '65536 rows' batch 'u32 bool' < "$tmp/too-many"
    cp "$tmp/coords" "$tmp/expected"
    accept single "$types" < "$tmp/wide"
    reject '256' single "$excess" < "$tmp/wide"
    cp "$tmp/digits" "$tmp/expected"
    accept single BigUint < "$tmp/quoted"
    accept single BigInt < "$tmp/digits"
    reject '65536 digits' single BigInt < "$tmp/long"

    # A scalar, its singleton array, a quoted integer and an equivalent
    # boolean all denote the same one-coordinate row.
    echo '[0,true,["01"],0]' | reject 'duplicate --inputs rows 1 and 2' batch bool
    echo '[[9,1],[3,0],["9",true],[3,false],[9,"+1"]]' | reject 'duplicate --inputs rows 0 and 2' batch 'u8 bool'
    echo '[-0,"+00"]' | reject 'duplicate --inputs rows 0 and 1' batch BigInt
    echo '[]' | reject '65536 rows' batch u8
    echo '1' | reject 'expected an array' batch u8
    echo '[]' | reject 'expected 1 input coordinates, got 0' single u8
    echo '[[1,2],[3]]' | reject 'input row 1: expected 2' batch 'u8 u8'
    echo '[0,true]' | reject 'coordinate 2 needs i8' single 'u8 i8'
    echo '[6.0]' | reject '6.0 is not an exact integer' single BigUint
    echo '[0,-1e3]' | reject 'input row 1: -1e3 is not an exact integer' batch BigInt
    for token in '""' '"1 2"' '"0_1"' '" 2"' '"-"' '"-+1"' '"\ud800"' 'null' '{}' '[[1]]'; do
        printf '%s\n' "$token" | reject 'expected an integer' single BigInt
    done
    for bad in '' '+1' '01' '[1,]' '[1 2]' '[1]junk' '"\x31"'; do
        printf '%s\n' "$bad" | reject 'invalid --input JSON' single BigInt
    done
    printf '\377' | reject 'invalid --inputs JSON' batch BigInt
    for t in 'u03' 'u08' 'i128 ' ' bool' 'u8  i8' 'i32bool' 'u256' 'bigint' 'isize'; do
        echo '0' | reject 'input types' single "$t"
    done
    while read -r type number; do
        printf '%s\n' "$number" | reject "outside the range of $type" single "$type"
    done <<'OVER'
bool 2
u8 256
i8 -129
i8 128
u16 -1
u16 65536
i16 32768
i16 -32769
i32 -2147483649
i32 2147483648
u32 4294967296
i64 9223372036854775808
i64 -9223372036854775809
u64 18446744073709551616
usize 18446744073709551616
i128 170141183460469231731687303715884105728
i128 -170141183460469231731687303715884105729
u128 340282366920938463463374607431768211456
BigUint -1
OVER
    reject 'usage' single u8 extra </dev/null
    reject 'usage' single </dev/null
    reject 'expected single or batch' other u8 </dev/null
    echo "$kind matched exact rows, ranges, duplicates and input limits"
done
