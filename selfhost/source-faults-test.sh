#!/bin/sh
# Record constructors, tag disjointness and guarded payload bounds.
set -eu
export LC_ALL=C
d=$1
driver=$2
kit=$3
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
pins=$here/source-pinned
pin=$pins/faults.pin
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-faults.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
root=$work/faults
wire=$work/proof
model=source-model-v15
issue=issue-model-selections-v15
check=source-model-selections-v15

refuse() {
    expected=$1
    shift
    status=0
    "$d" "$@" > "$work/out" 2> "$work/err" || status=$?
    if [ "$status" != "$expected" ] || [ -s "$work/out" ]; then
        cat "$work/err" >&2
        echo "Expected refusal $expected without output from $*" >&2
        exit 1
    fi
}

cp -R "$pins/faults" "$root"
"$driver" lock "$root" > "$work/lock"
refuse 3 source-model-candidate-v14 "$root" "$work/lock"
grep -Fxq 'open faults::fault#s4.postcondition.1' "$work/err"
"$d" source-model-candidate-v15 "$root" "$work/lock" > "$work/candidate"
cmp "$pin" "$work/candidate"
"$d" "$model" "$root" "$pin" > "$work/report"
grep -q '^total 12 established 4 .* constructed_records 1 constructed_matches 1 constructor_bounds 1 .*open 0$' "$work/report"
grep -Fxq '12 source model obligations verified, including 0 checked weakenings.' "$work/report"
"$d" "$issue" "$root" "$pin" > "$wire"
test "$(wc -l < "$wire")" -eq 12
test "$(grep -c '"profile":"makoto-model-selection/15","method":[1-9][0-9]*}$' "$wire")" -eq 12
for method in 524 525 526; do
    test "$(grep -c '"method":'"$method"'}$' "$wire")" -eq 1
done
# Compare ordered identities against the twelve independently verified S0 claims.
awk -F '"' '$8 != $16 {exit 1} {print $12, $8}' "$wire" > "$work/goals"
test "$(shasum -a 256 < "$work/goals" | cut -d' ' -f1)" = eee6bcf023e056cc73d3c85ae81b8335378c23ffc8317eb903b3654d4c5e38a8
"$d" "$check" "$root" "$pin" "$wire" > "$work/replayed"
grep -Fxq '12 declared library source proofs independently replayed.' "$work/replayed"
for action in build build-checked; do
    "$d" "$check" "$root" "$pin" "$wire" "--$action" > "$work/verified.c"
    "$driver" "$action-locked" "$root" "$work/lock" > "$work/locked.c"
    cmp "$work/verified.c" "$work/locked.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types -DMAKOTO_TEST "$work/verified.c" -o "$work/test"
    "$work/test"
done
refuse 1 source-model-selections-v14 "$root" "$pin" "$wire"
sed '2s/"method":/"method":0/' "$wire" > "$work/malformed"
if cmp -s "$wire" "$work/malformed"; then exit 1; fi
refuse 1 "$check" "$root" "$pin" "$work/malformed" --build

sed 's/"method":525}/"method":524}/' "$wire" > "$work/wrong"
refuse 1 "$check" "$root" "$pin" "$work/wrong" --build-checked

# Change one contract or operation at a time. Each fresh pin binds
# the resulting source and claims, including the false proposition.
f=src/faults.mkt
check_false() {
    other=$pins/faults_$1.pin
    sed "$2" "$pins/faults/$f" > "$root/$f"
    "$driver" lock "$root" > "$work/changed.lock"
    test "$(cut -d' ' -f2 "$work/changed.lock")" = "$(cut -d' ' -f3 "$other")"
    refuse 3 source-model-candidate-v15 "$root" "$work/changed.lock"
    refuse 3 "$model" "$root" "$other" --build
    grep -Fxq "open faults::$3" "$work/err"
    refuse 1 "$issue" "$root" "$other"
    test "$(grep -c "$4" "$work/rebound")" -eq 12
    refuse 1 "$check" "$root" "$other" "$work/rebound" --build-checked
}

sed \
    -e 's/sha256:ffdf1be2107afad1f5222aa2d11ecbfd02080ee7b37bdf3643dc88708deb8308/sha256:748a0f5cf55f64fa0048187b2c5cc0f90c2cb94dad678d97392537cac4b7484f/g' \
    -e '5s/sha256:8c831e58ba780a5d966f2304098ae140f3b22b382c8f3a8b2548b0abbc7a4cfd/sha256:5e3e74c92bd676819eee9013f568b6d9353c6730d2b2962b46e19faf151edfa8/g' \
    "$wire" > "$work/rebound"
check_false wrong 's/kind: FaultKind::Short, offset: input.len() as usize/kind: FaultKind::Long, offset: input.len() as usize/' 'fault#s4.postcondition.1' '748a0f5cf55f64fa004'

sed \
    -e 's/sha256:ffdf1be2107afad1f5222aa2d11ecbfd02080ee7b37bdf3643dc88708deb8308/sha256:cf55e479ff9305908a3e93404106e53c27173fc09022e76069bb664fb46e5534/g' \
    -e '6s/sha256:7b4b2620c1a8ed3805e22ecf2435ac6717ec46ef65e5306dd5fe91ac65b0a01d/sha256:618a061fc97126ec4a3b1d3ae8ccaf2e27c8032483b33a67c3730f19155e4364/g' \
    "$wire" > "$work/rebound"
check_false branch 's/e.kind == FaultKind::Invalid/e.kind == FaultKind::Short/' 'fault#s4.postcondition.2' 'cf55e479ff9305908a3'

sed \
    -e 's/sha256:ffdf1be2107afad1f5222aa2d11ecbfd02080ee7b37bdf3643dc88708deb8308/sha256:70cae39d1bd3d1ad37d8d6d273a59af03efb972289ebc10469cb1f25edfe7a9b/g' \
    -e '2s/sha256:e0556561280180370ed0b561e99b57069ef486396ec09cccf129c895981023ac/sha256:37f5035995b913bdc2fb4681ebfb0b4bcf1b8893c4ae61e2ccd50cd0766bd5a8/g' \
    -e '3s/sha256:6a9d83c3c1d9cf1e2ff43fd452766b17fa45e68fdd105b97557be1fa87a755d6/sha256:df4ffcf4edd62342a60e66c11dc9890c71a25f19768ed212cb851c2e150669b9/g' \
    "$wire" > "$work/rebound"
check_false overflow 's/16 \* hi/18 * hi/' 'high#s5.overflow.1' '70cae39d1bd3d1ad37d'

# Keep all unproved goals in the ordinary hex archive open by ID.
module=$kit/libraries/hex
"$driver" lock "$module" > "$work/hex.lock"
cmp "$kit/locks/hex" "$work/hex.lock"
sed 's@model/13 archive-coverage-v188@model/15 archive-coverage-v192@' "$pins/hex.pin" > "$work/hex.pin"
refuse 3 "$model" "$module" "$work/hex.pin" --build-checked
cmp "$pins/hex-v15.open" "$work/err"
test "$(wc -l < "$work/err")" -eq 34
echo 'Verified twelve claims, rejected three false variants and confirmed the 34 open hex obligations.'
