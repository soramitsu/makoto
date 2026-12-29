#!/bin/sh
# Widening, selected Option arms and literal record projections.
set -eu
export LC_ALL=C
d=$1
driver=$2
kit=$3
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
pins=$here/source-pinned
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-measures.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
model=source-model-v41
issue=issue-model-selections-v41
check=source-model-selections-v41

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

# Compare ordered identities with independent S0 releases. The selection
# methods and all requested compiler outputs are checked separately.
verify_package() {
    source=$1
    name=$2
    count=$3
    pin=$pins/$name.pin
    wire=$work/$name.wire
    "$driver" lock "$source" > "$work/lock"
    refuse 3 source-model-candidate-v40 "$source" "$work/lock"
    grep -Fxq "open $4" "$work/err"
    "$d" source-model-candidate-v41 "$source" "$work/lock" > "$work/candidate"
    cmp "$pin" "$work/candidate"
    "$d" "$model" "$source" "$pin" > "$work/report"
    grep -Fxq "$count source model obligations verified, including 0 checked weakenings." "$work/report"
    "$d" "$issue" "$source" "$pin" > "$wire"
    test "$(wc -l < "$wire")" -eq "$count"
    test "$(grep -c '"profile":"makoto-model-selection/41","method":[1-9][0-9]*}$' "$wire")" -eq "$count"
    awk -F '"' '$8 != $16 {exit 1} {print $12, $8}' "$wire" > "$work/goals"
    test "$(shasum -a 256 < "$work/goals" | cut -d' ' -f1)" = "$5"
    "$d" "$check" "$source" "$pin" "$wire" > "$work/replayed"
    grep -Fxq "$count declared library source proofs independently replayed." "$work/replayed"
    for action in build build-checked; do
        "$d" "$check" "$source" "$pin" "$wire" "--$action" > "$work/verified.c"
        "$driver" "$action-locked" "$source" "$work/lock" > "$work/locked.c"
        cmp "$work/verified.c" "$work/locked.c"
        "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types -DMAKOTO_TEST "$work/verified.c" -o "$work/test"
        "$work/test"
    done
    refuse 1 source-model-selections-v40 "$source" "$pin" "$wire"
    sed '1s/"method":/"method":0/' "$wire" > "$work/malformed"
    if cmp -s "$wire" "$work/malformed"; then exit 1; fi
    refuse 1 "$check" "$source" "$pin" "$work/malformed" --build


    for method in 979 981 982 983 984 985 986 987 988 989 1223 1224; do
        sed '1s/"method":[0-9]*}/"method":'"$method"'}/' "$wire" > "$work/wrong"
        if cmp -s "$wire" "$work/wrong"; then exit 1; fi
        refuse 1 "$check" "$source" "$pin" "$work/wrong" --build-checked
    done
}

verify_package "$pins/measures" measures 12 'measures::amount#s4.overflow.1' \
    81894b1bd70e5fced292de42568b88a8afc456d7d19aab6ef807e1be425d0b4e

# Some closed examples also admit earlier proofs. Check the widened
# ranges, Option arms and closed declarations with current methods.
sed -e '1s/"method":[0-9]*}/"method":980}/' \
    -e '2s/"method":[0-9]*}/"method":981}/' \
    -e '3s/"method":[0-9]*}/"method":980}/' \
    -e '5s/"method":[0-9]*}/"method":981}/' \
    -e '7,12s/"method":[0-9]*}/"method":982}/' "$wire" > "$work/explicit"
wire=$work/explicit
"$d" "$check" "$source" "$pin" "$wire" > "$work/replayed"
grep -Fxq '12 declared library source proofs independently replayed.' "$work/replayed"
for edit in '1s/980}$/981}/' '2s/981}$/980}/' '3s/980}$/982}/' '5s/981}$/983}/' \
    '7s/982}$/983}/' '8s/982}$/983}/' '10s/982}$/981}/' '12s/982}$/980}/'; do
    sed "$edit" "$wire" > "$work/crossed"
    if cmp -s "$wire" "$work/crossed"; then exit 1; fi
    refuse 1 "$check" "$source" "$pin" "$work/crossed" --build
done

# Each mutation gets a fresh lock, pin and complete selection binding,
# including both goal identities on every changed line. Reuse only the
# original method choices. Check refusal at the exact changed claim.
check_false() {
    root=$work/$1
    cp -R "$source" "$root"
    sed "$3" "$source/src/$2" > "$root/src/$2"
    other=$pins/${name}_$1.pin
    "$driver" lock "$root" > "$work/changed.lock"
    test "$(cut -d' ' -f2 "$work/changed.lock")" = "$(cut -d' ' -f3 "$other")"
    test "$(grep -c "$5" "$work/rebound")" -eq "$count"
    awk -F '"' '$8 != $16 {exit 1} {print $12, $8}' "$work/rebound" > "$work/goals"
    test "$(shasum -a 256 < "$work/goals" | cut -d' ' -f1)" = "$6"
    refuse 3 "$model" "$root" "$other" --build
    grep -Fxq "open $4" "$work/err"
    refuse 1 "$issue" "$root" "$other"
    refuse 1 "$check" "$root" "$other" "$work/rebound" --build-checked
}

sed \
    -e 's/sha256:66d996c0fa7e2888b27b1adcf658d0b11311d5f1c94f9498dd19f47ac2373c94/sha256:5f10d25b948c20f80f246425869189452a8e99491c454870c2cf9223708bc801/g' \
    -e '2s/sha256:b6728a243bed549eac3429f24116d9265beb755e3f4008ca62642633280cdb67/sha256:0a8dd130a7db5ee3ca6c1cf788c9c3c4246fd3143375761147f1cbd65e22ae4d/g' \
    -e '5s/sha256:374e2ef65664a30b1ec45026df6f46ffcd2ecb4700696a2a55a2598db80b9308/sha256:61c5ac876ce479581945d53296c936b230be7d4613a28dae0759509a37ad8f57/g' \
    -e '6s/sha256:d72bc793e5dd981fc064b9ad40046b19d70af1d9f6064bf0ccc903937ffd41d5/sha256:34b0c004d68f604d190462a9a3db3375f9d656243b6dd95b081d07afa19fea37/g' \
    -e '8s/sha256:4a3b34bd2ee8473f8ba1759d1027dffb66ce68a1a6b6fd5242b70766270a51a4/sha256:1c5e0563f75aa0d41dd6be346f885b946f05fc8550204c761eb3132e1669f48a/g' \
    -e '10s/sha256:7cfb52a2d807f6862ab79acef669d9e4fef16782ed3b9608cd5085183f0d0b0a/sha256:8d7a2842002c8c8d704829637120fecc537d65c0362b99247bc4bf04dc1e0c38/g' \
    -e '12s/sha256:193f73697d99b09c39215e890796e90be1aedd281683cbaede2bae8f5328b209/sha256:bd4195a2d70b58faf0f55609823383b3d89480b690603d32980c35e6bfcb91c9/g' \
    "$wire" > "$work/rebound"
check_false plain measures.spec.mkt 's%it\.mode == 0 && v == it\.value%it.mode == 0 \&\& v != it.value%' 'measures::amount#s6.postcondition.1' \
    5f10d25b948c20f80f246425869189452a8e99491c454870c2cf9223708bc801 5224d89f92a993138fd298bf3d5ba4386e212c6b090f01b61c55cf6e02022572

sed \
    -e 's/sha256:66d996c0fa7e2888b27b1adcf658d0b11311d5f1c94f9498dd19f47ac2373c94/sha256:24df8e011bb72d154460cec225fd1934fd4825e65315b69181a4e41418d36e57/g' \
    -e '2s/sha256:b6728a243bed549eac3429f24116d9265beb755e3f4008ca62642633280cdb67/sha256:91656173074eae8095ba51a6057b19b6aed80e560c529e8b9424c39c27e15ed4/g' \
    -e '5s/sha256:374e2ef65664a30b1ec45026df6f46ffcd2ecb4700696a2a55a2598db80b9308/sha256:f9d1d8e6cf7b6178bb4d742ce5e2cb10ac85addbe02ab451fdceb96e7c7e0e6a/g' \
    -e '6s/sha256:d72bc793e5dd981fc064b9ad40046b19d70af1d9f6064bf0ccc903937ffd41d5/sha256:827cdf12bd565dacd3aac1720e42bd84c242b110aa25bbd75fb96569e202348a/g' \
    -e '8s/sha256:4a3b34bd2ee8473f8ba1759d1027dffb66ce68a1a6b6fd5242b70766270a51a4/sha256:7a184f63295c994ebd414e0d66f6171087d1bc2606c8c4eb6ada71b16aacfb2a/g' \
    -e '10s/sha256:7cfb52a2d807f6862ab79acef669d9e4fef16782ed3b9608cd5085183f0d0b0a/sha256:bff5c7553897864178c9f8292be2a77a837a9ba6c26b4d382e1676244b5bebeb/g' \
    -e '12s/sha256:193f73697d99b09c39215e890796e90be1aedd281683cbaede2bae8f5328b209/sha256:a4a62dea5c09bda3f43375350be656017641f06f445f514af5b49d4e1e45dae5/g' \
    "$wire" > "$work/rebound"
check_false negative measures.spec.mkt 's%v == -1 - it\.value%v == -2 - it.value%' 'measures::amount#s14.postcondition.1' \
    24df8e011bb72d154460cec225fd1934fd4825e65315b69181a4e41418d36e57 1931ab08941dcdb8b1a1036f4a0bf411d61d0b1f2b9d734763beaa8893fbb491

sed \
    -e 's/sha256:66d996c0fa7e2888b27b1adcf658d0b11311d5f1c94f9498dd19f47ac2373c94/sha256:6aba482004c660ec4e6983dc0e38dc13af20e74580ba3a86f921bcd86b3a9082/g' \
    -e '11s/sha256:4f5fe4d5a5624f04492e146c2b2d483188e20abf5c4da6f0bc200e3f3a22ace9/sha256:a40cde02b07f3eacaf55ca5c2668285196b63dc3fea410ce7eff5d71c4f815d1/g' \
    -e '12s/sha256:193f73697d99b09c39215e890796e90be1aedd281683cbaede2bae8f5328b209/sha256:86c4d2079aba7c24709473fad5e47e6d937d9e3694da00eeebf67c8a6ae67e7f/g' \
    "$wire" > "$work/rebound"
check_false positive measures.spec.mkt 's%== Some(23);%== Some(22);%' 'measures::@example3#d.example.2' \
    6aba482004c660ec4e6983dc0e38dc13af20e74580ba3a86f921bcd86b3a9082 8069859256bb9cfb5ae974f3376c02890ef541f62379d6a0eeeeca26afa6d013

sed \
    -e 's/sha256:66d996c0fa7e2888b27b1adcf658d0b11311d5f1c94f9498dd19f47ac2373c94/sha256:1bb08d286f6fd16ab7552ad13acc806ce4358467e7f7d00c70f11f20fe5d546c/g' \
    -e '9s/sha256:5f681602cbc931a008902dfa0d3da0335ee92f08f898e3856b9ee8a4c5858e38/sha256:c1138c888505368f9045e774499212ba0b02559602099d1e6adadff77d5c7aa8/g' \
    -e '10s/sha256:7cfb52a2d807f6862ab79acef669d9e4fef16782ed3b9608cd5085183f0d0b0a/sha256:8b5a14992003f43e0d2202dee37a912125d4a2dab6cdaa2a1ec4762507258d1f/g' \
    "$wire" > "$work/rebound"
check_false excluded measures.spec.mkt 's%!= Some(0);%!= Some(-1);%' 'measures::@example2#d.example.2' \
    1bb08d286f6fd16ab7552ad13acc806ce4358467e7f7d00c70f11f20fe5d546c f6809e5994f6d6819d00c0afe3ee46cdfaecddff3f8c0d58b2664180c8e96479

# Compare the complete Ciborium list first. No code may be emitted for
# this root while any of the nine statements remains open.
root=$kit/libraries/ciborium
pin=$pins/ciborium-v41.pin
previous=$pins/ciborium-v33.open
"$driver" lock "$root" > "$work/root.lock"
cmp "$work/root.lock" "$kit/locks/ciborium"
refuse 3 "$model" "$root" "$pin" --build-checked
cmp "$pins/ciborium-v41.open" "$work/err"
test "$(wc -l < "$work/err")" -eq 9

# Observe the new methods on the original declarations and the 55
# formerly open claims. These subsets have no build authority.
"$d" export-model-v1 "$root" "$pin" --ordinary > "$work/archive"
test "sha256:$(shasum -a 256 < "$work/archive" | cut -c1-64)" = "$(cut -d' ' -f4 "$pin")"
tr '\000\n' '\n\037' < "$work/archive" > "$work/rows"
tr '\n\037' '\000\n' < "$work/rows" | cmp - "$work/archive"
awk 'NR == FNR {want[$2] = 1; next}
     FNR == 1 {print; next}
     FNR % 2 == 0 {keep = ($0 in want)}
     keep {print}' "$previous" "$work/rows" > "$work/subset"
test "$(wc -l < "$work/subset")" -eq 111
coverage() {
    tr '\n\037' '\000\n' < "$1" > "$work/bytes"
    digest=$(shasum -a 256 < "$work/bytes" | cut -c1-64)
    status=0
    "$d" "archive-coverage-v$2" "$work/bytes" "$digest" > "$work/report" || status=$?
    test "$status" = "$3"
    grep -q "^total $4 .* open $5$" "$work/report"
}
coverage "$work/subset" 242 3 55 55
grep '^open ' "$work/report" | cmp - "$previous"
coverage "$work/subset" 244 3 55 9
grep '^open ' "$work/report" | cmp - "$pins/ciborium-v41.open"
for item in 'widened_ranges 2' 'returned_choices 2' 'closed_projections 6' \
    'declared_outcomes 15' 'optional_progress 3' 'policy_refutations 4' \
    'projected_predicates 4' 'finite_widths 4' 'forwarded_results 6'; do
    grep -q " $item " "$work/report"
done

# Reverse every proposition, preserving all premises and definitions.
awk -F '\037' 'BEGIN {OFS=FS} NR > 1 && NR % 2 == 1 {
    if (substr($NF,1,2)=="  ") $NF="  ¬(" substr($NF,3) ")"
    else $NF="¬(" $NF ")"
} {print}' "$work/subset" > "$work/negated"
coverage "$work/negated" 244 3 55 55
grep '^open ' "$work/report" | cmp - "$previous"
echo 'Verified 12 claims and rejected four repinned false sources. Checked 46 new Ciborium proofs, 55 negations and the nine remaining open claims.'
