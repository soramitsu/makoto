#!/bin/sh
# Bounded byte cells, closed record examples and conditional returns.
set -eu
export LC_ALL=C
d=$1
driver=$2
kit=$3
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
pins=$here/source-pinned
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-lanes.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
model=source-model-v20
issue=issue-model-selections-v20
check=source-model-selections-v20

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
    refuse 3 source-model-candidate-v19 "$source" "$work/lock"
    grep -Fxq "open $4" "$work/err"
    "$d" source-model-candidate-v20 "$source" "$work/lock" > "$work/candidate"
    cmp "$pin" "$work/candidate"
    "$d" "$model" "$source" "$pin" > "$work/report"
    grep -Fxq "$count source model obligations verified, including 0 checked weakenings." "$work/report"
    "$d" "$issue" "$source" "$pin" > "$wire"
    test "$(wc -l < "$wire")" -eq "$count"
    test "$(grep -c '"profile":"makoto-model-selection/20","method":[1-9][0-9]*}$' "$wire")" -eq "$count"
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
    refuse 1 source-model-selections-v19 "$source" "$pin" "$wire"
    sed '1s/"method":/"method":0/' "$wire" > "$work/malformed"
    if cmp -s "$wire" "$work/malformed"; then exit 1; fi
    refuse 1 "$check" "$source" "$pin" "$work/malformed" --build
    sed 's/"method":660}/"method":662}/' "$wire" > "$work/wrong"
    if cmp -s "$wire" "$work/wrong"; then exit 1; fi
    refuse 1 "$check" "$source" "$pin" "$work/wrong" --build-checked
    test "$(grep -c '"method":660}$' "$wire")" -eq 1
    test "$(grep -c '"method":663}$' "$wire")" -eq 2
}

verify_package "$pins/lanes" lanes 15 'lanes::fields#d.refinement.1' \
    55cfb5b93d931d6c17048fd79ce18905b419c6387de7248c59a4f794e72c4b35
grep -q ' computed_cells 1 closed_fields 0 repeated_guards 1 returned_branches 2 impossible_calls 1 ' "$work/report"
for method in 662 664; do
    test "$(grep -c '"method":'"$method"'}$' "$wire")" -eq 1
done
# Earlier rules also accept the examples. Exercise the new closed rule
# against both a positive equality and a negated Boolean equivalence.
sed -e '12s/"method":[0-9]*}/"method":661}/' \
    -e '15s/"method":[0-9]*}/"method":661}/' "$wire" > "$work/closed"
test "$(grep -c '"method":661}$' "$work/closed")" -eq 2
"$d" "$check" "$source" "$pin" "$work/closed" > "$work/closed-report"
cmp "$work/replayed" "$work/closed-report"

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
    -e 's/sha256:699fb0486983e5461fdbd3638bc559c61dd40ae0011df42d4ebe85009b76ebf2/sha256:9c332c56ddf87834a12c1d6f8242731399951d9b4e14437a897fc26b432d883d/g' \
    -e '1s/sha256:c6211222e12aab0bf7fa582273023e2e79c3d30e05ea26eb7b1f22178c0f12ef/sha256:ed4e633b1eedc315b30e5da7e8c4df274f267b5360959d92c47440edf9f12e02/g' \
    -e '2s/sha256:1dd4dd6f98a01ed13daf6df89411297e1ed2963009f7daac1921c745bae5cc34/sha256:ae77f241065d9e49bff2f5a6a4163fd60144621fa2563fa16858bc7f2a15dc07/g' \
    -e '3s/sha256:251b450890a2ab1784e276f549c19e2f1e7435b066af54d354773e551a43ebb8/sha256:7fbba71252dbf8ead600997f8729ff165908897b58769b55adace897dcd66a81/g' \
    -e '4s/sha256:bb73d1985ed623f1065710d22e9e46ffb3901accbfbaf9f2d2685f5fb0c7db81/sha256:103af8cb2dbf3a40f4ff4ac4d4e4ef48df62c288508bd7e5088d744af71a6211/g' \
    -e '5s/sha256:f90458bdbc82f88b1984615d74761dde421e5314d886916de6d281036f4d0990/sha256:abf0322fa7efd0efdf04d003e1b40a7469c7598f28846325615aabe3a99588fb/g' \
    -e '6s/sha256:c41210e273cd97646d3fd25af94d3b492bf8ca30143a5a48f9c2b69a301910c9/sha256:c1a6e1150c0ecdf8ace49f7b31169c72173f16f6974e3274bb82f73a08af754b/g' \
    -e '7s/sha256:8f7d79ed6d96e536be4adb0dab788b9926f25d44ef6e317e17fd1a93a2c3ec2d/sha256:31dd181cd0e745334ecb164879c199147a92e3f2548d193b0f07a2c322e1c371/g' \
    -e '8s/sha256:4fe9b4897f435caf2736f18da9dca2de68b4df442df41dbd744843530fc4d61a/sha256:874634b5c60bc198af8e82e88f8e0a049a68e77c1b7d2c2aceb402e8642ecc2b/g' \
    -e '9s/sha256:928998f6ba9b234b7a211e03525f72274f588c6c9ee2eb11c74d48194de60960/sha256:c7bf5cf0a0320c9d50814777c31f1827bc45f8fd396ba1a9341c7b6ef8a49a0f/g' \
    -e '10s/sha256:98c4b6bfe2950c283ddf446ff9b55d04336e0154696a729806d2fd5c1d7e257f/sha256:e7d2c08e9464a75fd9f73af3ee23339b5c0cdd4893821ccdc1dec6de917534de/g' \
    -e '11s/sha256:24dbc571cafa44c790b87b45402a138d14174c6bae932ea558ba9a1bd3f34c87/sha256:31116351d0b8407fd1fd5afbfd2df7f936aa2562f2ed25ff5fa671d696e3cece/g' \
    -e '12s/sha256:9e4d85bca8b42e58a3775e910eab14c0eb302c5183243690a0761626a874d27d/sha256:1c97f17d702116be62c4e453dcd4eeab246d85799cbb2c1d0a5ee1e2e6a1414c/g' \
    -e '13s/sha256:6c82dfa53e082b053752014d286eb0a96bc3e3cda6da0eedfcf2cf49ea91e7cf/sha256:171fbc2f97b1166f9eecadb676a553513f27824619528ca6408d72a64f84046b/g' \
    -e '14s/sha256:0592ddf7e185309e7ce6d3d6ad61642c5d5810c8d09490cc823f316a10dc406d/sha256:f74609ee896d52fc99d344f2746f999ec45b51654b2043883dbf9c0989f127d1/g' \
    -e '15s/sha256:d78cd5a89d6f8c7145271026807857ef2fcb8d8c1ef426a90cdbed5c2cc8be81/sha256:1a39dfcb660eb9dc41c7ba76385672432dba33156c5c9ba1d5b429eb3684b594/g' \
    "$wire" > "$work/rebound"
check_false sum lanes.spec.mkt 's/n + 15/n + 16/' 'lanes::fields#d.refinement.1' \
    9c332c56ddf87834a12c1d6f8242731399951d9b4e14437a897fc26b432d883d 7519fd77487e213ac116c1563a442158211a2c6792ed404e9961db36df66af83

sed \
    -e 's/sha256:699fb0486983e5461fdbd3638bc559c61dd40ae0011df42d4ebe85009b76ebf2/sha256:023154943ed480dda043a584b7d3469523fd1be6f71bd08b016bf349fe3130d3/g' \
    -e '5s/sha256:f90458bdbc82f88b1984615d74761dde421e5314d886916de6d281036f4d0990/sha256:d436fbe504c3de8232a4589ea033646a732c070f3bea883b3f9ae2529d264d9e/g' \
    -e '6s/sha256:c41210e273cd97646d3fd25af94d3b492bf8ca30143a5a48f9c2b69a301910c9/sha256:333efcb47aab13419383955de5ec8fdb27814ab11a9bbec3b34f83362770fd90/g' \
    "$wire" > "$work/rebound"
check_false guard lanes.mkt 's/input.end > bytes.len()/input.end >= bytes.len()/' 'lanes::check#s4.postcondition.1' \
    023154943ed480dda043a584b7d3469523fd1be6f71bd08b016bf349fe3130d3 341e474eedd4494395077e31240f57e24ec965ffa37a907c44ad947adec5a972

sed \
    -e 's/sha256:699fb0486983e5461fdbd3638bc559c61dd40ae0011df42d4ebe85009b76ebf2/sha256:1768c8c7e2ef924cde7aeb6525be00a462b96aede31a8725563a901a9a41ec9b/g' \
    -e '7s/sha256:8f7d79ed6d96e536be4adb0dab788b9926f25d44ef6e317e17fd1a93a2c3ec2d/sha256:237fb96a7fff3bca8c380cbc6deebf7d3069e19538a97833d65f886908a8c2d6/g' \
    "$wire" > "$work/rebound"
check_false branch lanes.mkt 's/return Answer { span: Span { start: 0, end: 0 }/return Answer { span: Span { start: 0, end: 1 }/' 'lanes::route#s22.postcondition.1' \
    1768c8c7e2ef924cde7aeb6525be00a462b96aede31a8725563a901a9a41ec9b 1d6667755fe13a6f32bb6095cc4fb6270896799c973da41ea4ba7a157a184ad9

sed \
    -e 's/sha256:699fb0486983e5461fdbd3638bc559c61dd40ae0011df42d4ebe85009b76ebf2/sha256:8c32f6f5356db13db361577c07a8a0e944badd11deea89edcbcf34e534b9615c/g' \
    -e '9s/sha256:928998f6ba9b234b7a211e03525f72274f588c6c9ee2eb11c74d48194de60960/sha256:fc52833e4f619069729c8bac862385b92d33ea6145e788b314412d65ba67f578/g' \
    "$wire" > "$work/rebound"
check_false forward lanes.mkt '/fn dispatch/,$s/input.end > 16/input.end > 17/' 'lanes::dispatch#s1.postcondition.1' \
    8c32f6f5356db13db361577c07a8a0e944badd11deea89edcbcf34e534b9615c d640eb4b6748e1206c82caf3830f46d75ec366c5f60a901ea6f13e37cfe1c519

sed \
    -e 's/sha256:699fb0486983e5461fdbd3638bc559c61dd40ae0011df42d4ebe85009b76ebf2/sha256:52364f94adba4479acce2a0c06d847ae592d3197f9d768d8053cf144bb3b0e32/g' \
    -e '15s/sha256:d78cd5a89d6f8c7145271026807857ef2fcb8d8c1ef426a90cdbed5c2cc8be81/sha256:ddbc42220ba2e541cea5bf29483f8b708a29ee1fc1bee3af70039be70b3764e5/g' \
    "$work/closed" > "$work/rebound"
check_false example lanes.spec.mkt 's/Some(2)) != false;/Some(2)) != true;/' 'lanes::@example2#d.example.3' \
    52364f94adba4479acce2a0c06d847ae592d3197f9d768d8053cf144bb3b0e32 3883f63af5f78970cb689136ad06112c3f11ab1968c2d58934e1d5592490c13d

# Check the complete linked root. Its retained claims cannot authorize emission.
module=$kit/libraries/iroha_version
"$driver" lock "$module" > "$work/version.lock"
cmp "$kit/locks/iroha_version" "$work/version.lock"
refuse 3 "$model" "$module" "$pins/iroha_version-v20.pin" --build-checked
cmp "$pins/iroha_version-v20.open" "$work/err"
test "$(wc -l < "$work/err")" -eq 48
echo 'Verified 15 claims, rejected five false variants and confirmed 48 open iroha_version obligations.'
