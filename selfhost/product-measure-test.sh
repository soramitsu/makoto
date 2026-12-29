#!/bin/sh
# Ukehi produces a mathematical product in a loop measure, with
# multiplication binding tighter than subtraction in either order.
set -eu
derive=$1
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-product.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$work/input" <<'MKT'
fn lanes(limit: usize) -> usize {
    if limit > 64 { return 0; }
    let mut i: usize = 0;
    while i < 2 * limit
        decreases 2 * limit - i
    {
        i += 1;
    }
    return i;
}

fn blocks(width: usize) -> usize {
    if width > 8 { return 0; }
    let mut i: usize = 0;
    while i < width * 128
        decreases width * 128 - i
    {
        i += 1;
    }
    return i;
}

fn main() {}
MKT
"$derive" inventory-full "$work/input" > "$work/out"
if command -v sha256sum >/dev/null 2>&1; then
    hash=$(sha256sum < "$work/out")
else
    hash=$(shasum -a 256 < "$work/out")
fi
# Six statements from the independently verified native S0 release.
test "${hash%% *}" = 2a674fdf0d29c0f85779ce05a9d09c0e8cfffe8f098b50ec0604f5ade0f14780
# Commit to the exact input, then to the 117-byte declarations and
# delimiter, then to the two independent S0 groups (2560 and 2574 bytes).
check_stream() {
    "$derive" replay-stream "$1" > "$work/stream"
    printf 'makoto-stream-replay/1 6 sha256:%s\n' "$2" | cmp - "$work/stream"
}
check_stream "$work/input" b6ac3f02d2d9fb4dbbaffb2d1be828e55ca6cc3f95c7e6b48bf896b9a2177f44
{ cat "$work/input"; echo '// replay'; } > "$work/comment"
"$derive" inventory-full "$work/comment" | cmp - "$work/out"
check_stream "$work/comment" f57d670751c7c193ee1b6e9648e3fa8fa10f65d48618c84b80582669f34306a5
# Both inputs and both digests came from independent, unselected Ukehi
# exports. Matching the digest for a false statement must not enable a
# build. The two success cases must compile the bytes that were checked.
printf 'makoto-inventory-stream/1 6 sha256:%s\n' b6ac3f02d2d9fb4dbbaffb2d1be828e55ca6cc3f95c7e6b48bf896b9a2177f44 > "$work/pin"
printf 'makoto-inventory-stream/1 6 sha256:%s\n' 0dd3f457ab24b2b1d2d7ad96dbdc3eeaa33bc343277f8f1c718c5a2d85d3749c > "$work/false.pin"
sed 's/decreases 2 \* limit - i/decreases 2 * i/' "$work/input" > "$work/false"
sed 's@/1 6 @/1 7 @' "$work/pin" > "$work/count"
sed 's@/1 6 @/1 06 @' "$work/pin" > "$work/zero"
sed 's@/1 @/2 @' "$work/pin" > "$work/version"
sed 's/:b6/:a6/' "$work/pin" > "$work/digest"
cat "$work/pin" "$work/pin" > "$work/twice"
: > "$work/blank"
"$derive" verify-stream-v1 "$work/input" "$work/pin" > "$work/out"
sed 's/inventory-stream/stream-replay/' "$work/pin" | cmp - "$work/out"
reject_stream() {
    expected=$1
    shift
    code=0
    "$derive" verify-stream-v1 "$@" > "$work/out" 2> "$work/log" || code=$?
    [ "$code" = "$expected" ] && [ ! -s "$work/out" ] || exit 1
}
reject_stream 2 "$work/input"
reject_stream 2 "$work/input" "$work/pin" --other
reject_stream 2 "$work/input" "$work/pin" --build extra
for pin in count zero version digest twice blank missing; do
    reject_stream 1 "$work/input" "$work/$pin" --build
done
reject_stream 1 "$work/comment" "$work/pin" --build-checked
for action in --build --build-checked; do
    reject_stream 1 "$work/false" "$work/false.pin" "$action"
    grep -F 'Cannot establish main::lanes#' "$work/log" > /dev/null
    "$derive" verify-stream-v1 "$work/input" "$work/pin" "$action" > "$work/program.c"
    "${CC:-cc}" -std=c11 -Werror=return-type "$work/program.c" -o "$work/program"
    "$work/program"
done
echo 'Pinned stream verification and both builds passed. Rebound false source and 11 other invalid inputs were refused.'
# Compare the locked resolver with the same two independent inventories.
# Manifest edits leave the frame identical but must invalidate the lock.
if [ "$#" = 2 ]; then
    driver=$2
    root=$work/fixture
    mkdir -p "$root/src"
    cat > "$root/Kamotsu.toml" <<'TOML'
[package]
name = "product"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
TOML
    cp "$work/input" "$root/src/main.mkt"
    "$driver" freeze "$root" "$work/source.lock"
    "$driver" locked "$root" "$work/source.lock" > "$work/frame"
    cmp "$work/frame" "$work/input"
    "$derive" verify-locked-v1 "$root" "$work/source.lock" "$work/pin" > "$work/out"
    sed 's/inventory-stream/stream-replay/' "$work/pin" | cmp - "$work/out"
    reject_locked() {
        expected=$1
        shift
        code=0
        "$derive" verify-locked-v1 "$@" > "$work/out" 2> "$work/log" || code=$?
        test "$code" = "$expected" && test ! -s "$work/out" || exit 1
    }
    reject_locked 2 "$root" "$work/source.lock"
    reject_locked 2 "$root" "$work/source.lock" "$work/pin" --other
    reject_locked 2 "$root" "$work/source.lock" "$work/pin" --build extra
    reject_locked 1 "$root" "$work/blank" "$work/pin" --build
    reject_locked 1 "$root" "$work/missing" "$work/pin" --build
    reject_locked 1 "$root" "$work/source.lock" "$work/blank" --build
    reject_locked 1 "$root" "$work/source.lock" "$work/false.pin" --build
    cat "$work/source.lock" "$work/source.lock" > "$work/extra.lock"
    reject_locked 1 "$root" "$work/extra.lock" "$work/pin" --build
    for action in --build --build-checked; do
        "$derive" verify-locked-v1 "$root" "$work/source.lock" "$work/pin" "$action" > "$work/locked.c"
        "$derive" verify-stream-v1 "$work/frame" "$work/pin" "$action" > "$work/stream.c"
        cmp "$work/stream.c" "$work/locked.c"
    done
    printf '\n' >> "$root/Kamotsu.toml"
    "$driver" source "$root" > "$work/frame"
    cmp "$work/frame" "$work/input"
    reject_locked 1 "$root" "$work/source.lock" "$work/pin" --build
    "$driver" freeze "$root" "$work/new.lock"
    "$derive" verify-locked-v1 "$root" "$work/new.lock" "$work/pin" > "$work/out"
    cp "$work/comment" "$root/src/main.mkt"
    "$driver" freeze "$root" "$work/comment.lock"
    reject_locked 1 "$root" "$work/comment.lock" "$work/pin" --build-checked
    cp "$work/false" "$root/src/main.mkt"
    "$driver" freeze "$root" "$work/false.lock"
    for action in --build --build-checked; do
        reject_locked 1 "$root" "$work/new.lock" "$work/false.pin" "$action"
        reject_locked 1 "$root" "$work/false.lock" "$work/false.pin" "$action"
        grep -F 'Cannot establish main::lanes#' "$work/log" > /dev/null
    done
    echo 'Locked verification reproduced both builds and refused 14 invalid requests.'
fi
echo 'fn main() {}' > "$work/empty"
for name in missing empty; do
    rc=0
    "$derive" replay-stream "$work/$name" > "$work/stream" 2> "$work/log" || rc=$?
    test "$rc" = 1
    test ! -s "$work/stream"
done
rc=0
"$derive" replay-stream "$work/input" extra > "$work/stream" 2> "$work/log" || rc=$?
test "$rc" = 2
test ! -s "$work/stream"
refuse() {
    sed "$1" "$work/input" > "$work/bad"
    if cmp -s "$work/input" "$work/bad"; then exit 1; fi
    for mode in inventory-full replay-stream; do
        rc=0
        "$derive" "$mode" "$work/bad" > "$work/out" 2> "$work/log" || rc=$?
        test "$rc" = 1
        test ! -s "$work/out"
        grep -F "$2" "$work/log" > /dev/null
    done
}
refuse 's/decreases 2 \* limit - i/decreases 2 * i/' 'Cannot establish main::lanes#'
refuse 's/decreases width \* 128 - i/decreases width * 127 - i/' 'Cannot establish main::blocks#'
refuse 's/decreases 2 \* limit/decreases true * limit/' 'Cannot translate body main::lanes'
refuse 's/decreases width \* 128/decreases width * false/' 'Cannot translate body main::blocks'
refuse 's/decreases 2 \* limit/decreases 2 * * limit/' 'Cannot translate body main::lanes'
echo 'Six product measure statements matched. Two false measures and three malformed measures were refused.'
