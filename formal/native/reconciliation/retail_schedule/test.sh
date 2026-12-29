#!/bin/sh
# Compare the retail prediction with the independent schedule and branch controls.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/retail_schedule
else
    bin=$(CDPATH="" cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64
    else shasum -a 256 "$1" | cut -c1-64
    fi
}

if [ -n "${RETAIL_ARCHIVES:-}" ]; then RETAIL_ARCHIVES=$(CDPATH="" cd -- "$RETAIL_ARCHIVES" && pwd); fi
cd "$dir"
reject() {
    reason=$1
    shift
    if "$bin" "$@" >out 2>err; then exit 1; fi
    test ! -s out
    test "$(cat err)" = "$reason"
}

fixtures=$here/fixtures
gzip -dc "$fixtures/control.gz" >control
test "$(digest control)" = ff08aa0c430de476bad31ffd23f3c5273507cdc7f5f2c0c4d124f1d8bdd72e19
reject 'different measured chain' audit control
reject 'different measured chain' --image control
ln -s control link
reject 'invalid chain image' --image link
reject 'invalid chain image' --image .
printf x >short
reject 'truncated chain' audit short
reject 'different retail input' inputs short
"$bin" fixture control >report
cmp "$fixtures/report.json" report
"$bin" fixture-report control >pretty
jq -S . report | cmp - pretty
"$bin" prefixes "$fixtures/checkpoints.json" >ledgers
jq -jc '.prefixes' report | cmp - ledgers
jq 'del(.[1])' "$fixtures/checkpoints.json" >short
reject '' prefixes short
jq '.[0][1]=-1' "$fixtures/checkpoints.json" >bad
reject '' prefixes bad
"$bin" seed >columns
test "$(digest columns)" = 36713d12c87d53b1fb4897f1e36931655ea88c8d7619697fc6f207623d0f2b13
"$bin" inputs columns >prefixes
printf '\002' | dd of=columns bs=1 seek=0 conv=notrunc 2>/dev/null
reject 'different retail input' inputs columns
rm columns

# Check exact little-endian addresses, both scalar paths, 32 vector
# iterations per group and order sensitivity, even at equal lengths.
printf '\000' >suffix
"$bin" batch 257 suffix >pcs
test "$(digest pcs)" = e9118f3263430c64fdf371af5171b172fff81f83bd92f10b3ed05c535fa43433
dd if=pcs of=pair bs=4 skip=1 count=2 2>/dev/null
printf '\324\111\004\000\330\111\004\000' >expected
cmp expected pair
printf '\001\000' >suffix
"$bin" batch 514 suffix >pcs
test "$(digest pcs)" = da220f148c46c01ece4a2111577e37cbcce27175c70283c0f4faf84ea04e3987
"$bin" batch 258 suffix >pcs
test "$(digest pcs)" = 11ddeaa06ac357dcd56fc3075fd951fbd14b3c0adbe51ae6c35ddade4110e469
printf '\000\001' >suffix
"$bin" batch 258 suffix >pcs
test "$(digest pcs)" = dd888eaf8f2c2ea690d138295b8712a4ca8dacc413908e5a400fca1a1cfad9fd
dd if=/dev/zero bs=255 count=1 2>/dev/null | tr '\000' '\001' >suffix
"$bin" batch 65535 suffix >pcs
test "$(digest pcs)" = d52d1691717144df6702ec1dfdb7be623904e5fd4c6e63ab69dff45c2822ef2c
: >suffix
reject 'unexpected group layout' batch 256 suffix
printf '\000\000\000\000\000' >suffix
reject 'unexpected group layout' batch 5 suffix
printf '\002' >suffix
reject 'unknown kind' batch 257 suffix
printf '\000\000' >suffix
reject 'unexpected group layout' batch 257 suffix
printf '\000' >suffix
reject 'unexpected group layout' batch 65537 suffix

flip() {
    pos=$(($1+4*$2))
    byte=$(od -An -tu1 -j "$pos" -N 1 "$image")
    changed=$((byte ^ (1 << $3)))
    cp "$image" edit
    printf '%b' "$(printf '\\0%03o' "$changed")" | dd of=edit bs=1 seek="$pos" conv=notrunc 2>/dev/null
    reject "$(printf 'wrong control word at 0x%x' "$pos")" branches edit
}
controls() {
    image=$1
    "$bin" branches "$image" >calls
    test "$(od -An -tu1 calls | xargs)" = '19 33 47 62 77 93 109 124 139 155 171 187 203 219 235 251'
    flip 0x3628 6 0
    flip 0x3080 25 0
    flip 0x1098c 71 0
    flip 0x449d0 269 5
    flip 0x449d0 367 5
    flip 0x449d0 411 0
    flip 0x4527c 955 0
    flip 0x4527c 1024 0
    flip 0x4527c 1522 5
    cp "$image" edit
    pos=$((0x449d0+4*114))
    printf '\000\000\000\024' | dd of=edit bs=1 seek="$pos" conv=notrunc 2>/dev/null
    reject "$(printf 'wrong control word at 0x%x' "$pos")" branches edit
    reject 'different measured chain' audit edit
}
controls control

# A retained report must agree on every field except the image identity.
# An explicit archive root requires the primary. Check a rebuild if present.
if [ -n "${RETAIL_ARCHIVES:-}" ]; then
    for name in niuepay-vector niuepay-vector-rebuild; do
        image=$RETAIL_ARCHIVES/$name/chain/measure
        if [ "$name" = niuepay-vector-rebuild ] && [ ! -f "$image" ]; then continue; fi
        "$bin" audit "$image" >report
        pin=$(digest "$image")
        if [ "$name" = niuepay-vector-rebuild ]; then
            test "$pin" = 217c1092f895f54c8d8ff79fd05fb857100483fa3fef1d2b1d623051bcd3a0e7
        else
            test "$pin" = a53af1f7dcca9294ccf170d4cde4f04846d297b90104b02cc95ebbcde16d3a4f
        fi
        sed "s/ff08aa0c430de476bad31ffd23f3c5273507cdc7f5f2c0c4d124f1d8bdd72e19/$pin/" "$fixtures/report.json" >expected
        tr -d '\n' <expected >compact
        cmp compact report
        "$bin" --image "$image" >pretty
        jq -S . report | cmp - pretty
        controls "$image"
    done
fi
echo 'Checked 116 control sites, 33 segments, 20,069,979 offsets and 17 seeded prefixes.'
