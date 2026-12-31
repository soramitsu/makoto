#!/bin/sh
# Stage current libraries from local Git objects. With --ports, also
# validate the checkout's development patches in a private copy before
# applying them to the verified trees. Never edit the Git clones.
set -eu
export LC_ALL=C
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
repo=${SOURCE_ROOT:-$(CDPATH='' cd "$here/../.." && pwd -P)}
pkg=${BIN:-"$repo/target/toolchain"}/makoto-package
clones=$(CDPATH='' cd "$1" && pwd -P)
out=$2
mode=${3:-current}
locale=${4:-external}
edition=${5:-original}
case $mode in current|--ports) ;; *) exit 2 ;; esac
case $locale in external|--local-locale) ;; *) exit 2 ;; esac
case $edition in original|--local-x25519) ;; *) exit 2 ;; esac
[ "$#" -le 5 ] || exit 2
mkdir "$out"
out=$(CDPATH='' cd "$out" && pwd -P)
libs=$out/makoto/libraries
std=$out/makoto/std
mkdir -p "$libs" "$std" "$out/locks"
"$pkg" source-pins "$repo/libraries/sources.toml" > "$out/pins"
[ "$(wc -l < "$out/pins")" -eq 76 ]
while read -r name revision digest; do
    git -C "$clones/$name" archive --format=tar "$revision" > "$out/tree.tar"
    mkdir "$libs/$name"
    tar -xf "$out/tree.tar" -C "$libs/$name"
    "$pkg" verify-tree "$libs/$name" "$digest" > /dev/null
done < "$out/pins"
rm "$out/tree.tar"
if [ "$mode" = --ports ]; then
    patches=$out/patches
    mkdir "$patches"
    cp "$repo/libraries/patches/ports.toml" "$repo/libraries/patches/"*-port.patch "$patches/"
    "$pkg" port-pins "$repo/libraries/sources.toml" "$patches" > "$out/ports"
    [ "$(wc -l < "$out/ports")" -eq 34 ]
    while read -r name revision digest; do
        grep -q "^$name $revision " "$out/pins"
        short=$(printf '%.8s' "$revision")
        patch -s -N -F0 -p1 -d "$libs/$name" < "$patches/$name-$short-port.patch"
    done < "$out/ports"
    echo 'Verified and applied 34 development patches.'
fi
# Use the same local inputs as the separate export baseline. Include
# the nested padding package in its original repository position.
while read -r origin name tree _; do
    case "$name" in ''|*[!a-zA-Z_0-9]*) exit 1 ;; esac
    case "$origin" in
        export) [ -d "$libs/$name" ] && [ "$tree" = - ] || exit 1
                continue ;;
        local) from=$repo/libraries/$name; to=$libs/$name ;;
        std) from=$repo/std/$name; to=$std/$name ;;
        *) exit 1 ;;
    esac
    for item in "$from" "$from/Kamotsu.toml" "$from/src"; do
        [ ! -L "$item" ] || exit 1
    done
    mkdir "$to"
    cp "$from/Kamotsu.toml" "$to/"
    cp -R "$from/src" "$to/"
    "$pkg" verify-tree "$to" "$tree" > /dev/null
done < "$here/library-locks.tsv"
layout=$libs/kasumi_client/layout
mkdir "$layout"
cp -R "$repo/libraries/kasumi_client/layout/aa_kc_pad" "$layout/"
"$pkg" verify-tree "$layout/aa_kc_pad" 1cbb02b81fbeaa9d2b55327173ce8be492fd86e50b8a102ec1dc9fa4d805fbc5 > /dev/null

# Check the original, unresolvable path first, even when the caller
# explicitly asks for the alternative package. Give the local Makoto
# implementation its own manifest, location and reviewed closure locks.
if [ "$locale" = --local-locale ]; then
    app=$libs/serde_urlencoded
    code=0
    "$pkg" lock "$app" > "$out/unavailable" 2> "$out/refusal.log" || code=$?
    [ "$code" = 1 ] && [ ! -s "$out/unavailable" ] || exit 1
    alt=$out/makoto/locale
    for item in "$here/locale" "$here/locale/src" "$here/locale/Kamotsu.toml"; do
        [ ! -L "$item" ] || exit 1
    done
    mkdir "$alt"
    cp -R "$here/locale/src" "$here/locale/Kamotsu.toml" "$alt/"
    "$pkg" verify-tree "$alt" e8118614b125835540ac552b767df9e4aecf34ac692922caafee8540abf8cd36 > /dev/null
    cp "$app/Kamotsu.toml" "$out/original-serde.toml"
    sed -e 's/name = "serde_urlencoded"/name = "niue_locale"/' -e '/^\[dependencies\]/,$d' "$out/original-serde.toml" > "$alt/Kamotsu.toml"
    printf '[library]\nmodules = ["locale"]\n' >> "$alt/Kamotsu.toml"
    sed 's|\.\./\.\./\.\./niue-payments/niue-makoto/locale|../../locale|' "$out/original-serde.toml" > "$app/Kamotsu.toml"
    printf 'makoto-seed/1 sha256:%s\n' dd6eac36eaa80700910305b601447d6afde7a93a7eaf1932652394f94d5a3c41 > "$out/locale.pin"
    "$pkg" locked "$alt" "$out/locale.pin" > "$out/locale.input"
    "$pkg" source "$alt" > "$out/resolved"
    cmp "$out/locale.input" "$out/resolved"
fi

# The pinned X25519 client declares language 0.1 but now imports a 0.2
# library. Keep both original refusals visible. The optional fixture
# changes only the toolchain declaration in this private export.
if [ "$edition" = --local-x25519 ]; then
    client=$libs/x25519_dalek
    "$pkg" verify-tree "$client" d9d572f8021ac0bec26c6b8f01f838928ebf75a08597fa4d8b2ae9836c5f8098 > /dev/null
    for name in x25519_dalek iroha_p2p; do
        code=0
        "$pkg" lock "$libs/$name" > "$out/$name.unavailable" 2> "$out/$name.refusal" || code=$?
        [ "$code" = 1 ] && [ ! -s "$out/$name.unavailable" ] || exit 1
    done
    cp "$client/Kamotsu.toml" "$out/original-x25519.toml"
    sed 's/^makoto = "0\.1\.0"$/makoto = "0.2.0"/' "$out/original-x25519.toml" > "$client/Kamotsu.toml"
    "$pkg" verify-tree "$client" 02750d03cce39403230d51d75136f94d57a1a8ce020dc2c4a7766a33a0755cfc > /dev/null
    echo 'Rejected both original X25519 edges and staged the local 0.2 manifest.'
fi

count=0
for dir in "$libs"/* "$std"/*; do
    name=${dir##*/}
    pin=$out/locks/$name
    if [ "$name" = serde_urlencoded ] && [ "$locale" = external ]; then
        code=0
        "$pkg" lock "$dir" > "$out/unavailable" 2> "$out/refusal.log" || code=$?
        [ "$code" = 1 ] && [ ! -s "$out/unavailable" ] || exit 1
        continue
    fi
    "$pkg" freeze "$dir" "$pin"
    "$pkg" locked "$dir" "$pin" > "$out/locked"
    "$pkg" source "$dir" > "$out/resolved"
    cmp "$out/locked" "$out/resolved"
    printf '%s\t%s\n' "$name" "$(cat "$pin")" >> "$out/resolved.tsv"
    count=$((count+1))
done
if [ "$edition" = --local-x25519 ]; then
    peer=4cc461290e47e2888149eae914b1302adc71537dd8e59621e07157b7f89dc771
    if [ "$mode" = --ports ]; then
        peer=34d7a71c6b2e8781e4f8c067d07388bbd8af2af8feb3cac6ef904ac13795cc4a
    fi
    [ "$(cat "$out/locks/x25519_dalek")" = "makoto-seed/1 sha256:a7d38319529e59306117b240a508e7f3a4df21fcc9c9740bd067020fa745d0b0" ]
    [ "$(cat "$out/locks/iroha_p2p")" = "makoto-seed/1 sha256:$peer" ]
fi
if [ "$locale" = --local-locale ]; then
    [ "$count" = 113 ]
    grep -qx 'makoto-seed/1 sha256:7aa36541776ab6ee1ab175e75c68bbb572b9f3be67f90a84cb80ebc482558fb6' "$out/locks/serde_urlencoded"
    echo 'Verified 76 current Git trees and 113 source closures using the local Makoto locale port.'
    exit 0
fi
[ "$count" = 112 ]
echo 'Verified 76 current Git trees and 112 source closures. The external locale dependency remains unavailable.'
