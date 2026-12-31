#!/bin/sh
# Exercise independent source and statement pins on the actual library
# kit. Read the kit only after its separate Makoto checker accepts it.
set -eu
export LC_ALL=C
if [ "$#" -lt 2 ] || [ "$#" -gt 3 ]; then
    echo "usage: $0 VERIFY_LIBRARIES EXTRACTED_KIT [legacy|modern|filesystem|entropy|locale|digest|kdf|quarter|addresses|rounds|windows|cells|digits|search|radix|limb|octets|hex|profiles|encoding|versions|urls|uuids|cbor|headers|buffers|pasta|statements|segments|paired|aggregates|tags|sizes|http|open|partial|linked|limits|projections|scopes|arrays]" >&2
    exit 2
fi
verify=$1
kit=$2
suite=${3:-all}
case "$suite" in legacy|modern|filesystem|entropy|locale|digest|kdf|quarter|addresses|rounds|windows|cells|digits|search|radix|limb|octets|hex|profiles|encoding|versions|urls|uuids|cbor|headers|buffers|pasta|statements|segments|paired|aggregates|tags|sizes|http|open|partial|linked|limits|projections|scopes|arrays|all) ;; *) exit 2 ;; esac
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
BIN=${BIN:-$here/../target/toolchain}
export BIN
derive=$BIN/makoto-derive
driver=$BIN/makoto-package
pins=$here/source-pinned
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-port-replay.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
"$verify" "$kit"
total=0
roots=0
# Use the just-verified bundle. Keep its source, ID and statement
# digests intact while crossing the first two new procedure numbers.
check_methods() {
    receipts=$bundle/source.proof
    for method in "$@"; do
        grep -q "\"method\":$method}\$" "$receipts"
    done
    sed "s/\"method\":$1}/\"method\":$2}/" "$receipts" > "$work/crossed"
    rc=0
    "$derive" "$cmd" "$pkg" "$pin" "$work/crossed" --build > "$work/failed" 2> "$work/err" || rc=$?
    [ "$rc" = 1 ] && [ ! -s "$work/failed" ] || exit 1
    echo "$name rejected an altered method before emitting C."
}
exercise() {
    name=$1
    pin=$2
    cmd=$3
    pkg=$kit/libraries/$name
    if [ "$name" = locale ]; then pkg=$kit/locale; fi
    bundle=$work/$name
    lock=$kit/locks/$name
    IFS=' ' read -r _ _ src _ < "$pin"
    printf 'makoto-seed/1 %s\n' "$src" | cmp - "$lock"
    sh "$here/source-release.sh" build "$pkg" "$pin" "$bundle" --library --selections
    sh "$here/source-release.sh" verify "$pkg" "$pin" "$bundle" --library --selections
    "$derive" "$cmd" "$pkg" "$pin" "$bundle/source.proof" --build-checked > "$work/checked.c"
    "$driver" build-checked-locked "$pkg" "$lock" > "$work/locked.c"
    cmp "$work/checked.c" "$work/locked.c"
    size=$(wc -l < "$bundle/source.proof")
    total=$((total + size))
    roots=$((roots + 1))
    printf '%s verified %d statements in both modes\n' "$name" "$size"
}
if [ "$suite" = projections ] || [ "$suite" = open ] || [ "$suite" = limits ] || [ "$suite" = scopes ] || [ "$suite" = arrays ] || [ "$suite" = linked ] || [ "$suite" = partial ] || [ "$suite" = all ]; then
    incomplete=""
    if [ "$suite" = open ] || [ "$suite" = all ]; then incomplete="sha1 sm3 http num_bigint"; fi
    if [ "$suite" = partial ] || [ "$suite" = all ]; then incomplete="$incomplete sha1-v16 httparse-v16 memchr-v16 bech32-v18"; fi
    if [ "$suite" = linked ] || [ "$suite" = all ]; then incomplete="$incomplete hmac-v17 soranet_pq-v6"; fi
    if [ "$suite" = arrays ] || [ "$suite" = all ]; then
        incomplete="$incomplete chacha20-v19 sm4-v19 pbkdf2-v19 hkdf-v19 polyval-v20 ghash-v20"
    fi
    if [ "$suite" = scopes ] || [ "$suite" = all ]; then
        incomplete="$incomplete iroha_sccp-v23 aes-v23 percent_encoding-v23"
    fi
    if [ "$suite" = limits ] || [ "$suite" = all ]; then
        incomplete="$incomplete itoa-v24 pbkdf2-v24 hkdf-v24"
    fi
    if [ "$suite" = projections ] || [ "$suite" = all ]; then
        incomplete="$incomplete curve25519_dalek-v26 poly1305-v27 chacha20poly1305-v27"
    fi
    for entry in $incomplete; do
        name=${entry%-v*}
        case "$entry" in
            http) version=14 ;;
            num_bigint) version=15 ;;
            *-v16) version=16 ;;
            *-v17) version=17 ;;
            *-v18) version=18 ;;
            *-v19) version=19 ;;
            *-v20) version=20 ;;
            *-v23) version=23 ;;
            *-v24) version=24 ;;
            *-v26) version=26 ;;
            *-v27) version=27 ;;
            soranet_pq-v6) version=6 ;;
            *) version=13 ;;
        esac
        render=source-archive-v$version
        issue=issue-selections-v$version
        if [ "$entry" = soranet_pq-v6 ]; then
            render=source-model-v$version
            issue=issue-model-selections-v$version
        fi
        pin=$pins/ports/$entry.pin
        pkg=$kit/libraries/$name
        rc=0
        "$derive" "$render" "$pkg" "$pin" > "$work/report" || rc=$?
        [ "$rc" = 3 ]
        grep '^open ' "$work/report" | cmp - "$pins/ports/$entry.open"
        rc=0
        "$derive" "$issue" "$pkg" "$pin" > "$work/partial" || rc=$?
        [ "$rc" = 1 ] && [ ! -s "$work/partial" ] || exit 1
        echo "$entry retained its exact open obligation list and emitted no receipts."
    done
fi
if [ "$suite" = legacy ] || [ "$suite" = all ]; then
    for name in adler2 aead arrayvec base64 byteorder bytes crc32fast ctr ed25519 \
        keccak sha2 sha3 simdutf8 subtle unicode_ident; do
        exercise "$name" "$pins/ports/$name.pin" source-selections-v13
    done
    [ "$total" = 3259 ]
fi
if [ "$suite" = modern ] || [ "$suite" = all ]; then
    previous=$total
    exercise zeroize "$pins/zeroize.pin" source-model-selections-v2
    exercise norito "$pins/norito-modern.pin" source-model-selections-v1
    [ "$((total - previous))" = 2861 ]
fi
if [ "$suite" = entropy ] || [ "$suite" = all ]; then
    previous=$total
    exercise getrandom "$pins/getrandom.pin" source-model-selections-v4
    [ "$((total - previous))" = 100 ]
fi
if [ "$suite" = locale ] || [ "$suite" = all ]; then
    previous=$total
    exercise locale "$pins/locale.pin" source-model-selections-v5
    [ "$((total - previous))" = 104 ]
fi
if [ "$suite" = tags ] || [ "$suite" = all ]; then
    previous=$total
    exercise language_tags "$pins/language_tags.pin" source-model-selections-v7
    [ "$((total - previous))" = 399 ]
fi
if [ "$suite" = sizes ] || [ "$suite" = all ]; then
    previous=$total
    exercise soranet_pq "$pins/soranet_pq.pin" source-model-selections-v8
    [ "$((total - previous))" = 535 ]
fi
if [ "$suite" = windows ] || [ "$suite" = all ]; then
    previous=$total
    exercise aes "$pins/ports/aes-v28.pin" source-selections-v28
    [ "$((total - previous))" = 297 ]
    check_methods 500 501 502 503 504 505 506 507
fi
if [ "$suite" = cells ] || [ "$suite" = all ]; then
    previous=$total
    exercise curve25519_dalek "$pins/ports/curve25519_dalek-v29.pin" source-selections-v29
    [ "$((total - previous))" = 643 ]
    check_methods 540 541
fi
if [ "$suite" = digits ] || [ "$suite" = all ]; then
    previous=$total
    exercise itoa "$pins/ports/itoa-v30.pin" source-selections-v30
    [ "$((total - previous))" = 420 ]
    check_methods 510 511 512 513 514 515 516 517 518 519 530 531 532 533 534 535 536 537 538 539
fi
if [ "$suite" = search ] || [ "$suite" = all ]; then
    previous=$total
    exercise memchr "$pins/ports/memchr-v31.pin" source-selections-v31
    [ "$((total - previous))" = 420 ]
    check_methods 550 551 552 553 554 555 556 557 558 559
fi
if [ "$suite" = radix ] || [ "$suite" = all ]; then
    previous=$total
    exercise bech32 "$pins/ports/bech32-v32.pin" source-selections-v32
    [ "$((total - previous))" = 489 ]
    check_methods 560 561 562 563 564 565 566 567 568 569
fi
if [ "$suite" = limb ] || [ "$suite" = all ]; then
    previous=$total
    exercise num_bigint "$pins/ports/num_bigint-v33.pin" source-selections-v33
    [ "$((total - previous))" = 531 ]
    check_methods 600 601 602 603 604 605 606 607 608 609
fi
if [ "$suite" = encoding ] || [ "$suite" = all ]; then
    previous=$total
    exercise percent_encoding "$pins/ports/percent_encoding-v48.pin" source-selections-v48
    [ "$((total - previous))" = 781 ]
    check_methods 763 764 765 766 760 761 762 745 744 743 742 741 740 746 747 748 736 737 738 739 732 733 734 735 704 705 706 707 708 709 700 701 702 703 698 699 694 695 696 697
fi
# Linked model 25 binds the ordinary and published statements separately.
if [ "$suite" = versions ] || [ "$suite" = all ]; then
    previous=$total
    exercise iroha_version "$pins/iroha_version-v25.pin" source-model-selections-v25
    [ "$((total - previous))" = 3170 ]
    for output in "$bundle/library.c" "$work/checked.c"; do
        "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types -DMAKOTO_TEST "$output" -o "$work/versions"
        "$work/versions"
    done
    sh "$here/source-extents-test.sh" "$derive" "$driver" "$kit" "$bundle/source.proof"
fi
if [ "$suite" = statements ] || [ "$suite" = all ]; then
    previous=$total
    exercise kaigi_zk "$pins/ports/kaigi_zk-v71.pin" source-selections-v71
    [ "$((total - previous))" = 1197 ]
    check_methods 960 961 962 963 964 965 966 967
fi
if [ "$suite" = pasta ] || [ "$suite" = all ]; then
    previous=$total
    exercise iroha_pasta "$pins/ports/iroha_pasta-v70.pin" source-selections-v70
    [ "$((total - previous))" = 947 ]
    check_methods 970 971 972 973 974 975 990 991 992 993 994 995 996 997 998 926 927 928 929 930 931 932 933 934 935 936 937 950 951 952 953 954 955 956 957 958 959
    # Exercise an unassigned method in the extended range and the first
    # method beyond the table. Both must fail before emitting C.
    for bad in 999 1224; do
        sed "s/\"method\":998}/\"method\":$bad}/" "$receipts" > "$work/crossed"
        if cmp -s "$receipts" "$work/crossed"; then exit 1; fi
        rc=0
        "$derive" "$cmd" "$pkg" "$pin" "$work/crossed" --build > "$work/failed" 2> "$work/err" || rc=$?
        [ "$rc" = 1 ] && [ ! -s "$work/failed" ] || exit 1
    done
fi
if [ "$suite" = buffers ] || [ "$suite" = all ]; then
    previous=$total
    exercise poly1305 "$pins/ports/poly1305-v65.pin" source-selections-v65
    [ "$((total - previous))" = 600 ]
    check_methods 912 913 914 915 916 917 918 919 920 921
    exercise chacha20poly1305 "$pins/ports/chacha20poly1305-v66.pin" source-selections-v66
    [ "$((total - previous))" = 1734 ]
    check_methods 922 923 924 925 912 913 914 915 916 917 918 919 920 921
fi
if [ "$suite" = headers ] || [ "$suite" = all ]; then
    previous=$total
    exercise httparse "$pins/ports/httparse-v64.pin" source-selections-v64
    [ "$((total - previous))" = 841 ]
    check_methods 890 891 882 886 887 888 889 880 881 876 877 870 871 872 873 874 875 853 854 855 850 851 852
fi
if [ "$suite" = urls ] || [ "$suite" = all ]; then
    previous=$total
    exercise url "$pins/url-v35.pin" source-model-selections-v35
    [ "$((total - previous))" = 1212 ]
    for output in "$bundle/library.c" "$work/checked.c"; do
        "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types -DMAKOTO_TEST "$output" -o "$work/urls"
        "$work/urls"
    done
    sh "$here/source-routes-test.sh" "$derive" "$driver" "$kit" "$bundle/source.proof"
fi
if [ "$suite" = uuids ] || [ "$suite" = all ]; then
    previous=$total
    exercise uuid "$pins/uuid-v39.pin" source-model-selections-v39
    [ "$((total - previous))" = 654 ]
    for output in "$bundle/library.c" "$work/checked.c"; do
        "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types -DMAKOTO_TEST "$output" -o "$work/uuids"
        "$work/uuids"
    done
    sh "$here/source-assembly-test.sh" "$derive" "$driver" "$kit" "$bundle/source.proof"
fi
if [ "$suite" = cbor ] || [ "$suite" = all ]; then
    previous=$total
    exercise ciborium "$pins/ciborium-v42.pin" source-model-selections-v42
    [ "$((total - previous))" = 724 ]
    for output in "$bundle/library.c" "$work/checked.c"; do
        "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types -DMAKOTO_TEST "$output" -o "$work/cbor"
        "$work/cbor"
    done
    sh "$here/source-addends-test.sh" "$derive" "$driver" "$kit" "$bundle/source.proof"
fi
if [ "$suite" = profiles ] || [ "$suite" = all ]; then
    previous=$total
    exercise iroha_sccp "$pins/ports/iroha_sccp-v38.pin" source-selections-v38
    [ "$((total - previous))" = 791 ]
    check_methods 692 693 690 691 680 681 682 683 684 685 686
fi
if [ "$suite" = hex ] || [ "$suite" = all ]; then
    previous=$total
    exercise hex "$pins/hex-v19.pin" source-model-selections-v19
    [ "$((total - previous))" = 255 ]
    check_methods 590 591 592 593 594 595 596 597
fi
if [ "$suite" = octets ] || [ "$suite" = all ]; then
    previous=$total
    exercise ed25519_dalek "$pins/ports/ed25519_dalek-v34.pin" source-selections-v34
    [ "$((total - previous))" = 1983 ]
    check_methods 620 621 622 623 624 625 626 627 628
    exercise x25519_dalek "$pins/ports/x25519_dalek-v34.pin" source-selections-v34
    [ "$((total - previous))" = 2680 ]
    check_methods 640 641 642
fi
if [ "$suite" = rounds ] || [ "$suite" = all ]; then
    previous=$total
    exercise sm4 "$pins/ports/sm4-v27.pin" source-selections-v27
    [ "$((total - previous))" = 284 ]
    check_methods 380 381 382 383 384 385 386 387 388
fi
if [ "$suite" = addresses ] || [ "$suite" = all ]; then
    previous=$total
    exercise ipaddr "$pins/ipaddr-v12.pin" source-model-selections-v12
    [ "$((total - previous))" = 673 ]
    # Field projection alone failed on the disjunctive goal before
    # the issuer selected 370. Other procedures can overlap.
    check_methods 370 360 361 362 363 364 366 367 368 369
    # A typed call abstraction can also prove these 28 projections.
    # Changing a procedure is valid if its own replay establishes the claim.
    test "$(grep -c '"method":360}$' "$bundle/source.proof")" -eq 28
    sed 's/"method":360}/"method":361}/' "$bundle/source.proof" > "$work/alternate"
    "$derive" "$cmd" "$pkg" "$pin" "$work/alternate" --build > "$work/alternate.c"
    cmp "$bundle/library.c" "$work/alternate.c"
fi
if [ "$suite" = quarter ] || [ "$suite" = all ]; then
    previous=$total
    exercise chacha20 "$pins/ports/chacha20-v26.pin" source-selections-v26
    [ "$((total - previous))" = 322 ]
    check_methods 371 372 373 374 375 376 377
fi
if [ "$suite" = kdf ] || [ "$suite" = all ]; then
    previous=$total
    exercise pbkdf2 "$pins/ports/pbkdf2-v25.pin" source-selections-v25
    [ "$((total - previous))" = 1302 ]
    check_methods 358 359
    exercise hkdf "$pins/ports/hkdf-v25.pin" source-selections-v25
    [ "$((total - previous))" = 3119 ]
    check_methods 356 357
fi
if [ "$suite" = paired ] || [ "$suite" = all ]; then
    previous=$total
    exercise hmac "$pins/ports/hmac-v24.pin" source-selections-v24
    [ "$((total - previous))" = 1259 ]
    check_methods 332 333 334 335 336 337
fi
if [ "$suite" = aggregates ] || [ "$suite" = all ]; then
    previous=$total
    exercise polyval "$pins/ports/polyval-v23.pin" source-selections-v23
    exercise ghash "$pins/ports/ghash-v23.pin" source-selections-v23
    [ "$((total - previous))" = 408 ]
    sh "$here/source-aggregate-release-test.sh" "$derive" "$driver" "$kit"
fi
if [ "$suite" = segments ] || [ "$suite" = all ]; then
    previous=$total
    exercise sm3 "$pins/ports/sm3-v19.pin" source-selections-v19
    [ "$((total - previous))" = 345 ]
fi
if [ "$suite" = digest ] || [ "$suite" = all ]; then
    previous=$total
    exercise sha1 "$pins/ports/sha1-v17.pin" source-selections-v17
    [ "$((total - previous))" = 290 ]
fi
if [ "$suite" = http ] || [ "$suite" = all ]; then
    previous=$total
    exercise http "$pins/ports/http-v15.pin" source-selections-v15
    [ "$((total - previous))" = 189 ]
fi
if [ "$suite" = filesystem ] || [ "$suite" = all ]; then
    previous=$total
    exercise tempfile "$pins/tempfile.pin" source-model-selections-v3
    [ "$((total - previous))" = 136 ]
fi
if [ "$suite" = all ]; then
    [ "$roots" -eq 53 ]
    [ "$total" -eq 32069 ]
fi
printf 'Replayed %d statements for complete library roots.\n' "$total"
