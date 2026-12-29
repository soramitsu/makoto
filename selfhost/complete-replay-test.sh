#!/bin/sh
# Replay a frozen S0 release through the public Makoto CLI. Its source
# exercises module framing, a word slice, guarded bodies and four examples.
# S0 built this release with --native-proofs --unreviewed, then verified
# the artifact and all witnesses. The locked rebuild reproduced each byte.
# This test reads the compressed artifact as data and never runs it.
set -eu
derive=${1:?expected path to makoto-derive}
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
fixture=$here/maintainer/complete-replay
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-complete-replay.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
export LC_ALL=C

digest() {
    { printf 'makoto.%s.v1\000' "$1"; cat "$2"; } > "$work/tagged"
    if command -v sha256sum >/dev/null 2>&1; then
        sum=$(sha256sum < "$work/tagged")
    else
        sum=$(shasum -a 256 < "$work/tagged")
    fi
    printf '%s' "${sum%% *}"
}

ofuda=$fixture/release.ofuda
pin=d61e85f6fc11764942bc83440f9dcbd68194d022900e07de67b14b6e5f91c565
pkg=$work/package
artifact=$work/artifact
evidence=$work/evidence
cp -R "$fixture/package" "$pkg"
gzip -dc "$fixture/artifact.gz" > "$artifact"
mkdir "$evidence"
while IFS= read -r line; do
    printf '%s' "$line" > "$work/object"
    key=$(digest evidence "$work/object")
    mv "$work/object" "$evidence/$key"
done < "$fixture/receipts"

check() {
    expected=$1
    rc=0
    "$derive" "${5:-replay-complete-v1}" "$2" "$3" "$artifact" "$evidence" "$pkg" \
        > "$work/out" 2> "$work/err" || rc=$?
    if [ "$rc" != "$expected" ]; then
        echo "$4 returned $rc, expected $expected" >&2
        cat "$work/err" >&2
        exit 1
    fi
    if [ "$expected" = 0 ]; then
        [ ! -s "$work/err" ]
        grep -q '^12 direct witnesses replayed ' "$work/out"
        if [ "${5:-}" = replay-complete-v26 ] || [ "${5:-}" = replay-complete-v25 ] || [ "${5:-}" = replay-complete-v24 ] || [ "${5:-}" = replay-complete-v23 ] || [ "${5:-}" = replay-complete-v22 ] || [ "${5:-}" = replay-complete-v21 ] || [ "${5:-}" = replay-complete-v20 ] || [ "${5:-}" = replay-complete-v19 ] || [ "${5:-}" = replay-complete-v18 ]; then
            if [ "${5:-}" = replay-complete-v26 ]; then
                grep -Fq ' 0 focused matrix witnesses replayed with makoto-focused-data/3 and makoto-computed-data/2.' "$work/out"
                grep -Fq ' 0 focused singleton witnesses replayed with makoto-context-data/2, makoto-focused-slices/1 and makoto-focused-data/3.' "$work/out"
            elif [ "${5:-}" = replay-complete-v25 ] || [ "${5:-}" = replay-complete-v24 ] || [ "${5:-}" = replay-complete-v23 ]; then
                grep -Fq ' 0 focused matrix witnesses replayed with makoto-focused-data/2 and makoto-computed-data/2.' "$work/out"
                grep -Fq ' 0 focused singleton witnesses replayed with makoto-context-data/2, makoto-focused-slices/1 and makoto-focused-data/2.' "$work/out"
            fi
            if [ "${5:-}" = replay-complete-v26 ] || [ "${5:-}" = replay-complete-v25 ] || [ "${5:-}" = replay-complete-v24 ] || [ "${5:-}" = replay-complete-v23 ] || [ "${5:-}" = replay-complete-v22 ]; then
                grep -Fq ' 0 quotient witnesses replayed with makoto-observed-division/2.' "$work/out"
                grep -Fq ' 0 abstract witnesses replayed with makoto-observed-data/4.' "$work/out"
                grep -Fq ' 0 control witnesses replayed with makoto-control-components/3.' "$work/out"
            elif [ "${5:-}" = replay-complete-v21 ]; then
                grep -Fq ' 0 abstract witnesses replayed with makoto-observed-data/4.' "$work/out"
                grep -Fq ' 0 control witnesses replayed with makoto-control-components/3.' "$work/out"
            elif [ "${5:-}" = replay-complete-v20 ]; then
                grep -Fq ' 0 control witnesses replayed with makoto-control-components/3.' "$work/out"
            elif [ "${5:-}" = replay-complete-v19 ]; then
                grep -Fq ' 0 control witnesses replayed with makoto-control-components/2.' "$work/out"
            else
                grep -Fq ' 0 control witnesses replayed with makoto-control-components/1.' "$work/out"
            fi
            grep -Fq ' 0 tree witnesses replayed with makoto-tree-intro/7.' "$work/out"
            if [ "${5:-}" = replay-complete-v26 ] || [ "${5:-}" = replay-complete-v25 ] || [ "${5:-}" = replay-complete-v24 ]; then
                grep -Fq ' 0 component witnesses replayed with makoto-class-components/5.' "$work/out"
            else
                grep -Fq ' 0 component witnesses replayed with makoto-class-components/4.' "$work/out"
            fi
            if [ "${5:-}" = replay-complete-v26 ] || [ "${5:-}" = replay-complete-v25 ]; then
                grep -Fq ' 0 split class witnesses replayed with makoto-class-splits/5.' "$work/out"
            else
                grep -Fq ' 0 split class witnesses replayed with makoto-class-splits/4.' "$work/out"
            fi
            grep -Fq ' 0 cases witnesses replayed with makoto-boolean-cases/11.' "$work/out"
            grep -Fq ' 0 frame witnesses replayed with makoto-scalar-frames/7.' "$work/out"
        elif [ "${5:-}" = replay-complete-v17 ]; then
            grep -Fq ' 0 component witnesses replayed with makoto-class-components/4.' "$work/out"
            grep -Fq ' 0 split class witnesses replayed with makoto-class-splits/4.' "$work/out"
            grep -Fq ' 0 cases witnesses replayed with makoto-boolean-cases/11.' "$work/out"
            grep -Fq ' 0 frame witnesses replayed with makoto-scalar-frames/7.' "$work/out"
            grep -Fq ' 0 tree witnesses replayed with makoto-tree-intro/6.' "$work/out"
        elif [ "${5:-}" = replay-complete-v16 ]; then
            grep -Fq ' 0 split class witnesses replayed with makoto-class-splits/4.' "$work/out"
            grep -Fq ' 0 cases witnesses replayed with makoto-boolean-cases/11.' "$work/out"
            grep -Fq ' 0 frame witnesses replayed with makoto-scalar-frames/7.' "$work/out"
            grep -Fq ' 0 component witnesses replayed with makoto-class-components/3.' "$work/out"
        elif [ "${5:-}" = replay-complete-v15 ]; then
            grep -Fq ' 0 split class witnesses replayed with makoto-class-splits/3.' "$work/out"
            grep -Fq ' 0 cases witnesses replayed with makoto-boolean-cases/11.' "$work/out"
            grep -Fq ' 0 frame witnesses replayed with makoto-scalar-frames/7.' "$work/out"
        elif [ "${5:-}" = replay-complete-v14 ]; then
            grep -Fq ' 0 split class witnesses replayed with makoto-class-splits/2.' "$work/out"
            grep -Fq ' 0 cases witnesses replayed with makoto-boolean-cases/11.' "$work/out"
            grep -Fq ' 0 frame witnesses replayed with makoto-scalar-frames/7.' "$work/out"
        elif [ "${5:-}" = replay-complete-v13 ]; then
            grep -Fq ' 0 cases witnesses replayed with makoto-boolean-cases/11.' "$work/out"
            grep -Fq ' 0 frame witnesses replayed with makoto-scalar-frames/6.' "$work/out"
        elif [ "${5:-}" = replay-complete-v12 ]; then
            grep -Fq ' 0 cases witnesses replayed with makoto-boolean-cases/10.' "$work/out"
            grep -Fq ' 0 frame witnesses replayed with makoto-scalar-frames/6.' "$work/out"
        elif [ "${5:-}" = replay-complete-v11 ]; then
            grep -Fq ' 0 cases witnesses replayed with makoto-boolean-cases/9.' "$work/out"
            grep -Fq ' 0 frame witnesses replayed with makoto-scalar-frames/6.' "$work/out"
        elif [ "${5:-}" = replay-complete-v10 ]; then
            grep -Fq ' 0 cases witnesses replayed with makoto-boolean-cases/8.' "$work/out"
            grep -Fq ' 0 frame witnesses replayed with makoto-scalar-frames/5.' "$work/out"
        elif [ "${5:-}" = replay-complete-v9 ]; then
            grep -Fq ' 0 cases witnesses replayed with makoto-boolean-cases/7.' "$work/out"
            grep -Fq ' 0 frame witnesses replayed with makoto-scalar-frames/4.' "$work/out"
        fi
        if [ "${5:-}" = replay-complete-v8 ] || [ "${5:-}" = replay-complete-v9 ] || [ "${5:-}" = replay-complete-v10 ] || [ "${5:-}" = replay-complete-v11 ] || [ "${5:-}" = replay-complete-v12 ] || [ "${5:-}" = replay-complete-v13 ] || [ "${5:-}" = replay-complete-v14 ] || [ "${5:-}" = replay-complete-v15 ] || [ "${5:-}" = replay-complete-v16 ] || [ "${5:-}" = replay-complete-v17 ] || [ "${5:-}" = replay-complete-v18 ] || [ "${5:-}" = replay-complete-v19 ] || [ "${5:-}" = replay-complete-v20 ] || [ "${5:-}" = replay-complete-v26 ] || [ "${5:-}" = replay-complete-v25 ] || [ "${5:-}" = replay-complete-v24 ] || [ "${5:-}" = replay-complete-v23 ] || [ "${5:-}" = replay-complete-v22 ] || [ "${5:-}" = replay-complete-v21 ]; then
            grep -Fq ' 2 closed contextual witnesses replayed with makoto-closed-context/3.' "$work/out"
        elif [ "${5:-}" = replay-complete-v6 ] || [ "${5:-}" = replay-complete-v7 ]; then
            grep -Fq ' 2 closed contextual witnesses replayed with makoto-closed-context/2.' "$work/out"
        else
            grep -Fq ' 2 closed contextual witnesses replayed.' "$work/out"
        fi
        grep -Fq ' 0 other envelopes decoded only.' "$work/out"
        grep -Fxq '14 pinned statements regenerated from source and independently established.' "$work/out"
    else
        # A late failure must not publish partial counts.
        [ ! -s "$work/out" ]
    fi
}

[ "$(digest ofuda "$ofuda")" = "$pin" ]
check 0 "$ofuda" "$pin" original
for version in 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24 25 26; do
    check 0 "$ofuda" "$pin" "original-v$version" "replay-complete-v$version"
done
check 1 "$ofuda" "$(digest artifact "$artifact")" wrong-pin
printf x >> "$artifact"
check 1 "$ofuda" "$pin" wrong-artifact
for version in 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24 25 26; do
    check 1 "$ofuda" "$pin" "wrong-artifact-v$version" "replay-complete-v$version"
done
gzip -dc "$fixture/artifact.gz" > "$artifact"

# Repin both the member and the complete source tree. The comment
# preserves all statements. Changing the increment changes the goals,
# so the same original goal hashes and witnesses must fail.
body=$pkg/src/window.mkt
original=$fixture/package/src/window.mkt
source_pin=$(digest source "$original")
repin_source() {
    changed=$(digest source "$body")
    [ "$changed" != "$source_pin" ]
    printf '%s' "$(sed "s/$source_pin/$changed/" "$ofuda")" > "$work/member"
    printf '%s' "$(sed -n 's/.*"sources":{"files":\(\[.*\]\),"tree":.*/\1/p' "$work/member")" > "$work/files"
    [ -s "$work/files" ]
    tree=$(digest source-tree "$work/files")
    printf '%s' "$(sed "s/\"tree\":\"sha256:[0-9a-f]*\"/\"tree\":\"sha256:$tree\"/" "$work/member")" > "$work/changed"
    check "$1" "$work/changed" "$(digest ofuda "$work/changed")" "$2"
    check "$1" "$work/changed" "$(digest ofuda "$work/changed")" "$2-v6" replay-complete-v6
    check "$1" "$work/changed" "$(digest ofuda "$work/changed")" "$2-v7" replay-complete-v7
    check "$1" "$work/changed" "$(digest ofuda "$work/changed")" "$2-v8" replay-complete-v8
    check "$1" "$work/changed" "$(digest ofuda "$work/changed")" "$2-v9" replay-complete-v9
    check "$1" "$work/changed" "$(digest ofuda "$work/changed")" "$2-v10" replay-complete-v10
    check "$1" "$work/changed" "$(digest ofuda "$work/changed")" "$2-v11" replay-complete-v11
    check "$1" "$work/changed" "$(digest ofuda "$work/changed")" "$2-v12" replay-complete-v12
    check "$1" "$work/changed" "$(digest ofuda "$work/changed")" "$2-v13" replay-complete-v13
    check "$1" "$work/changed" "$(digest ofuda "$work/changed")" "$2-v14" replay-complete-v14
    check "$1" "$work/changed" "$(digest ofuda "$work/changed")" "$2-v15" replay-complete-v15
    check "$1" "$work/changed" "$(digest ofuda "$work/changed")" "$2-v16" replay-complete-v16
    check "$1" "$work/changed" "$(digest ofuda "$work/changed")" "$2-v17" replay-complete-v17
    check "$1" "$work/changed" "$(digest ofuda "$work/changed")" "$2-v18" replay-complete-v18
    check "$1" "$work/changed" "$(digest ofuda "$work/changed")" "$2-v19" replay-complete-v19
    check "$1" "$work/changed" "$(digest ofuda "$work/changed")" "$2-v20" replay-complete-v20
    check "$1" "$work/changed" "$(digest ofuda "$work/changed")" "$2-v21" replay-complete-v21
    check "$1" "$work/changed" "$(digest ofuda "$work/changed")" "$2-v22" replay-complete-v22
    check "$1" "$work/changed" "$(digest ofuda "$work/changed")" "$2-v23" replay-complete-v23
    check "$1" "$work/changed" "$(digest ofuda "$work/changed")" "$2-v24" replay-complete-v24
    check "$1" "$work/changed" "$(digest ofuda "$work/changed")" "$2-v25" replay-complete-v25
    check "$1" "$work/changed" "$(digest ofuda "$work/changed")" "$2-v26" replay-complete-v26
}
printf '\n// Equivalent body.\n' >> "$body"
check 1 "$ofuda" "$pin" wrong-source
repin_source 0 comment
sed 's/pos + 1/pos + 2/' "$original" > "$body"
repin_source 1 changed-body
cp "$original" "$body"

# Change one of 14 objects, including the two enclosing pins.
last=963bd7a089fe33f95ada0e7d845077b25213f76eff681d1426d0f83e7a67a607
id='window::@example4#d.example.2'
mv "$evidence/$last" "$work/last"
check 1 "$ofuda" "$pin" missing-receipt
check 1 "$ofuda" "$pin" missing-receipt-v6 replay-complete-v6
check 1 "$ofuda" "$pin" missing-receipt-v7 replay-complete-v7
check 1 "$ofuda" "$pin" missing-receipt-v8 replay-complete-v8
check 1 "$ofuda" "$pin" missing-receipt-v9 replay-complete-v9
check 1 "$ofuda" "$pin" missing-receipt-v10 replay-complete-v10
check 1 "$ofuda" "$pin" missing-receipt-v11 replay-complete-v11
check 1 "$ofuda" "$pin" missing-receipt-v12 replay-complete-v12
check 1 "$ofuda" "$pin" missing-receipt-v13 replay-complete-v13
check 1 "$ofuda" "$pin" missing-receipt-v14 replay-complete-v14
check 1 "$ofuda" "$pin" missing-receipt-v15 replay-complete-v15
check 1 "$ofuda" "$pin" missing-receipt-v16 replay-complete-v16
check 1 "$ofuda" "$pin" missing-receipt-v17 replay-complete-v17
check 1 "$ofuda" "$pin" missing-receipt-v18 replay-complete-v18
check 1 "$ofuda" "$pin" missing-receipt-v19 replay-complete-v19
check 1 "$ofuda" "$pin" missing-receipt-v20 replay-complete-v20
check 1 "$ofuda" "$pin" missing-receipt-v21 replay-complete-v21
check 1 "$ofuda" "$pin" missing-receipt-v22 replay-complete-v22
check 1 "$ofuda" "$pin" missing-receipt-v23 replay-complete-v23
check 1 "$ofuda" "$pin" missing-receipt-v24 replay-complete-v24
check 1 "$ofuda" "$pin" missing-receipt-v25 replay-complete-v25
check 1 "$ofuda" "$pin" missing-receipt-v26 replay-complete-v26
receipt() {
    printf '%s' "$(sed "$1" "$work/last")" > "$work/object"
    next=$(digest evidence "$work/object")
    [ "$next" != "$last" ] && [ ! -f "$evidence/$next" ]
    mv "$work/object" "$evidence/$next"
    printf '%s' "$(sed "s/$last/$next/" "$ofuda")" > "$work/changed"
    changed_pin=$(digest ofuda "$work/changed")
    [ "$changed_pin" != "$pin" ]
    # The newer profiles can establish a valid sparse witness.
    if [ "$2" != unsupported ]; then
        check 1 "$work/changed" "$changed_pin" "$2-v6" replay-complete-v6
        check 1 "$work/changed" "$changed_pin" "$2-v7" replay-complete-v7
        check 1 "$work/changed" "$changed_pin" "$2-v8" replay-complete-v8
        check 1 "$work/changed" "$changed_pin" "$2-v9" replay-complete-v9
        check 1 "$work/changed" "$changed_pin" "$2-v10" replay-complete-v10
        check 1 "$work/changed" "$changed_pin" "$2-v11" replay-complete-v11
        check 1 "$work/changed" "$changed_pin" "$2-v12" replay-complete-v12
        check 1 "$work/changed" "$changed_pin" "$2-v13" replay-complete-v13
        check 1 "$work/changed" "$changed_pin" "$2-v14" replay-complete-v14
        check 1 "$work/changed" "$changed_pin" "$2-v15" replay-complete-v15
        check 1 "$work/changed" "$changed_pin" "$2-v16" replay-complete-v16
        check 1 "$work/changed" "$changed_pin" "$2-v17" replay-complete-v17
        check 1 "$work/changed" "$changed_pin" "$2-v18" replay-complete-v18
        check 1 "$work/changed" "$changed_pin" "$2-v19" replay-complete-v19
        check 1 "$work/changed" "$changed_pin" "$2-v20" replay-complete-v20
        check 1 "$work/changed" "$changed_pin" "$2-v21" replay-complete-v21
        check 1 "$work/changed" "$changed_pin" "$2-v22" replay-complete-v22
        check 1 "$work/changed" "$changed_pin" "$2-v23" replay-complete-v23
        check 1 "$work/changed" "$changed_pin" "$2-v24" replay-complete-v24
        check 1 "$work/changed" "$changed_pin" "$2-v25" replay-complete-v25
        check 1 "$work/changed" "$changed_pin" "$2-v26" replay-complete-v26
    fi
    check 1 "$work/changed" "$changed_pin" "$2"
    rm "$evidence/$next"
}
receipt 's/}$//' truncated
receipt 's/example4/example3/' wrong-id
receipt 's/"goal":"sha256:2/"goal":"sha256:0/' wrong-goal
receipt 's/\[\[1\]\]/[[0]]/' zero-weight
grep -Fxq "Cannot replay receipt for $id" "$work/err"

# This alternate Ofuda passed independent S0 verification with its
# sparse witness. Decoding that envelope alone cannot establish replay.
receipt 's/"translation":"direct"/"translation":"sparse"/' unsupported
[ "$changed_pin" = 4d7b85c68e0e140e16840362b894e75d8dcc5b94e28995588e5f0e11c44fa929 ]
grep -Fxq "No replay rule for $id" "$work/err"
mv "$work/last" "$evidence/$last"

# Closed list ranges are nested quantifiers. Direct evidence over the
# folded truth value would give the wrong rule even with correct weights.
for serial in 3 4; do
    id="window::@example$serial#d.example.1"
    line=$(grep -F "\"id\":\"$id\"" "$fixture/receipts")
    printf '%s' "$line" > "$work/last"
    last=$(digest evidence "$work/last")
    mv "$evidence/$last" "$work/last"
    receipt 's/"translation":"contextual"/"translation":"direct"/' nested-direct
    grep -Fxq "Cannot replay receipt for $id" "$work/err"
    mv "$work/last" "$evidence/$last"
done

# A candidate proof is produced from the regenerated inventory, without
# reading any of the 14 original certificates. This alternative branch
# cancellation was separately replayed by the matching production checker.
if [ "$#" = 3 ]; then
    driver=$2
    reissue=$3
    base=sha256:1504b469996ef17da8b1b4611641ceb529a0da62621d4861e31f39dde8cfd6ee
    "$driver" source "$pkg" > "$work/input"
    "$derive" inventory-full "$work/input" > "$work/claims"
    "$reissue" produce "$base" "$work/claims" > "$work/fresh"
    "$reissue" verify "$base" "$work/claims" "$work/fresh" > "$work/count"
    [ "$(cat "$work/count")" = 14 ]
    "$reissue" coverage "$base" "$work/claims" > "$work/summary"
    grep -Fxq '14/14 witnesses generated and replayed' "$work/summary"
    mv "$evidence" "$work/original-evidence"
    # The producer has no access to the original objects by argument.
    # Rebuild the expected directory independently from the wire stream.
    "$reissue" repack "$ofuda" "$pin" "$work/claims" "$work/fresh" \
        "$artifact" "$evidence" > "$work/reissued"
    mkdir "$work/expected"
    while IFS= read -r line; do
        printf '%s' "$line" > "$work/object"
        key=$(digest evidence "$work/object")
        [ ! -f "$work/expected/$key" ]
        mv "$work/object" "$work/expected/$key"
    done < "$work/fresh"
    diff -r "$work/expected" "$evidence"
    old=c9311a8b3ce750a568f0425ffdfe1284261f056a611d4692d935bb2745027879
    new=1b8b6749810e25e10a97b018192b24e32cfe3f49ba071e914a1f273241238fe3
    printf '%s' "$(sed "s/$old/$new/" "$ofuda")" | cmp - "$work/reissued"
    check 0 "$work/reissued" 4d5549fc3196ef30629c2ab43f81b41d2564471477ba2953ab3a525631f796f1 reissued
    for version in 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24 25 26; do
        check 0 "$work/reissued" 4d5549fc3196ef30629c2ab43f81b41d2564471477ba2953ab3a525631f796f1 "reissued-v$version" "replay-complete-v$version"
    done
    reject() {
        rc=0
        "$reissue" "$@" > "$work/out" 2> "$work/err" || rc=$?
        [ "$rc" = 1 ] && [ ! -s "$work/out" ] || exit 1
    }
    for edit in '$d' '1d' '1p' '1s/advance/changed/' 's/"translation":"contextual"/"translation":"direct"/' 's/\[\[1\]\]/[[0]]/' 's/}$//'; do
        sed "$edit" "$work/fresh" > "$work/bad"
        if cmp -s "$work/fresh" "$work/bad"; then exit 1; fi
        reject verify "$base" "$work/claims" "$work/bad"
        reject repack "$ofuda" "$pin" "$work/claims" "$work/bad" "$artifact" "$work/unused"
    done
    reject repack "$ofuda" "$pin" "$work/claims" "$work/fresh" "$artifact" "$evidence"
    diff -r "$work/expected" "$evidence"
    reject repack "$ofuda" "$(digest ofuda "$work/reissued")" "$work/claims" "$work/fresh" "$artifact" "$work/unused"
    reject repack "$ofuda" "$pin" "$work/claims" "$work/fresh" "$work/input" "$work/unused"
    [ ! -e "$work/unused" ]
    reject verify "sha256:aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa" "$work/claims" "$work/fresh"
    dd if="$work/claims" bs=2000 count=1 2>/dev/null > "$work/truncated"
    reject produce "$base" "$work/truncated"
    reject verify "$base" "$work/truncated" "$work/fresh"
    printf 'x\000False\000' >> "$work/claims"
    reject produce "$base" "$work/claims"
    reject verify "$base" "$work/claims" "$work/fresh"
    rc=0
    "$reissue" coverage "$base" "$work/claims" > "$work/out" 2> "$work/err" || rc=$?
    [ "$rc" = 1 ]
    grep -Fxq '14/15 witnesses generated and replayed' "$work/out"
    grep -Fxq 'Open x' "$work/err"
    echo 'Reissued all 14 witnesses, checked their Ofuda and refused invalid streams and release inputs.'
fi
printf '%s\n' 'Replayed all 14 original S0 receipts and rejected changed, missing and unsupported evidence.'
