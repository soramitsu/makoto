#!/bin/sh
# Keep the Darwin controls available on runners where the pinned Xcode
# recipe cannot resolve. The temporary reader is only a test tool.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/image-reader.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
pkg=$tmp/package
mkdir "$pkg"
cp -R "$here/src" "$here/Kamotsu.toml" "$pkg/"
"$KAMOTSU" --message-format json --package "$pkg" plan --resolve-tools > "$tmp/plan"
status=$(jq -er 'select(.kind=="plan" and .root=="image" and .recipe.id=="cc-macos-arm64/1"
    and .proof_profile.name=="makoto-linear/4") | .native_tools.status' "$tmp/plan")
case "$status" in
    resolved)
        "$KAMOTSU" --package "$pkg" build
        reader=$pkg/target/debug/image
        ;;
    unresolved)
        jq -er '"Using a diagnostic image reader: " + .native_tools.reason' "$tmp/plan" >&2
        "$KAMOTSU" --package "$pkg" proof-coverage --report "$tmp/coverage"
        jq -e '.package=="image" and .profile=="makoto-linear/4" and .total>0 and
            .open==0 and .replayed==.total and .definition_admission_error==null and
            .unadmitted_definitions==[] and (.obligations|length)==.total and
            all(.obligations[]; .replayed==true and .open_reason==null)' "$tmp/coverage" >/dev/null
        # The check record covers imported sources as well as the local image package.
        "$KAMOTSU" --message-format json --package "$pkg" check > "$tmp/checked"
        core=$(jq -ser --slurpfile report "$tmp/coverage" '
            map(select(.kind=="check" and .package=="image" and .sources==$report[0].source_tree))
            | select(length==1) | .[0].core | select(test("^sha256:[0-9a-f]{64}$"))' "$tmp/checked")
        if ! "$MAKOTOC" emit-c "$pkg" > "$tmp/reader.c" 2> "$tmp/compiler"; then
            cat "$tmp/compiler" >&2
            exit 1
        fi
        cat "$tmp/compiler" >&2
        grep -Fq "Core $core)" "$tmp/compiler"
        runtime=$here/../../../crates/makoto-cgen/src
        reader=$tmp/reader
        cc -arch arm64 -std=c11 -O2 -fwrapv -fno-strict-aliasing -fstack-check -pthread \
            "$tmp/reader.c" "$runtime/host_io.c" "$runtime/host_net.c" "$runtime/rt_sched.c" \
            "$runtime/rt_switch_arm64.S" -o "$reader"
        ;;
    *) echo "Unexpected native tool status: $status" >&2; exit 1 ;;
esac
sh "$here/test.sh" "$reader"
