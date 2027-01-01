# shellcheck shell=bash
# Shared archive checks for the prepared frame, Text assignment and CRC proofs.
# The driver supplies the output directory and each generation's Lean path.
third=() fourth=()
entry_setup() {
    : "${destination:?}"
    native=$(cd "$(dirname "$0")/../.." && pwd -P)
    mkdir -p -- "$destination"
    out=$(cd "$destination" && pwd -P)
    tmp=$(mktemp -d "$out/.entry-archive.XXXXXXXX")
    trap 'rm -rf "$tmp"' EXIT
    trap 'exit 1' HUP INT TERM
    work=$tmp/work
    stage=$tmp/proofs-${tmp##*.}
    mkdir -p "$work" "$stage"
    entry_tools
}

entry_tools() {
    mkdir -p "$work/cache"
    # shellcheck source=formal/native/release/literal_tools.sh
    . "$native/release/literal_tools.sh"
    # shellcheck source=formal/native/release/string_evidence/objects.sh
    . "$release/string_evidence/objects.sh"
    entry_reader=${MAKOTO_ENTRY_ARCHIVE:-$(literal_build release/entry_archive)}
    suite=${MAKOTO_STRING_EVIDENCE:-$(literal_build release/string_evidence)}
    MAKOTO_MODULE_IDENTITY=${MAKOTO_MODULE_IDENTITY:-$(literal_build release/module_identity)}
    export MAKOTO_MODULE_IDENTITY
    lib=$(cd "$formal/.lake/build/lib/lean" && pwd -P)
}

compare() {
    jq -scS . "$1" "$2" >"$work/compare"
    "$MAKOTO_MODULE_IDENTITY" compare "$work/compare" >/dev/null
}
generation() {
    local report=$1
    shift
    archive_resolve "$@" >"$work/$report.objects"
    jq -cS '.compiled_modules' "$work/$report" >"$work/declared"
    compare "$work/declared" "$work/$report.objects"
}
# A consumer can have a different first match for a module. Resolve the
# frame endpoint again on that path, then compare with the signed closure.
validated_frame() {
    local dir
    : "${frame:?}"
    local args=(--root "$root")
    for dir in "$@"; do args+=(-I "$dir" --root "$dir"); done
    bash "$release/module_identity/resolve.sh" "${args[@]}" -- "$root/FrameSuccessCrc.olean" >"$work/resolved"
    "$entry_reader" manifest "$work/frame" "$frame" >"$work/frame.objects"
    compare "$work/frame.objects" "$work/resolved"
}

merge_imports() {
    local name group source_hash object_hash rel dir target
    local roots=()
    mkdir "$stage/imports"
    jq -scS . "$@" >"$work/groups"
    "$entry_reader" merge "$work/groups" >"$work/merge"
    jq -r '.[0][] | [.[0],.[1],.[2].source_sha256,.[2].object_sha256] | @tsv' "$work/merge" >"$work/files"
    while IFS=$'\t' read -r name group source_hash object_hash; do
        [[ $name =~ ^[A-Za-z_][A-Za-z_0-9]*(\.[A-Za-z_][A-Za-z_0-9]*)*$ ]] || return 1
        case $group in
            0) roots=("${first[@]}") ;;
            1) roots=("${second[@]}") ;;
            2) roots=("${third[@]}") ;;
            3) roots=("${fourth[@]}") ;;
            *) exit 1 ;;
        esac
        rel=${name//.//}
        for dir in "${roots[@]}"; do
            if [[ -f $dir/$rel.olean ]]; then break; fi
        done
        target=$stage/imports/$rel
        mkdir -p "${target%/*}"
        cp "$dir/$rel.olean" "$target.olean"
        if [[ $dir = "$lib" ]]; then dir=$formal; fi
        cp "$dir/$rel.lean" "$target.lean"
        "$suite" check-hash "$target.lean" "$source_hash" >/dev/null
        "$suite" check-hash "$target.olean" "$object_hash" >/dev/null
    done <"$work/files"
    jq -cS '.[0]|map({key:.[0],value:.[2]})|from_entries' "$work/merge" >"$work/bound"
}

publish_entry() {
    local filename=$1
    "$entry_reader" pretty "$work/result" >"$tmp/$filename"
    cp "$tmp/$filename" "$stage/$filename"
    [[ ! -e $out/${stage##*/} && ! -d $out/$filename ]] || return 1
    mv "$stage" "$out/"
    mv -f "$tmp/$filename" "$out/$filename"
    jq -r '.theorem' "$out/$filename"
}
