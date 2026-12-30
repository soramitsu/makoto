# Generate and archive the two-read regression for the byte reader.
# Loaded after common.sh, receipt.sh and entries.sh.
# shellcheck shell=sh disable=SC2016,SC2034,SC2154

# reader_input OUTPUT ARCH IMAGE CORE BOUND
reader_input() (
    output=$1 arch=$2 image=$3 core=$4 bound=$5
    parse_image "$output.layout" "$arch" "$image"
    printf reader >"$output.mode"
    printf '{"mode":"tree"}' >"$output.query"
    check "$output.term" projection "$output.mode" "$core"
    check "$output.tree" core_sources "$output.query" "$core"
    hex "$image" >"$output.image"
    hex "$core" >"$output.core"
    entry_source "$output" reader '{arch:$arch,image:$image,core:$core,bound:$bound,term:$term,tree:$tree}' \
        --arg arch "$arch" --argjson bound "$bound" --rawfile image "$output.image" --rawfile core "$output.core" \
        --rawfile term "$output.term" --rawfile tree "$output.tree"
)
# reader_binding OUTPUT INPUTS ARCH inputs|signed writes the archive entry.
# OUTPUT.release keeps the bytes it was bound to for the later steps.
reader_binding() (
    output=$1 inputs=$2 arch=$3
    check "$output.layout" reader_plans "$4" "$inputs"
    release=$output.release
    rm -rf "$release"
    mkdir "$release"
    cp "$inputs/escape.exe" "$inputs/escape.ofuda" "$inputs/escape.json" "$release/"
    bind_release bind "$output.bound" escape 5 "$arch" "$release/escape.exe" "$release/escape.ofuda" "$release/escape.json"
    encode '{core:.[0],toolchain:.[1]}' "$output.bound" | attach verdict "$release/escape.json" >"$output.request"
    check "$output" reader_plans entry "$output.request" "$release/escape.ofuda"
)
# reader_archive OUTPUT check|publish DIRECTORY ARCH IMAGE CORE ENTRY ORIGIN
# [TOOLCHAIN | DESTINATION] regenerates the input declaration from the
# verified bytes on both paths.
reader_archive() (
    output=$1 mode=$2 directory=$3 arch=$4 image=$5 core=$6 entry=$7 origin=$8
    shift 8
    toolchain=''
    if [ "$mode" = check ]; then toolchain=${1:-}; set --; fi
    encode -n --arg arch "$arch" --slurpfile entry "$entry" --slurpfile origin "$origin" --arg toolchain "$toolchain" \
        '{arch:$arch,entry:$entry[0],origin:$origin[0],toolchain:(if $toolchain=="" then null else $toolchain end)}' \
        >"$output.request"
    reader_input "$output.input" "$arch" "$image" "$core" 2
    check "$output" reader_plans "$mode" "$output.request" "$core" "$image" "$output.input" "$win" "$directory" "$@"
)
