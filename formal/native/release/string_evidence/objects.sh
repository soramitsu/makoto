# Bash adapter for the signed proof archive checks. The caller supplies
# the ordered search array, work area and the two native readers.
# confirm PROGRAM ARGUMENT...: these checks answer ok. A program that ends
# with status 0 and prints nothing has not checked anything.
confirm() {
    local answer
    answer=$("$@") || return 1
    [[ $answer = ok ]] || { echo "no answer to $2" >&2; return 1; }
}

archive() {
    local input leaf record parent
    input=$(realpath "$1")
    cp "$input" "$work/$2"
    leaf=$("$suite" directory "$work/$2")
    parent=$(dirname "$input")
    if [[ $leaf != . ]]; then parent=$parent/$leaf; fi
    record=$parent/${3:-$(basename "$1")}
    "$suite" canonical "$work/$2" >"$work/$2.public"
    "$suite" canonical "$record" >"$work/$2.archived"
    cmp "$work/$2.public" "$work/$2.archived" >&2
    record_dir=$parent
}

archive_resolve() {
    local root
    local args=()
    for root in "${search[@]}"; do args+=(-I "$root" --root "$root"); done
    bash "$release/module_identity/resolve.sh" "${args[@]}" -- "$@"
}

# Rebuild a given project source/object pair once per invocation. A
# changed hash must trigger a fresh rebuild even for a familiar module.
archive_support() (
    local module source_hash object_hash source setup rel stamp
    jq -er 'to_entries[] | [.key,.value.source_sha256,.value.object_sha256] | @tsv' "$work/objects" >"$work/support"
    while IFS=$'\t' read -r module source_hash object_hash; do
        [[ $module =~ ^[A-Za-z_][A-Za-z_0-9]*(\.[A-Za-z_][A-Za-z_0-9]*)*$ ]] || return 1
        [[ $source_hash =~ ^[a-f0-9]{64}$ && $object_hash =~ ^[a-f0-9]{64}$ ]] || return 1
        rel=${module//.//}
        source=$formal/$rel.lean
        [[ -f $source ]] || continue
        stamp=$work/cache/$module.$source_hash.$object_hash
        confirm "$suite" check-hash "$source" "$source_hash"
        [[ ! -f $stamp ]] || continue
        setup=$formal/.lake/build/ir/$rel.setup.json
        cd "$formal"
        set --
        if [[ -f $setup ]]; then set -- --setup "$setup"; fi
        LEAN_PATH="$formal/.lake/build/lib/lean" lean -j1 -R "$formal" "$@" \
            -o "$work/cache/$module.olean" "$source" </dev/null
        confirm "$suite" check-hash "$work/cache/$module.olean" "$object_hash"
        touch "$stamp"
    done <"$work/support"
)

archive_objects() {
    local file
    local seeds=()
    find "$1" -name '*.olean' -print0 >"$work/files"
    while IFS= read -r -d '' file; do seeds+=("$file"); done <"$work/files"
    archive_resolve "${seeds[@]}" >"$work/objects"
    archive_support
}

archive_compare() {
    archive_objects "$2"
    jq -Sc --slurpfile actual "$work/objects" '[.compiled_modules,$actual[0]]' "$1" >"$work/compare"
    confirm "$MAKOTO_MODULE_IDENTITY" compare "$work/compare"
}

# Overlay a second compiled object on the first module's original source.
# The comparison must fail for the isolated change in the object hash.
archive_stale() (
    local dir=$1 first second name
    local overlay=$work/overlay
    mkdir -p "$overlay"
    set -- "$dir"/*.olean
    (( $# >= 2 )) || return 1
    first=$1
    second=$2
    name=${first##*/}
    name=${name%.olean}
    archive_resolve "$first" >"$work/baseline"
    cp "$dir/$name.lean" "$overlay/"
    cp "$second" "$overlay/$name.olean"
    search=("$overlay" "${search[@]}")
    archive_resolve "$overlay/$name.olean" >"$work/observed"
    jq -Sc --slurpfile actual "$work/observed" '[.,$actual[0]]' "$work/baseline" >"$work/compare"
    if confirm "$MAKOTO_MODULE_IDENTITY" compare "$work/compare" 2>"$work/refusal"; then
        echo 'Accepted substituted proof object' >&2
        exit 1
    fi
    grep -Fqx "changed Lean source or compiled module $name" "$work/refusal" || {
        cat "$work/refusal" >&2
        echo 'The substituted proof object was not compared' >&2
        exit 1
    }
    jq -Sc --arg name "$name" '.+[$name]' "$work/compare" >"$work/control"
    confirm "$MAKOTO_MODULE_IDENTITY" stale "$work/control"
    printf '%s' "$name" >"$work/stale"
    rm -f "$overlay/$name.lean" "$overlay/$name.olean"
)
