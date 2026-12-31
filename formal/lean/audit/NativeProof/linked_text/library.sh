# Common operations for the linked library driver and its refusal tests.
# Load with a fresh $work directory and the audit $here and repository $root.
build_library_tool() {
    local name=$1
    mkdir "$work/$name"
    cp -R "$here/$name"/{Kamotsu.toml,src} "$work/$name/"
    "${KAMOTSU:-kamotsu}" --package "$work/$name" build >&2
}

library_tools() {
    if [[ -z ${LINKED_TEXT:-} ]]; then
        build_library_tool linked_text
        export LINKED_TEXT="$work/linked_text/target/debug/linked_text"
    fi
    if [[ -z ${COLLECTION_AUDIT:-} ]]; then
        build_library_tool collection_audit
        export COLLECTION_AUDIT="$work/collection_audit/target/debug/collection_audit"
    fi
    prelude="$root/formal/lean/Makoto/Prelude.lean"
    pins="$here/linked_text/store.json"
    prior=$("$LINKED_TEXT" kvstore prior "$pins")
}

library_observer() {
    . "$here/production/tools.sh"
    production_makotoc
    production_observer linked_store LINKED_STORE
    production_library "$work/library-std"
}

# library_statements DIR PACKAGE: the declarations, the inventory and the
# statements of a library or of the store that uses both libraries.
library_statements() {
    local dir=$1 source
    case $2 in
        makoto_text) source=$root/std/text ;;
        makoto_collections) source=$root/std/collections ;;
        kvstore) source=$root/examples/0.2/kvstore ;;
        *) return 2 ;;
    esac
    "$MAKOTOC" emit-core --std "$work/library-std" "$source" > "$dir/core" || return
    "$LINKED_STORE" package "$dir/core" "$dir"
}

library_selection() {
    local package=$1 dir=$2 mode=$3
    "$COLLECTION_AUDIT" "$mode" "$dir/inventory.tsv" "$package" "$prior" > "$dir/$mode.ids"
}

library_module() {
    local package=$1 dir=$2 templates=$3 family=$4
    case $family in
        helpers)
            "$LINKED_TEXT" "$package" helpers "$dir" "$prelude" "$templates" "$dir/helper.ids" ;;
        lemmas)
            "$LINKED_TEXT" "$package" ranges "$dir" "$prelude" "$templates" "$dir/lemma.ids" \
                > "$dir/records" || return
            "$COLLECTION_AUDIT" render "$dir/records" "$templates/CollectionTableRange.lean.inc" \
                > "$dir/expanded" || return
            "$LINKED_TEXT" "$package" lemmas "$dir" "$prelude" "$templates" "$dir/lemma.ids" "$dir/expanded" ;;
        operations)
            "$LINKED_TEXT" "$package" operations "$dir" "$prelude" "$templates" \
                "$dir/helper.ids" "$dir/lemma.ids" ;;
        *) return 2 ;;
    esac
}

library_scope() {
    local dir=$1
    "$LINKED_TEXT" kvstore scope "$dir" "$pins" "$dir/helper.ids" "$dir/lemma.ids"
}
