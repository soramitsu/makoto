# Sourced after the package loader, proof stages and table reader by
# commands/build.sh and the focused training build. Each source is listed
# once so the same modules supply the admission and comparison checks.
# Learners developed separately use a few of the same module names.
# Keep the originals and the transformation scripts in the build identity.
learn_dir=$(CDPATH='' cd "$tmp" && pwd -P)/learn
mkdir "$learn_dir"
learn_alias() { # ORIGINAL NAME [OLD=NEW ...]
    origin=toolchain/learn/$1
    alias_name=$2
    shift 2
    count=$#
    for pair do
        set -- "$@" -e "s/\\([^A-Za-z_0-9:]\\)${pair%=*}::/\\1${pair#*=}::/g"
    done
    shift "$count"
    for ext in .mkt .spec.mkt .proof.mkt; do
        if [ "$ext" != .mkt ] && [ ! -f "$origin$ext" ]; then continue; fi
        sed -e '' "$@" "$origin$ext" > "$learn_dir/$alias_name$ext"
        echo "$origin$ext" >> "$tmp/learn-origins"
    done
    modules="$modules $learn_dir/$alias_name"
}

learn_inventory() { # MAIN OUTPUT
    # build-tool strips the root prefix even when TMPDIR is in the tree.
    # Keep every unchanged module and replace just the build-local copies.
    # shellcheck disable=SC2086
    MAKOTO_TOOL_SOURCES="$tmp/linked" sh toolchain/build-tool.sh "$compiler" "$1" "$tmp/none" --host --std "$std" -- $modules
    awk -v dir="${learn_dir#"$root/"}/" 'index($0,dir) != 1 && !seen[$0]++' \
        "$tmp/linked" "$tmp/learn-origins" >> "$2"
}
std="$std float_parse json_filter makoto_digest statistics"
add cgen cg_ identity sha known layout own abi int big expr const crc \
    range plan route exact fold group sym skip cursor suite call mask emit reuse hints program
add learn/minimize_command lmin_ json
add learn '' real
add learn/benchmark_command lbench_ json types typed times state library native runner cases values symbols fixture report measure
add learn/package lpkg_ body options
add learn/lookup '' stride
add learn/lookup_command llook_ keys signature fit probe
add learn/equivalence '' contract_id bdd word core_integer lean_terms lean_layout lean_places lean_expr lean_rank
add learn/compare_command lcmp_ model rows digest code order words sym contract path predicate witness laws control \
    align loops reserve fusion induct symbolic prove refine typed finite cases domain lean_hint lean_body lean_text \
    lean_module lean claim prices request options load
add learn/refine_command lref_ text rules admission trial harness measure output
std="$std byte_pool"
add interp int_ normal model
add src '' tokens lex
add learn '' plane/report geometry/forms geometry/views records/branches
add learn/dynamic '' element layout inputs columns
add learn/writers '' labels row_layout observe tree_input
add learn/records '' panel record_core
# The full driver already includes the compiler's src/emit.
learn_alias records/emit record_emit
learn_alias graph_command/lgra_records lgra_records emit=record_emit
add learn/general '' model tree bounded boosted ordered write general_pool parameters
learn_alias general/fit general_fit
learn_alias general/network general_network fit=general_fit
learn_alias general/general_search general_search fit=general_fit network=general_network
add learn/minimize_command lmin_ wide shape
add learn '' emissions readout hidden_fold/forest hidden_fold/train hidden_graph/data hidden_graph/network \
    sequence/decoder sequence/encoder sequence/fit sequence/handoff sequence/heads sequence/sequence sequence/trials \
    stream/count stream/rows stream/stream stop/guard stop/stop stop/terminal \
    predicate/classify predicate/decision predicate/feedback predicate/predicate predicate/split \
    function/deadline function/expressions function/full function/function function/ordering function/program function/rules \
    length/gate structured/affine structured/attributes structured/beam structured/scalar
learn_alias length/tree length_tree
learn_alias hidden_graph/search hidden_search
learn_alias length/graph graph_length search=hidden_search
add learn/graph_command lgra_ text clip decision program handoff stream loop stop sequence units edges columns \
    hidden outputs feature graph dynamic
add learn/structured_command lstr_ text rows model body tree scalar vector ranks outputs task json report inputs \
    forest observe fit ending decoder fits custom fold graphs train
add learn/numeric_command lnum_ read rows shape dynamic measure heads text exact report fit
add learn/exact '' lex_signature lex_oracle lex_anchors
add learn/warm_command lwarm_ domain loop report rows split start seeds wide small fit
add learn/memory '' panels
wide_modules=$(MAKOTO_TOOL_SOURCES="$tmp/learn-origins" sh toolchain/learn/wide_command/build.sh --modules "$learn_dir/wide")
grep -qxF 'toolchain/learn/wide_command/build.sh' "$tmp/learn-origins" || { echo 'missing wide learner inventory' >&2; exit 1; }
modules="$modules $wide_modules"
add learn/training ltrain_ selection report summary generate_values generate numeric cases
add learn/structured_command lstr_ package
add learn/training ltrain_ fit package attempt command
