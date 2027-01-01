# Sourced after the package loader, proof stages and table reader by
# commands/build.sh and the focused training build. Each source is listed
# once so the same modules supply the admission and comparison checks.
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
add learn/refine_command lref_ text rules trial harness measure output
std="$std byte_pool"
add interp int_ normal model
add src '' tokens lex
add learn '' plane/report geometry/forms geometry/views records/branches
add learn/dynamic '' element layout inputs
add learn/general '' model ordered write general_pool parameters
add learn/minimize_command lmin_ wide shape
add learn/numeric_command lnum_ read rows shape dynamic measure heads text exact report fit
add learn/exact '' lex_signature lex_oracle lex_anchors
add learn/warm_command lwarm_ domain loop report rows split start seeds wide small fit
add learn/training ltrain_ selection report summary generate_values generate numeric cases fit package attempt command

# The graph, fold, numeric and sequence learners share some short module
# names. Bind each copy to its original source for the program inventory.
# This file, including the bindings below, is itself part of both archives.
mkdir "$tmp/learn"
copies=
training_module() {
    original=toolchain/learn/$1
    module=$tmp/learn/$2
    copies="$copies $2"
    shift 2
    for ext in .mkt .spec.mkt .proof.mkt; do
        if [ "$ext" != .mkt ] && [ ! -f "$original$ext" ]; then continue; fi
        cp "$original$ext" "$module$ext"
        for pair do
            sed "s/\\([^A-Za-z_0-9:]\\)${pair%=*}::/\\1${pair#*=}::/g" "$module$ext" > "$tmp/next"
            mv "$tmp/next" "$module$ext"
        done
        printf '%s\t%s\n' "${module#"$root/"}$ext" "$original$ext" >> "$tmp/learn.map"
    done
}
training_build() {
    for name in $copies; do set -- "$@" "$tmp/learn/$name"; done
    sh toolchain/build-tool.sh "$@"
}
training_sources() {
    awk -F '\t' 'NR == FNR { source[$1]=$2; next }
        { print ($0 in source ? source[$0] : $0) }' "$tmp/learn.map" "$1"
}
training_module general/fit general_fit
training_module general/network general_network fit=general_fit
training_module general/tree general_tree
training_module general/boosted boosted tree=general_tree
training_module general/bounded bounded tree=general_tree
training_module general/general_search general_search fit=general_fit network=general_network tree=general_tree
training_module length/tree length_tree
training_module length/graph graph_length search=hidden_search
training_module hidden_graph/search hidden_search
add learn/hidden_fold '' forest train
add learn '' emissions readout
add learn/hidden_graph '' data network
add learn/sequence '' decoder encoder fit handoff heads sequence trials
add learn/stream '' count rows stream
add learn/stop '' guard stop terminal
add learn/predicate '' classify decision feedback predicate split
add learn/function '' deadline expressions full function ordering program rules
add learn/length '' gate
add learn/structured '' affine attributes beam scalar
add learn/graph_command lgra_ text clip decision program handoff stream loop stop sequence units edges columns hidden outputs feature graph dynamic
add learn/structured_command lstr_ text rows model body tree scalar vector ranks outputs task json report inputs forest \
    observe fit ending decoder fits custom fold graphs train package
