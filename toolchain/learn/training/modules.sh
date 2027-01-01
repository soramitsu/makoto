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
add learn/general '' model fit network tree bounded boosted ordered write general_pool parameters general_search
add learn/minimize_command lmin_ wide shape
add learn/structured_command lstr_ body model
add learn/graph_command lgra_ text dynamic
add learn/numeric_command lnum_ read rows shape dynamic measure heads text exact report fit
add learn/exact '' lex_signature lex_oracle lex_anchors
add learn/warm_command lwarm_ domain loop report rows split start seeds wide small fit
add learn/training ltrain_ selection report summary generate_values generate numeric cases fit package attempt command
