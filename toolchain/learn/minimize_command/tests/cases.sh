# The cases of check.sh, which defines these words:
#   go NAME WORD ...     run `learn WORD ...` on package $P with JSON messages
#   say NAME WORD ...    the same with text
#   file NAME TEXT       write an input file. rows.json and good.json are not
#                        compared, every other JSON file is a saved search
#   forget NAME ...      remove saved searches
#   within MEGABYTES go|say ...
#                        the same, and fail when the peak is higher
#   sum go|say ...       the same, recorded as a sum because it is too long
#   interrupted SIGNAL PROBES WORD ...
#                        stop a search that saves and resume it
# All files are relative to $work, which has a copy of every package.
#
# The recordings are what `kamotsu` of revision 48cecfbf, the last one with
# this command in Rust, printed and saved for the same words. part_names
# is the exception.
#
# The packages minimize, bigint, general, shapes, learn, tree and recursive are
# copies of examples/learn-* and codec is one of examples/codec. estimate is
# minimize with the module of examples/learn-minimize/guides. Its contract does
# not prove that alignment(0, 0) forbids 0, so the copy forbids -1. The others are signed, big and guide from
# crates/kamotsu/tests/learn/minimize.rs, private and public from exact.rs
# there, learned, which that revision learned from bigint with the command of
# examples/learn-bigint/README.md, search, which part_table describes, and kinds
# and links for other parameters.
# shellcheck shell=sh disable=SC2034,SC2154

# full_width_minimum_is_measured_without_editing_or_emitting_a_package (with
# part_command), signed_thresholds_and_costs_use_the_declared_return_type and
# bounds_pin_context_and_allow_arbitrary_full_width_intervals.
part_scalar() {
    P=minimize I=calibration::level
    go level-target --item $I --minimize --at-most 0
    say level-target --item $I --minimize --at-most 0
    go level-missed --item $I --minimize --probes 3 --at-most 0
    say level-missed --item $I --minimize --probes 3 --at-most 0
    go level-plain --item $I --minimize
    go level-one --item $I --minimize --probes 1
    say level-one --item $I --minimize --probes 1
    go alignment --item calibration::alignment --minimize --at-most 0
    say alignment --item calibration::alignment --minimize
    go alignment-bounds --item calibration::alignment --minimize --bounds '[[-7000,-7000],[12000,15000]]' --at-most 301
    go level-bounds --item $I --minimize --bounds '[[ "340282366920938463463374607431768211454", "340282366920938463463374607431768211455" ]]'
    go level-negative --item $I --minimize --at-most -1
    say level-negative --item $I --minimize --at-most -1
    go bounds-short --item calibration::alignment --minimize --bounds '[[0,1]]'
    go bounds-crossed --item calibration::alignment --minimize --bounds '[[3,1],[0,1]]'
    go bounds-wide --item calibration::alignment --minimize --bounds '[[0,65536],[0,1]]'
    go bounds-text --item calibration::alignment --minimize --bounds '[["+3","007"],[0,"1"]]'
    go bounds-float --item calibration::alignment --minimize --bounds '[[1.0,2],[0,1]]'
    go bounds-null --item calibration::alignment --minimize --bounds '[[null,2],[0,1]]'
    go item-unknown --item calibration::nothing --minimize
    say item-unknown --item calibration::nothing --minimize
    go item-test --item calibration::level_test --minimize
    P=signed I=calibration::loss
    go signed-target --item $I --minimize --at-most -170141183460469231731687303715884105728
    go signed-minimum --item $I --minimize
    say signed-minimum --item $I --minimize
    go signed-outside --item $I --minimize --at-most 170141183460469231731687303715884105728
    P=general
    go general --item meter::score --minimize --at-most 7
    P=learn
    go learn-search --item search::binary_search --minimize
    say learn-search --item search::binary_search --minimize
}

# open_search_finds_distant_minima_with_exact_large_costs,
# big_defaults_distinguish_zero_from_a_type_minimum,
# big_bounds_pool_and_thresholds_preserve_low_bits_and_sign,
# big_search_rejects_lossy_or_out_of_domain_values_before_querying and
# an_endless_descent_is_reported_as_evidence.
part_big() {
    P=bigint
    go distance --item cost::distance --minimize --probes 32 --at-most 0
    say distance --item cost::distance --minimize --probes 32 --at-most 0
    go loss --item cost::loss --minimize --probes 32 --at-most 340282366920938463463374607431768211463
    P=big I=calibration::units
    go units --item $I --minimize
    go twice --item calibration::twice --minimize --at-most -2
    go twice-endless --item calibration::twice --minimize --probes 24
    say twice-endless --item calibration::twice --minimize --probes 24
    go twice-bounded --item calibration::twice --minimize --probes 24 --bounds '[[-5000,null]]'
    low=231584178474632390847141970017375815706539969331281128078915168015826259279872
    high=231584178474632390847141970017375815706539969331281128078915168015826259279873
    go units-bounds --item $I --minimize --bounds "[[\"$low\",\"$high\"]]" --at-most $low
    file rows.json "[[\"$low\"],[\"-$low\"],[\"-$high\"]]"
    go twice-pool --item calibration::twice --minimize --inputs rows.json --at-most -463168356949264781694283940034751631413079938662562256157830336031652518559746
    say twice-pool --item calibration::twice --minimize --inputs rows.json
    go units-negative --item $I --minimize --at-most -1
    i=0
    for text in '[[-1, 2]]' '[["-1", null]]' '[["1.5", "2"]]' '[[1.0, 2]]' '[[2, 1]]' '[[1,2],[3,4]]' '[[true,2]]' '[[null,null]]'; do
        i=$((i+1)); go units-bounds-$i --item $I --minimize --probes 2 --bounds "$text"
    done
    i=0
    for text in '[[0], ["-1"]]' '[[0], ["1.5"]]' '[[0], [1.5]]' '[[0], ["0"]]' '[[0],[1,2]]' '[[0],3]' '[[0]]' '{}' '[[0],[1]' '[[0],["+007"],[true]]'; do
        i=$((i+1)); file rows.json "$text"; go units-pool-$i --item $I --minimize --probes 1 --inputs rows.json
    done
    go pool-missing --item $I --minimize --inputs nowhere.json
}

# supplied_rows_use_original_indices_and_validate_even_unqueried_inputs and
# minimization_checks_the_entire_pool_before_spending_one_probe, whose first row
# is the optimum.
part_pools() {
    P=minimize I=calibration::level
    file rows.json '[["340282366920938463463374607431768211455"],[2],[3]]'
    go pool --item $I --minimize --inputs rows.json
    say pool --item $I --minimize --inputs rows.json
    file rows.json '[[0],["0"]]'; go pool-twice --item $I --minimize --inputs rows.json
    file rows.json '[[0],[-1]]'; go pool-negative --item $I --minimize --probes 1 --inputs rows.json
    file rows.json '[["245003304183075693693629717350873112248"],["0"]]'; go pool-optimum --item $I --minimize --at-most 0 --probes 1 --inputs rows.json
    file rows.json '[["245003304183075693693629717350873112248"],["-1"]]'; go pool-optimum-negative --item $I --minimize --at-most 0 --probes 1 --inputs rows.json
    file rows.json '[["245003304183075693693629717350873112248"],["245003304183075693693629717350873112248"]]'; go pool-optimum-twice --item $I --minimize --at-most 0 --probes 1 --inputs rows.json
    file rows.json '[[0],["-0"],["+5"],["0012"]]'; go pool-signs --item $I --minimize --inputs rows.json
    file rows.json '[[0,1],[2,3],[-7301,12803],["-5",5]]'; go pool-pairs --item calibration::alignment --minimize --inputs rows.json --at-most 0
    P=shapes I=samples::energy
    file rows.json '[[255, 230],[0],[1,1,1]]'
    go sequence --item $I --minimize --inputs rows.json
    say sequence --item $I --minimize --inputs rows.json
    go sequence-types --item $I --minimize
    file rows.json '[[255, 256],[0]]'; go sequence-outside --item $I --minimize --inputs rows.json
    file rows.json '[[255, 1],[]]'; go sequence-empty --item $I --minimize --inputs rows.json
    file rows.json '[[255, 1],7]'; go sequence-shape --item $I --minimize --inputs rows.json
}

# guides_propose_inputs_but_only_the_objective_is_reported.
part_guides() {
    P=guide I=calibration::cost
    for which in near away vague; do go guide-$which --item $I --minimize --guide calibration::$which --at-most 1000 --probes 64; done
    say guide-near --item $I --minimize --guide calibration::near --at-most 1000 --probes 64
    for which in cost direct alone absent; do go guide-$which --item $I --minimize --guide calibration::$which; done
    say guide-alone --item $I --minimize --guide calibration::alone
    file rows.json '[[0,0],[1,2],["1606938044258990275541962092341162602522202993782792835301393","-1606938044258990275541962092341162602522202993782792835301393"],[5,-5]]'
    go guide-pool --item $I --minimize --guide calibration::near --inputs rows.json --probes 3
    say guide-pool --item $I --minimize --guide calibration::near --inputs rows.json --probes 3
    go guide-save --item $I --minimize --guide calibration::near --probes 5 --save guided.json
    go guide-resume --item $I --minimize --guide calibration::away --probes 5 --resume guided.json --save guided.json
}

# continued LABEL ITEM BEST WORD ... : save after 3 calls and go on for 9. The
# recordings have both files, which are the same after that.
continued() {
    label=$1 item=$2 best=$3
    shift 3
    forget whole.json part.json
    go $label-whole --item $item --minimize "$@" --probes 12 --save whole.json
    go $label-first --item $item --minimize "$@" --probes 3 --save part.json
    go $label-rest --item $item --minimize --probes 9 --resume part.json --save part.json
    go $label-again --item $item --minimize "$@" --resume part.json --at-most $best
    go $label-exists --item $item --minimize --save part.json
}

# a_saved_search_continues_the_uninterrupted_sequence.
part_saves() {
    P=bigint
    continued loss cost::loss 340282366920938463463374607431768211463
    say loss-again --item cost::loss --minimize --resume part.json --probes 2
    continued distance cost::distance 1606938044258990275541962092341162602522202993782792835201394 --bounds '[[7,99999]]'
    P=minimize
    continued alignment calibration::alignment 20104 --bounds '[[0,null],[null,0]]'
    say save-exists --item calibration::alignment --minimize --save part.json
    say save-nowhere --item calibration::level --minimize --probes 2 --save missing/run.json
    go save-nowhere --item calibration::level --minimize --probes 2 --save missing/run.json
    go save-folder --item calibration::level --minimize --probes 2 --save minimize
    go resume-absent --item calibration::level --minimize --probes 2 --resume missing.json
    # A new file has the usual permissions, and a link to one can be resumed.
    forget whole.json part.json
    go mode-new --item calibration::level --minimize --probes 2 --save mode.json
    ln -s mode.json "$work/link.json"
    go link-exists --item calibration::level --minimize --probes 2 --save link.json
    go link-read --item calibration::level --minimize --probes 2 --resume link.json
    forget mode.json link.json
    go save-same --item calibration::level --minimize --probes 2 --save ./same.json
    go save-spelled --item calibration::level --minimize --probes 2 --resume same.json --save minimize/../same.json
    go save-other --item calibration::level --minimize --probes 2 --resume same.json --save other.json
}

# Names that are not files to write to, and a private file. The revision above
# opened the directory `run.json/`, replaced a link and gave a private file the
# usual permissions. The later crates/kamotsu/src/commands/atomic.rs refused the
# first two and kept the permissions. These recordings were changed to its rules.
part_names() {
    P=minimize
    go save-slash --item calibration::level --minimize --probes 2 --save run.json/
    go made --item calibration::level --minimize --probes 2 --save made.json
    ln -s made.json "$work/link.json"
    go link-same --item calibration::level --minimize --probes 2 --resume made.json --save link.json
    say link-same --item calibration::level --minimize --probes 2 --resume link.json --save link.json
    chmod 600 "$work/made.json"
    forget link.json
    go mode-private --item calibration::level --minimize --probes 2 --resume made.json --save made.json
    ln -s made.json "$work/link.json"
    forget made.json
    go link-nowhere --item calibration::level --minimize --probes 2 --save link.json
}

# new_bounds_keep_only_the_saved_measurements_inside.
part_rebound() {
    P=bigint I=cost::loss
    forget run.json
    go rebound-first --item $I --minimize --probes 10 --save run.json
    go rebound-open --item $I --minimize --resume run.json --save run.json --probes 4 --bounds '[[0,null]]'
    go rebound-wide --item $I --minimize --resume run.json --save run.json --probes 4 --bounds '[[null,null]]'
    go rebound-none --item $I --minimize --resume run.json --probes 4 --bounds '[["99999999999999999999999999",null]]'
    say rebound-none --item $I --minimize --resume run.json --probes 4 --bounds '[["99999999999999999999999999",null]]'
}

# listed LABEL ITEM ROWS : save, continue and finish a pool of five candidates.
listed() {
    label=$1 item=$2
    forget run.json
    file rows.json "$3"
    go $label-first --item $item --minimize --inputs rows.json --probes 2 --save run.json
    go $label-next --item $item --minimize --inputs rows.json --probes 2 --resume run.json --save run.json
    go $label-last --item $item --minimize --inputs rows.json --probes 2 --resume run.json
    say $label-last --item $item --minimize --inputs rows.json --probes 2 --resume run.json
    go $label-types --item $item --minimize --resume run.json
    file rows.json '[[4],[9],[78],[0],[12]]'
    go $label-other --item $item --minimize --resume run.json --inputs rows.json --probes 2
}

# saved_candidate_lists_need_the_same_candidates.
part_lists() {
    P=bigint
    listed list-loss cost::loss '[[4],[-9],["-77777777777777777777777"],[0],[12]]'
    P=minimize
    listed list-level calibration::level '[[4],[9],[77],[0],[12]]'
    P=shapes
    listed list-energy samples::energy '[[255, 230],[3],[4],[1,1,1],[9,9]]'
}

# A changed copy of a saved search. The rows start at line 10.
altered() {
    label=$1
    shift
    LC_ALL=C sed "$@" "$work/good.json" > "$work/run.json"
    go altered-$label --item $I --minimize --probes 2 --resume run.json
}

# altered_or_mismatched_saves_are_rejected, with part_values.
part_altered() {
    P=bigint I=cost::loss
    forget run.json good.json
    go altered-base --item $I --minimize --probes 6 --save good.json
    altered schema -e '2s/observations.v1/observations.v0/'
    say altered-schema --item $I --minimize --probes 2 --resume run.json
    altered field -e '2s/^/"note": 1,\
/'
    altered item -e '3s/cost::loss/cost::other/'
    altered model -e '4s/sha256:[0-9a-f]*/sha256:00/'
    altered input-type -e '5s/BigInt/BigUint/'
    altered output-type -e '6s/BigInt/BigUint/'
    altered min -e '8s/"min":.null./"min":["1.5"]/'
    altered max -e '8s/"max":.null./"max":[]/'
    altered domain-kind -e '8s/"kind":"box",//'
    altered domain-crossed -e '8s/"min":.null./"min":["7"]/' -e '8s/"max":.null./"max":["6"]/'
    altered outside -e '8s/"min":.null./"min":["1"]/'
    altered repeated -e '13s/.*/{"input":["1"],"value":"1606938044258990275542302374708083540985666368390224603512857"},/'
    altered coordinates -e '10s/"0"/"0","0"/'
    altered inside -e '17s/\[/[\
{"input":["5"],"value":"5"}/'
    altered index -e '10s/{/{"index":0,/'
    altered row-field -e '10s/{/{"more":0,/'
    altered row-shape -e '10s/.*/3,/'
    altered lower -e '14s/"value":"[0-9]*"/"value":"-1"/'
    say altered-lower --item $I --minimize --probes 2 --resume run.json
    altered guide -e '7s/null/3/'
    altered no-guide -e 7d
    altered no-item -e 3d
    altered no-rows -e '9s/observations/measurements/'
    altered no-outside -e '17s/outside_domain/other/'
    altered types-shape -e '5s/\["BigInt"\]/"BigInt"/'
    : > "$work/run.json"; go altered-empty --item $I --minimize --probes 2 --resume run.json
    file run.json '[]'; go altered-list --item $I --minimize --probes 2 --resume run.json
    file run.json '{}'; go altered-table --item $I --minimize --probes 2 --resume run.json
    head -c 90 "$work/good.json" > "$work/run.json"; go altered-cut --item $I --minimize --probes 2 --resume run.json
    cp "$work/good.json" "$work/run.json"
    go altered-other --item cost::distance --minimize --probes 2 --resume run.json
    go altered-nowhere --item $I --minimize --probes 2 --resume run.json --save missing/run.json
    say altered-nowhere --item $I --minimize --probes 2 --resume run.json --save missing/run.json
}

part_values() {
    P=bigint I=cost::loss
    forget run.json good.json
    go values-base --item $I --minimize --probes 6 --save good.json
    i=0
    for value in 3 '"1.0"' '"+1"' '"1_0"' null '"01"' '"-0"' true; do
        i=$((i+1))
        altered value-$i -e "12s/\"value\":\"[0-9]*\"/\"value\":$value/"
        altered input-$i -e "12s/\"input\":\[[^]]*\]/\"input\":[$value]/"
    done
}

# Parameters of other types.
part_kinds() {
    P=kinds
    go switched --item kinds::switched --minimize
    say switched --item kinds::switched --minimize --at-most 100
    go switched-bounds --item kinds::switched --minimize --bounds '[[false,true],[4,9]]'
    go switched-save --item kinds::switched --minimize --bounds '[[false,true],[null,9]]' --probes 9 --save run.json
    forget run.json
    file rows.json '[[true,1],[false,"5"],[0,5],[1,-128]]'
    go switched-pool --item kinds::switched --minimize --inputs rows.json
    file rows.json '[[true,1],[false,"5"],[1,-128]]'
    go switched-rows --item kinds::switched --minimize --inputs rows.json
    go spread --item kinds::spread --minimize
    go spread-wide --item kinds::spread --minimize --bounds '[[-5,5],[0,9],[-3,3],[true,true],[0,1]]'
    go placed --item kinds::placed --minimize --at-most 0
    file rows.json '[[true,-3,4],[false,0,1],[true,2,255]]'
    go placed-pool --item kinds::placed --minimize --inputs rows.json
    go lent --item kinds::lent --minimize --at-most 0
    go guarded --item kinds::guarded --minimize
    go truth --item kinds::truth --minimize
    go fixed --item kinds::fixed --minimize
    go pair --item kinds::pair --minimize
    go maybe --item kinds::maybe --minimize
    go text --item kinds::text --minimize
    go bumped --item kinds::bumped --minimize
}

# A function that runs out of steps.
part_slow() {
    P=kinds I=kinds::slow
    go slow --item $I --minimize
    say slow --item $I --minimize
    go slow-first --item $I --minimize --save run.json --bounds '[[3000000000,4000000000]]'
    go slow-saved --item $I --minimize --save run.json --bounds '[[0,null]]'
    forget run.json
    go slow-later --item $I --minimize --save run.json --bounds '[[0,null]]'
    go slow-nowhere --item $I --minimize --save missing/run.json
}

# Pools of sequences, of graphs and of recursive records.
part_rows() {
    P=kinds
    file rows.json '[[3],[]]'
    for which in wide signs lights large stacked; do go rows-$which --item kinds::$which --minimize --inputs rows.json; done
    file rows.json '[[-128,3],[],[127]]'
    go signs --item kinds::signs --minimize --inputs rows.json
    go signs-save --item kinds::signs --minimize --inputs rows.json --probes 1 --save run.json
    file rows.json '[[true,false],[],[false,true,true]]'
    go lights --item kinds::lights --minimize --inputs rows.json
    go lights-save --item kinds::lights --minimize --inputs rows.json --probes 1 --save lights.json
    file rows.json '[[-2147483648,3],[],[2147483647]]'
    go large --item kinds::large --minimize --inputs rows.json
    go large-save --item kinds::large --minimize --inputs rows.json --probes 1 --save large.json
}

part_graphs() {
    P=shapes I=network::influence
    file rows.json '[{"nodes":[3,4,5],"edges":[[0,1],[1,2],[1,1]],"root":1},{"nodes":[9],"edges":[],"root":0},{"root":2,"edges":[[2,0]],"nodes":[0,0,200]}]'
    go graph --item $I --minimize --inputs rows.json
    go graph-save --item $I --minimize --inputs rows.json --probes 2 --save graph.json
    say graph-rest --item $I --minimize --inputs rows.json --probes 2 --resume graph.json
    i=0
    for text in '[{"nodes":[3],"edges":[],"root":1},{"nodes":[9],"edges":[],"root":0}]' '[{"nodes":[3],"edges":[]},{"nodes":[9],"edges":[],"root":0}]' \
        '[{"nodes":[3],"edges":[[0]],"root":0},{"nodes":[9],"edges":[],"root":0}]' '[{"nodes":[3],"edges":[[0,4]],"root":0},{"nodes":[9],"edges":[],"root":0}]' \
        '[{"nodes":[3],"edges":7,"root":0},{"nodes":[9],"edges":[],"root":0}]' '[[3],{"nodes":[9],"edges":[],"root":0}]' '[{"nodes":[300],"edges":[],"root":0},{"nodes":[9],"edges":[],"root":0}]' \
        '[{"nodes":[],"edges":[],"root":0},{"nodes":[9],"edges":[],"root":0}]'; do
        i=$((i+1)); file rows.json "$text"; go graph-bad-$i --item $I --minimize --inputs rows.json
    done
}

part_trees() {
    P=tree I=tree::score
    file rows.json '[{"value":9,"left":null,"right":{"value":1,"left":null,"right":null}},{"value":3,"left":{"value":2,"left":null,"right":null},"right":null},{"value":8,"left":null,"right":null}]'
    go tree --item $I --minimize --inputs rows.json
    say tree --item $I --minimize --inputs rows.json --at-most 7
    go tree-save --item $I --minimize --inputs rows.json --probes 2 --save tree.json
    P=links
    go direct --item links::direct --minimize --inputs rows.json --save direct.json
    file rows.json '[{"on":true,"next":null,"weight":-70000,"tag":-3},{"weight":5,"on":false,"tag":-9,"next":{"on":true,"next":null,"weight":1,"tag":0}}]'
    go boxed --item links::boxed --minimize --inputs rows.json --save boxed.json
    file rows.json '[{"on":true,"next":null,"weight":-70000,"tag":-3},null]'
    go optional --item links::optional --minimize --inputs rows.json --save optional.json
    go boxed-null --item links::boxed --minimize --inputs rows.json
    file rows.json '[{"next":null},{"next":{"next":null}}]'
    go bare --item links::bare --minimize --inputs rows.json --save bare.json
    go heavy --item links::heavy --minimize --inputs rows.json
    go plain --item links::plain --minimize --inputs rows.json
    i=0
    for text in '[{"value":256,"left":null,"right":null},{"value":1,"left":null,"right":null}]' '[{"value":1,"left":null},{"value":1,"left":null,"right":null}]' \
        '[{"value":1,"left":null,"other":null},{"value":1,"left":null,"right":null}]' '[{"value":1,"left":3,"right":null},{"value":1,"left":null,"right":null}]' \
        '[3,{"value":1,"left":null,"right":null}]' '[{"value":1,"left":null,"right":null},{"value":1,"left":null,"right":null}]' \
        '[{"value":1,"left":{"value":1,"left":{"value":1,"left":{"value":1,"left":null,"right":null},"right":null},"right":{"value":1,"left":null,"right":null}},"right":{"value":1,"left":{"value":1,"left":null,"right":null},"right":{"value":1,"left":null,"right":null}}},{"value":1,"left":null,"right":null}]' \
        '[{"value":1,"left":{"value":1,"left":{"value":1,"left":{"value":1,"left":null,"right":null},"right":null},"right":null},"right":null},{"value":1,"left":null,"right":{"value":1,"left":null,"right":{"value":1,"left":null,"right":{"value":1,"left":null,"right":{"value":1,"left":null,"right":null}}}}}]'; do
        i=$((i+1)); file rows.json "$text"; go direct-bad-$i --item links::direct --minimize --inputs rows.json
    done
    # Eight nodes on one path, nine nodes, and nine over two rows.
    file rows.json '[{"value":8,"left":{"value":7,"left":{"value":6,"left":{"value":5,"left":{"value":4,"left":{"value":3,"left":{"value":2,"left":{"value":1,"left":null,"right":null},"right":null},"right":null},"right":null},"right":null},"right":null},"right":null},"right":null},{"value":1,"left":null,"right":null}]'
    go direct-bad-9 --item links::direct --minimize --inputs rows.json
    file rows.json '[{"value":9,"left":{"value":8,"left":{"value":7,"left":{"value":6,"left":{"value":5,"left":{"value":4,"left":{"value":3,"left":{"value":2,"left":{"value":1,"left":null,"right":null},"right":null},"right":null},"right":null},"right":null},"right":null},"right":null},"right":null},"right":null},{"value":1,"left":null,"right":null}]'
    go direct-bad-10 --item links::direct --minimize --inputs rows.json
    file rows.json '[{"value":5,"left":{"value":4,"left":{"value":3,"left":{"value":2,"left":{"value":1,"left":null,"right":null},"right":null},"right":null},"right":null},"right":null},{"value":5,"left":null,"right":{"value":4,"left":null,"right":{"value":3,"left":null,"right":{"value":2,"left":null,"right":{"value":1,"left":null,"right":null}}}}}]'
    go direct-bad-11 --item links::direct --minimize --inputs rows.json
}

# The searches of examples/learn-bigint/README.md, whose texts the_bigint_walkthrough_runs_as_written
# compares, and of a_private_function_without_a_contract_can_be_measured.
part_walkthrough() {
    P=bigint I=cost::calculate
    say walk --item $I --minimize --at-most 0 --probes 256
    go walk --item $I --minimize --at-most 0 --probes 256
    P=learned
    say walk-guided --item $I --minimize --guide cost::calculate_learned --at-most 0 --probes 256
    go walk-guided --item $I --minimize --guide cost::calculate_learned --at-most 0 --probes 256
    P=bigint
    say walk-first --item $I --minimize --probes 8 --save run.json
    say walk-rest --item $I --minimize --at-most 0 --probes 40 --resume run.json --save run.json
    P=private
    go private --item cost::calculate --minimize
    say private --item cost::calculate --minimize
}

# The searches of examples/learn-minimize/README.md as package commands. Its own
# runner has a fixed objective and another report.
part_readme() {
    P=minimize
    go level --item calibration::level --minimize --probes 16 --at-most 0
    say alignment --item calibration::alignment --minimize --probes 16 --at-most 100
    say alignment-bounds --item calibration::alignment --minimize --bounds '[[-7000,-7000],[12000,15000]]' --at-most 301
    P=bigint
    say distance --item cost::distance --minimize --bounds '[["340282366920938463463374607431768211456",null]]' --at-most 0
    say loss --item cost::loss --minimize --probes 32 --at-most 340282366920938463463374607431768211463
    P=general
    file rows.json '[[0,1],[1,0],[255,255]]'
    say pixels --item meter::score --minimize --inputs rows.json
    P=codec
    say word --item codec::decode --minimize --bounds '[[52,52],[18,18]]'
    go word --item codec::decode --minimize --bounds '[[52,52],[18,18]]'
    P=shapes
    file rows.json '[[250,255],[0],[1,1,1,1]]'
    say energy --item samples::energy --minimize --inputs rows.json --at-most 2
    P=recursive
    file rows.json '[[-128,127],[127,-128],[0,0]]'
    go drift --item window::drift --minimize --inputs rows.json --at-most -255
    say drift --item window::drift --minimize --inputs rows.json --at-most -255
    file rows.json '[{"value":9,"tail":{"value":4,"tail":null}},{"value":3,"tail":null},{"value":8,"tail":{"value":0,"tail":{"value":255,"tail":null}}}]'
    go history --item history::score --minimize --inputs rows.json
    say history --item history::score --minimize --inputs rows.json
    P=shapes
    file rows.json '[{"nodes":[10,20,30],"edges":[[1,0],[2,0]],"root":0},{"nodes":[7],"edges":[],"root":0}]'
    say influence --item network::influence --minimize --inputs rows.json --at-most 14
    P=estimate
    say estimate --item calibration::alignment --minimize --guide estimate::alignment --probes 2 --at-most 4
    go estimate --item calibration::alignment --minimize --guide estimate::alignment --probes 2 --at-most 4
    P=minimize
    say split --item calibration::level --minimize --probes 4 --save run.json
    say split-rest --item calibration::level --minimize --probes 8 --resume run.json --save run.json
}

# "Whole commands" in docs/learn-minimize.md, which publishes the number of calls.
# The package is what examples/learn-minimize/scaling/big/run generates, with the
# three digests that its test.sh pins.
part_table() {
    P=search floor=-725107487987311593217535727581014995
    say checks --item cost::needle --minimize --probes 1
    for shape in bowl distance steps ridge; do
        go ${shape}_64 --item cost::${shape}_64 --minimize --probes 256 --at-most $floor
        go ${shape}_1024 --item cost::${shape}_1024 --minimize --probes 256 --at-most $floor
        say ${shape}_16384 --item cost::${shape}_16384 --minimize --probes 256 --at-most $floor
    done
    say needle --item cost::needle --minimize --probes 256 --at-most $floor
}

# The memory of a search. A compiled program keeps every long integer until it
# ends, so the peak grows with the calls. Before lmin_wide.mkt the first needed
# more than 1.5 GB, and 256 such calls about 13 GB. The second saves and reports
# every measurement, and the third continues its file. The last has numbers of
# 200 bits and every call that --probes allows. They needed 46, 58, 118 and 50 MB
# when the limits were set. The rest is room for a build with sanitizers.
part_memory() {
    P=search
    within 600 say endless --item cost::endless --minimize --probes 64
    within 600 sum go endless-saved --item cost::endless --minimize --probes 64 --save run.json
    within 600 sum go endless-resumed --item cost::endless --minimize --probes 4 --resume run.json --save run.json
    forget run.json
    bound=1606938044258990275541962092341162602522202993782792835301376
    within 400 say needle --item cost::needle --minimize --probes 1024 --bounds "[[\"-$bound\",\"$bound\"]]"
}

# A search that is killed while it saves. interrupted, a word of check.sh, stops the
# package command as soon as the file has a few measurements. The file then has to
# have the first measurements of the search that nobody stopped, and the rest of
# the search has to end with the same file.
part_interrupted() {
    P=kinds I=kinds::slow
    go whole --item $I --minimize --bounds '[[200000,900000]]' --probes 40 --save whole.json
    for signal in INT KILL TERM; do interrupted $signal 40 --item $I --minimize --bounds '[[200000,900000]]'; done
}

# What the package command decides before a search. learn-minimize alone has
# no part in it.
part_command() {
    P=minimize I=calibration::level
    review=sha256:9db581ee45680cf607a29fd74077b0f507ba3a0252af37fcf2c458bfb87d833d
    go review --item $I --minimize --probes 3 --expect-review $review
    go review-first --expect-review $review --item $I --minimize --probes 1
    go review-other --item $I --minimize --probes 3 --expect-review sha256:0000000000000000000000000000000000000000000000000000000000000000
    say review-other --item $I --minimize --probes 3 --expect-review sha256:0000000000000000000000000000000000000000000000000000000000000000
    # One assertion that does not hold, in a function that is not searched.
    cp -R "$work/minimize" "$work/unproved"
    sed 's/assert center == 0;/assert center == 1;/' "$work/minimize/src/calibration.mkt" > "$work/unproved/src/calibration.mkt"
    P=unproved
    go unproved --item $I --minimize
    say unproved --item $I --minimize
    # A public function without a contract and examples.
    P=public
    go public --item cost::calculate --minimize
    say public --item cost::calculate --minimize
    cp -R "$work/minimize" "$work/broken"
    echo 'pub fn' >> "$work/broken/src/calibration.mkt"
    P=broken
    go broken --item $I --minimize --save run.json
    P=nowhere
    say nowhere --item $I --minimize
}

# synthesis_flags_invalid_limits_and_wrong_objectives_fail_closed.
part_usage() {
    P=minimize
    i=0
    for tail in '--as foo::bar' '--out result' '--max-error 0' '--keys file' '--samples 8' '--probes 0' '--probes 1025' \
        '--probes 4 --probes 8' '--at-most 2.5' '--at-most 0 --at-most 0' '--save a.json --save b.json' '--resume' \
        '--guide level' '--minimize' '--optimize latency' '--architecture auto' '--at-most 1_000' '--bounds [[0,1]] --inputs x' \
        '--probes x' '--save' '--bounds nothing' '--bounds [[0]]' '--bounds []' '--bounds {}' '--other' 'word' '--inputs a --inputs b' '--guide a::b --guide c::d' \
        '--at-most' '--at-most +' '--at-most +5x' '--bounds [[0,1,2]]' '--expect-review' '--probes -1' '--probes 1.0' '--item a::b'; do
        i=$((i+1))
        # shellcheck disable=SC2086
        go usage-$i --item calibration::level --minimize $tail
        # shellcheck disable=SC2086
        say usage-$i --item calibration::level --minimize $tail
    done
    go usage-none --minimize
    go usage-item --minimize --item level
    # Other modes that take the word. --evaluate comes before all of these.
    go usage-inspect --inspect run.json --minimize --item calibration::level
    go usage-examples --examples rows.json --minimize --item calibration::level
    say usage-none --minimize
}
