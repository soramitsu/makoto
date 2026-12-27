if (.item != $item or .selection != "native" or .optimize != "latency" or
    .model.architecture != $arch or (.validation.max_error | type) != "number" or
    .validation.max_error < 0 or .validation.max_error > $limit)
then error("unexpected fit for " + $item) else . end |
.model.trials as $trials |
[.attempts[] | select(.accepted)] as $accepted |
if $item == "tone::exact" then
    if .validation.exhaustive and
        ([$accepted[].ranks[0] as $r | $trials[] | select(.rank == $r) | .family] | unique | length) >= 2
    then . else error("tone requires multiple families and exhaustive validation") end
else . end |
($arch == "gnn" and (["features::signal", "paths::signal"] | index($item) != null)) as $graph |
if $graph or ($arch == "affine" and
    (["tree::score","history::score","window::drift","network::influence"] | index($item) != null))
then
    .attempts[.selected_attempt] as $best |
    ([$accepted[] | select(.ranks == $best.ranks) |
      {key:(.optimization // "standard"),value:.native.candidate_ns}] | from_entries) as $costs |
    if ($costs|length) != 2 or $costs.standard == null or ($graph and $costs["small-graph-gather"] == null)
    then error("missing implementation for " + $item) else
    {candidate_ns:$costs,selected:($best.optimization // "standard"),
     speedup_over_standard:($costs.standard / $best.native.candidate_ns)} end
else null end
