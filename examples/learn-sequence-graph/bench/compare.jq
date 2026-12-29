.equivalence as $p |
if .selection != "comparison" or .proof.assumptions != 0 or
   .input_sources != .output_sources or $p.status != "proved"
then error("comparison changed the source or left assumptions") else . end |
if $kind == 9 then
    if (.item != "retry::bulk" or .as != "retry::small" or
        $p.method != "exhaustive-allocations-v1" or $p.allocation != "all" or
        ($p | contains({
            inputs:88, paths:264, max_queries:2, allocation_errors:88,
            multiple_failure_paths:88, output_rows:176, coordinates:176}) | not)
        or $p.domain != $domain[0]) then error("incomplete allocation proof") else
        {byte_values_per_schedule:256} end
else
    if .item != "pairs::split" or .as != "pairs::joined" or $p.domain != "all" or
       $p.teacher_digest == $p.candidate_digest or $p.candidate_fusions != []
    then error("expected a strict comparison between distinct implementations") else . end |
    if $failures and ($p.allocation != "all" or $p.teacher_elided_reservations != 2
                      or $p.candidate_elided_reservations != 1)
    then error("expected the proof to account for all reservations") else . end |
    if $kind == 6 then
        (if $perfect then 2 else 1 end) as $levels |
        $p.teacher_fusions[0] as $s |
        if $reserve then
            if $p.method != "core-allocation-v1" or $p.teacher_fusions != []
            then error("expected an allocation-only comparison") else . end
        elif ($p.method != "core-nested-fusion-v1" or ($p.teacher_fusions|length) != 1 or
              $s.depth != 2 or $s.loops != 2 or $s.accumulators != 2 or
              ($s.levels // 1) != $levels or $s.bounds_checks != 2 * $levels)
        then error("incorrect nested fusion site") else . end |
        {perfect_nests:$perfect, reserve_only:$reserve}
    else
        ({function:0,first_loop:0,loops:2,accumulators:1,dependencies:1,
          bounds_checks:3,array_limit:4096} + (if $kind == 8 then {} else {depth:2} end)) as $site |
        if $p.method != "core-dependent-fusion-v1" or $p.teacher_fusions != [$site]
        then error("incorrect producer-consumer fusion site") else {flat:($kind == 8)} end
    end + {byte_pairs_per_schedule:65536,failure_injection:$failures}
end
