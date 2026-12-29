def check(ok; message): if ok then . else error(message) end;
.model as $m | .validation as $v | .equivalence as $p | $m.decoder as $decoder |
$counts[0].training as $training | $counts[0].domain as $covered |
$records[0].unseen as $unseen |
(if $kind == 4 then 2 elif $kind == 5 then 3 else 1 end) as $width |
check(.proof.assumptions == 0 and $p.status == "proved" and
      $m.output_length == $length and $m.output_scope == "sequence" and
      $m.output_channels == $width and $m.variable_length and $m.pooling == "clipped-sum";
      "unexpected learned model or unproved comparison") |
check($v.exact == $training.inputs and $v.exact_lengths == $training.inputs and
      $v.exact_coordinates == $training.output_rows * $width and
      $v.empty_outputs == $training.empty_outputs and $unseen > 0;
      "training counts differ from the independent oracle") |
if $kind == 0 then
    check($decoder == {kind:"autoregressive",limit:255,length:{weights:[1],bias:0},
       initial:[{weights:[1],bias:0}],transition:[{weights:[0,1,0],bias:-1}],
       transition_inputs:["context","previous_row","index"]}; "wrong countdown decoder")
elif $kind < 4 then
    check($decoder.kind == "autoregressive" and $decoder.limit == null and $decoder.length == null
      and $decoder.index == "low-byte" and $decoder.initial == [{weights:[1],bias:0}]
      and $decoder.transition == (if $kind == 1 then [{weights:[1,-1,0],bias:0}]
      else [{weights:[0,1,0],bias:-1}] end); "wrong stream decoder")
elif $kind == 4 then
    check($m.node_channels == 2 and $m.hidden_width == 2 and $m.hops == 1; "expected two channel fusion")
else
    check($domain[0] == {kind:"graph",max_nodes:2,max_edges:2,values:[0,3]}; "wrong handoff domain")
end |
if $kind == 1 then
    check($m.count == {source:"steps",scale:1,bias:0}; "wrong stream count")
elif $kind == 2 then
    check($m.stop == {before_emit:true,limit:"steps",channel:0,op:"<=",rhs:{constant:3}}; "wrong stop rule")
elif $kind == 3 or $kind == 4 then
    check($m.predicate.before_emit and $m.predicate.limit == "steps" and
          ($m|has("stop")|not) and ($m|has("count")|not); "wrong predicate protocol")
else . end |
if $scope == "all" or $scope == "all-success" then
    check($p.domain == $scope and $p.teacher_digest != $p.candidate_digest and
        $p.method == ["core-scalar-v1","core-control-v1","core-loop-v1","core-reserve-v1","core-fusion-v1"][$kind];
        "wrong all-input comparison") |
    if $kind == 2 then
        check($p.teacher_unrolls == 1 and $p.teacher_peels == 0 and $p.candidate_peels == 0
          and $p.candidate_unrolls == 0; "missing teacher loop unrolling")
    elif $kind == 4 then
        check(($p.teacher_fusions|length) == 1 and $p.teacher_fusions[0].loops == 2
          and $p.candidate_fusions == []; "missing teacher fusion proof")
    else . end |
    if $scope == "all-success" then
        check($p.allocation == "successful" and $p.observations == "return-values"
          and $p.teacher_reservations == 2 and $p.candidate_reservations == 1;
          "expected explicit successful allocation precondition")
    else . end
else
    check($p.method == "exhaustive-interpreter-v1" and $p.domain == $domain[0]
      and $p.inputs == $covered.inputs and $p.output_rows == $covered.output_rows
      and $p.coordinates == $covered.output_rows * $width; "incorrect finite-domain proof")
end |
{finite_domain:{inputs:$covered.inputs,unseen:$unseen,output_rows:$covered.output_rows}} +
(if $kind == 5 then {vertex_bonus_pairs:65536}
 elif $kind == 4 then {self_loops:65536,predicate_rows_checked:65536,fallback_checks:10}
 else {sender_pairs:65536,fallback_checks:8} +
     (if $kind == 3 then {predicate_rows_checked:256} else {} end)
 end)
