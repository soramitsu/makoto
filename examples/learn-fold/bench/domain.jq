# Enumerate tiny finite fixtures independently of the reported domain.
# Use each tree's JSON structure for held-out membership before projecting
# to a pair of clipped totals. The native oracle checks the generated rows.
def trees($n;$v):
    if $n == 0 then null
    else $v[] as $s | $v[] as $d | range($n) as $left |
        {supply:$s,demand:$d,left:trees($left;$v),right:trees($n-1-$left;$v)}
    end;
def context:
    [(.tree // .) | .. | objects] |
    [([255,(map(.supply)|add)]|min),([255,(map(.demand)|add)]|min)];
def rows:
    context as [$x,$y] |
    if $kind == 7 then $x
    elif $kind == 8 then .steps
    elif $kind == 9 then [.steps,([0,(($x-$y+1)/2|floor)]|max)]|min
    elif $kind == 10 then [0,([.steps,$x-2,9-$y]|min)]|max
    elif $kind == 11 then if $x == 0 then 0 else [.steps,257+$x,300+$y]|min end
    else [.steps,263+3*$x+2*$y]|min end;

. as $domain |
if .kind != "tree" or .max_nodes > 3 or (.values|length) > 4 then error("invalid domain") else . end |
[range(1; .max_nodes+1) as $n | trees($n;$domain.values) as $tree |
    if $kind == 7 then $tree else {tree:$tree,steps:$domain.steps[]} end] as $cases |
($training[0]|map(rows)) as $lengths |
if ($lengths|add) != $fit[0].validation.output_rows then error("training length mismatch") else . end |
($cases|map(rows)|add) as $rows |
(($cases - $training[0])|length) as $unseen |
if $unseen == 0 then error("no held-out trees") else . end |
if $fit[0].equivalence.inputs and
   ($fit[0].equivalence.inputs != ($cases|length) or $fit[0].equivalence.output_rows != $rows)
then error("proof coverage mismatch") else . end |
{leaves:65536,finite_domain:{inputs:($cases|length),unseen:$unseen,output_rows:$rows}}
+ (if $kind == 10 then {predicate_rows_checked:(if $supplied == 1 then 0 else 65536 end)} else {} end) |
if $kind == 12 then
    ($training[0] | map(context) | unique) as $seen |
    ($cases | map(context) | unique) as $held |
    ($seen | flatten | unique) as $trained |
    ($held | flatten | unique) as $tested |
    if ($tested - $trained) != $tested or any($trained[]; . % 2 != 0)
    then error("expected even training totals absent from the proof fixtures") else . end |
    if ($lengths | index(0)) == null or
       (any($training[0][]; .steps > 0 and rows == .steps) | not) or
       (any($training[0][]; rows > 256 and rows < .steps) | not)
    then error("need capped, naturally stopped and empty training sequences") else . end |
    .finite_domain.coordinates = (2 * $rows) |
    . + {training_contexts:$seen,proof_fixture_contexts:$held,boundary_checks:768,
         partial_saturation_checks:1530,native_contexts:{
            total:65536,unseen_in_training:(65536 - ($seen|length)),
            outside_both_fixtures:(65536 - ($seen|length) - ($held|length))}}
else . end
