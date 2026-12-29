# Produce compact input records for the Makoto length and predicate checks.
# Cartesian products preserve the order in the declared finite domain.
def domain_rows($d):
    $d.values as $values |
    (if $kind == 4 then [$values[] as $x | $values[] as $y | [$x,$y]]
     elif $kind == 5 then [$values[] | [.]]
     else $values end) as $nodes |
    range(1; $d.max_nodes + 1) as $n |
    [range(0; $n) as $a | range(0; $n) as $b |
      if $kind == 5 then $values[] as $bonus | [$a,$b,$bonus] else [$a,$b] end] as $edges |
    ($nodes | combinations($n)) as $x |
    range(0; $d.max_edges + 1) as $m |
    (if $m == 0 then [] else ($edges | combinations($m)) end) as $links |
    {nodes:$x,edges:[$links[] | .[:2]]} +
    (if $kind == 5 then {edge_features:[$links[] | [.[2]]]}
     elif $kind > 0 then {steps:$d.steps[]} else {} end);

[domain_rows($domain[0])] as $rows |
{training:$training[0],domain:$rows,tree:.model.predicate.tree,
 unseen:([$rows[] as $row | select(($training[0] | index($row)) == null) | 1] | length)}
