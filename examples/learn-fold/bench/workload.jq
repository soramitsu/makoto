(if .balanced == 1 then ((.width + 1) | log2 | round) else .width end) as $depth |
(if .width == 16383 then "dense" elif .width == 131072 then "early" else "sparse" end) as $pattern |
((if .balanced == 1 then "balanced" else "zigzag" end) + " depth \($depth)") as $shape |
(if $kind == 13 then "depth \($depth), \(.output_rows) rows"
 elif $kind >= 3 and $kind <= 5 then "\($target), \($shape)"
 elif $kind == 8 then "\($shape), \(.steps) steps"
 elif $kind >= 9 then (if $pattern == "sparse" then "" else $pattern + " " end) + "\($shape), limit \(.steps)"
 else $shape end) as $name |
$stats[0] + {name:$name,depth:$depth} +
(if $kind == 1 then {nodes_per_tree:.width,trees_per_batch:.cases,repetitions}
 elif $kind == 2 then {trees:.cases}
 elif $kind == 13 then {output_rows,checked_stack_bytes:65536}
 else {nodes_per_tree:.width,trees:.cases,checked_stack_bytes:65536} +
     (if $kind <= 5 then
         {repetitions,output_bytes_per_tree:(if $kind == 3 then 2 elif $kind == 4 then .width else 2*.width end)}
      else {output_rows,max_output_rows,empty_outputs}
         + (if $kind >= 8 then {steps} else {} end)
         + (if $kind == 12 then {pattern:$pattern,contexts:(.contexts|unique)} else {} end)
      end)
 end)
