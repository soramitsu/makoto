.[0] as [$record,$alias,$left,$right] |
"zdecode_example" as $f | "zexecute_example" as $t |
[
  [[$f,0,$t],[$f,1,$t]], [[false],[false]],
  [[$f,$t,[[["128"],["INT64_C(128)"],[]],[["256"],["INT64_C(256)"],[]]],[],
    $t,[["128"],["256"]],"()","()",[],[],[],"unit zgsz31",
    [["zu",$t,"INT64_C(128)"],["zu",$t,"INT64_C(256)"]],0,$record,
    [[3,"assert(constraint(8 == 8))"]],[[18,false]],$left,$right,null]]
]
