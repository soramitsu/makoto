def sizes: [8,16,32,64];
def lengths: [128,256,512,1024,2048];
def names($op):
    if $op=="count" then ["d","esize","imm","pat"]
    elif $op=="pred" then ["VL","d","esize","pat","setflags"]
    elif $op=="qadd" or $op=="qsub" then ["dn","esize","imm","pat","ssize","is_unsigned"]
    else ["VL","dn","esize","imm","pat"] + if ($op|contains("q")) then ["is_unsigned"] else [] end
    end;
def classes:
    (sizes[] as $w | ["count",[$w],64]),
    (["add","sub"][] as $op | sizes[] as $w | [$op,[$w],64]),
    (["qadd","qsub"][] as $op | sizes[] as $w | [32,64][] as $b | range(2) | [$op,[$w],$b]),
    (["zadd","zsub"][] as $op | sizes[1:][] as $w | [$op,[$w],64]),
    (["zqadd","zqsub"][] as $op | sizes[1:][] as $w | range(2) | [$op,[$w],64]),
    (range(2) | ["pred",sizes,64]);
def rows: [classes] | to_entries | map(.key as $i | .value as $r |
    {source:$r[0],sizes:$r[1],width:$r[2],target:("zcount"+($i|tostring)),
     parameters:(names($r[0]) | map([.,[],null,"uint64_t z"+.]))});
def banks: [lengths[] as $v | sizes[] as $w |
    [$v,$w,[range(32) | (if .==31 then ($v/$w) else ((.*7)%(1+$v/$w)) end) as $n | [$n,$n]]]];
def calls: [ .[] as $r |
    (if (names($r.source) | index("VL"))!=null then lengths else [0] end)[] as $vl |
    [0,"decoder",0,$r.target,0,0,$r.source,$r.source,$vl,
     (if $r.source=="pred" then 0 else $r.sizes[0] end),$r.width,"true"]];
if $mode=="cases" then [rows,banks] else rows | [.,calls] end
