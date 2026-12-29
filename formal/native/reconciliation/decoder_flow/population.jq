# Controlled full-sized inventory. The switch in cases.json is the
# decoder used for the six edge and predicate controls. Spread the
# remaining static totals across 3,908 independent functions.
def part($total;$i):
    (($total/3908)|floor) + (if $i < ($total%3908) then 1 else 0 end);

def decoder($j):
    ("zdecode_spec_"+($j|tostring)) as $key |
    part(6082;$j) as $throws |
    part(875;$j) as $assert |
    part(524;$j) as $helpers |
    part(11338-1;$j) as $checks |
    part(11235-2;$j) as $calls |
    (part(52995-3;$j)-$throws-$checks) as $jumps |
    (part(39457-2;$j)-$throws-$checks-$calls+1) as $extra |
    "goto end_block_exception_1;" as $pending |
    "zu = zCheckMOPSEnabled(UNIT);" as $helper |
    "zu = zexecute_q(UNIT);" as $call |
    [ (range($throws) | "if (ztrap) {","zError_Undefined(&zt, UNIT);",$pending,"}"),
      (range($assert) | "zz = sail_assert(zok, \"src/test:1.2-1.3\");"),
      (range($helpers) | $helper),
      (range($checks) | "if (have_exception) {",$pending,"}"),
      (range($extra) | "if (zopen) {","}") ] as $prefix |
    ($prefix|length) as $base |
    ($prefix + [
      (range($calls-1) | "if (ztest) {",$call,"}","else {"),
      $call,(range($calls-1) | "}"),"return zret;",
      (range(part(20180-1;$j)) | "sail_match_failure(UNIT);"),
      (range($jumps) | $pending) ]) as $body |
    ($body+[(range(part(894259-22;$j)-($body|length)-2)|";"),
            "end_block_exception_1: ;","return UNIT;"]) as $lines |
    [ (range($throws) as $i | [["Undefined",""],[["ztrap",4*$i,true]],4*$i+1]),
      (range($assert) | [["assert","zok"],[],4*$throws]),
      (range($helpers) | [["CheckMOPSEnabled",$helper],[],4*$throws+$assert]) ] as $early |
    [ range($calls) as $i |
        [["call",$call],
         [(range($i) as $a | ["ztest",$base+4*$a,false]),
          (if $i+1<$calls then ["ztest",$base+4*$i,true] else empty end)],
         $base+4*$i+(if $i+1<$calls then 1 else 0 end)] ] as $selected |
    [$key,$lines,($early+$selected),$key,
     [false,$calls,[$early[] | [0,.[2],[],
       (if .[0][0]=="Undefined" then ["error","Undefined"]
        elif .[0][0]=="assert" then ["require",0]
        else ["helper","CheckMOPSEnabled",0] end)]],[],null],
     ($lines|join("\n"))];

[.[0],(range(3908) as $j | decoder($j))]
