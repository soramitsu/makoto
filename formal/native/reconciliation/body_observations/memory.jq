# A rule in place of the symbolic executor. The recorded results come from
# the Python driver with the same rule.
def bad($x): ($x | tostring | contains("bad"));
def project($row): $row as [$tag, [$sail, $c], $args, $_]
  | $args | map(if bad($sail+$c) then "refused program \($tag)" else
      ["⟨\($tag) \(.[0]) \($sail) \($c)⟩", .[1],
       {"X_read": .[1], (if .[0]%10 == 0 then "Mem_set" else "Mem_read" end): .[1]}] end);
def transfer($edit): . as [$c, $_, $w, $simd, $joint, $r, $lse, $dev, $rcpc, $enforced]
  | ($r % (if $joint then 8 else $w end) != 0) as $unaligned
  | if $edit != null and $edit[1] == $c and bad($edit) then "refused transfer"
    elif $edit != null and $edit[1] == $c then [[0,1,true,false]]
    elif $unaligned and $enforced then null
    elif $unaligned | not then [[0,$w,true,$joint]]
    elif $lse and $r+$w <= 16 then [[0,$w,false,$joint]]
    else [range($w) | [.,1,$dev,false]] end;
if $mode == "projections" then map(project(.))
elif $mode == "partitions" then .[1] | map(.[0] as $edit | .[1] | map(transfer($edit)))
else .[2].SCTLR_EL1 as $word | .[1] | map(if bad(.) then "wrong profile" elif $word == 5 then "" else "wrong control" end) end
