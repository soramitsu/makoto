# Feed the same 64 synthetic signatures and 176 calls as count_trials
# through a separate operand table and a complete 11,235-label index.
def columns($r): $r.parameters | map(.[0]);
def operand($r;$vl;$flag):
  columns($r) | map(
    if .=="VL" then ["literal",$vl]
    elif .=="esize" and $r.source!="pred" then ["local_literal",$r.sizes[0]]
    elif .=="ssize" then ["local_literal",$r.width]
    elif .=="is_unsigned" or .=="setflags" then ["local_literal",$flag]
    elif .=="dn" then ["local_name","d"]
    else ["local_name",.] end);
def lengths: [128,256,512,1024,2048];
def tickets:
    [to_entries[] | .key as $i | .value as $r |
      (if columns($r)|index("VL") then lengths else [0] end) | to_entries[] |
      {decoder:("decoder"+($i|tostring)), target:$r.target, call:.key,
       row:operand($r;.value;(($i%2==0)|tostring))}];
def bindings:
    . as $rows | tickets as $sites | ($sites|map(.row)|unique) as $types |
    ($sites|map(.+{id:(.row as $r|$types|map(.==$r)|index(true))})) as $calls |
    ($calls|group_by(.decoder)) as $groups |
    [$rows|map(.+{emitted:.source})] + [
      {rows:$types, complete:($types|map(true)),calls:($groups|map({key:.[0].decoder,value:map(.id)})|from_entries)},
      ($groups|map({key:.[0].decoder,value:{target:.[0].target,calls:map(.call)}})|from_entries),
      (($calls|map([.decoder,.call,.target])) + [range(176;11235)|["other",.,"elsewhere"]]),
      (($calls|map([false,.id])) + [range(176;11235)|[false,0]])];
def sample:
    . as $r | [$r.target,"("+(columns($r)|join(", "))+")","source","compiled",
                $r.parameters,
                (columns($r)|map(. as $k|{key:$k,value:(
                  if $k=="VL" then lengths
                  elif $k=="esize" then $r.sizes
                  elif $k=="ssize" then [$r.width]
                  elif $k=="imm" then [range(1;17)]
                  elif $k=="dn" or $k=="d" then [range(if $r.source=="pred" then 16 else 32 end)]
                  else null end)})|map(select(.value!=null))|from_entries),
                $r.source,[$r.source,25,100]];
.[0] |
if $mode=="bindings" then bindings
elif $mode=="catalog" then
  (map([.target,"a DecodePredCount(x)","b zDecodePredCount(x)"]) +
   [range(64;2573)|[("other"+(.|tostring)),"",""]])|reverse
elif $mode=="samples" then map(sample)
elif $mode=="mutations" then
   map([.source,"DecodePredCount(pat, esize)",
     "if (have_exception) zPSTATE.zC = lt( mult_int(, zis_unsigned); add_bits_int( sub_bits_int( (ze > "])
else [map(.source),map(1400)] end
