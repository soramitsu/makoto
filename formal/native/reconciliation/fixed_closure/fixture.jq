# Two FPToFixed arms, one out-of-scope arm and two forms per decoder.
def inner($i): "inner\($i)";
def form($i):
    {tag: ($i%40+1), word: (65536+$i), to_float: false,
     width: (if $i<40 then 16 else 32 end),
     count: (if $i<10 or ($i>=40 and $i<60) then 1 else 4 end)};
$plan[0] as $p |
([$p.targets[] | {target:., generated:$caller}] + [{target:"reverse"}]) as $loops |
([range(40) | {family:(if .<32 then "bulk" else "away" end),
              tag:(.+1), inner:inner(.), generated:$decoder}] + [{family:"reverse"}]) as $decode |
[range(80) | form(.)] as $fixed |
($fixed + [{to_float:true}]) as $forms |
{
   parents:[
      {"vector":{"ConcreteVector.lean":"loop", "forms.json":($forms|tojson),
                 "arithmetic.json":($loops|tojson)},
       "vector-bits":{"ConcreteVectorBits.lean":"bits"},
       "vector-decode":{"ConcreteVector.lean":"loop","ConcreteVectorBits.lean":"bits",
                        "ConcreteVectorDecode.lean":"decoder","decoders.json":($decode|tojson)}},
      {ConcreteVector:"loop",ConcreteVectorBits:"bits",ConcreteVectorDecode:"decoder"}
   ],
   bodies: ([$p.targets[] | {key:.,value:"zFPToFixed()"}] +
            [range(40) | {key:inner(.),value:"decode()"}]|from_entries),
   fixed:$fixed,
   sites: ([$decode[] | select(.tag) | {key:(.tag|tostring),value:.inner}]|from_entries)
}
