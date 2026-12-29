# Include non-helper events at earlier ordinals and calls with two
# different helper requests in the same decoder.
def name($k):
    if $k<40 then "CheckMOPSEnabled"
    elif $k<67 then "AdvSIMDExpandImm"
    elif $k<78 then "DecodeBitMasks"
    elif $k<86 then "AArch64_CheckSystemAccess"
    else "AArch64_SystemAccessTrap" end;
def arity($k):
    if $k<40 then 0 elif $k<67 then 3 elif $k<78 then 5
    elif $k<86 then 7 else 2 end;
def site($k;$i):
    name($k) as $name |
    [range(arity($k)) | if $k>=86 and .==1 then "UInt(0x18)" else ((.+1)|tostring) end] as $xs |
    [if $name=="DecodeBitMasks" then "&zresult" else empty end,
     (if $k<40 then "UNIT" else ($xs[]|"z"+.) end)] as $ys |
    ($name+"("+($xs|join(", "))+")") as $v |
    ("z"+$name+"("+($ys|join(", "))+");") as $w |
    [[$k+10,$k+20,[],["helper",$name,$i]],
     [[$name,$v,$k+10],[$name,$w,$k+20]]];
[range(3909) as $k |
    (if $k<86 then [site($k;1),(if $k>=84 then site($k+2;2) else empty end)] else [] end) as $sites |
    ["dec\($k)",[[0,0,[],["compatible"]]]+($sites|map(.[0])),[null]+($sites|map(.[1]))]]
