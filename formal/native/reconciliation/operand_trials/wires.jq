def constructors($name;$size): [range($size) | $name+"_"+tostring];
def pair: [.,.];
def patterns($count;$width):
    [range($count) as $i | [range($width) as $j |
        ([0,1,2,3,4,5,6,7,8,9,-2,-3,-4,-5,-6,-7,-8,-9])[($i+$j)%18]]|pair];
{SRType:(["SRType_LSL"]+constructors("SRType";4)),ShiftType:constructors("ShiftType";4),
 ExtendType:constructors("ExtendType";8),FPRounding:constructors("FPRounding";4)} as $e |
[$e,
 {DecodeRegShift:($e.SRType[1:]|map(pair)),DecodeShift:($e.ShiftType|reverse|map(pair)),
  DecodeRegExtend:($e.ExtendType|map(pair)),FPDecodeRM:($e.FPRounding|map(pair)),
  FPDecodeRounding:($e.FPRounding|reverse|map(pair))},
 {A32ExpandImm:patterns(32;32),T32ExpandImm:(patterns(32;32)|reverse),
  VFPExpandImm:(patterns(1;16)+patterns(1;32)+patterns(1;64)),
  AdvSIMDExpandImm0:patterns(32;64),
  AdvSIMDExpandImm1:(patterns(32;64)|reverse|.[31]=("reserved"|pair)),
  AdvSIMDExpandImmblocked:(patterns(32;64)|.[31]=("assertion"|pair))}]
