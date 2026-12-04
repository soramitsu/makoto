import audit.Norito.Crc16Fold
import Makoto.SourceAudit
import Lean

/-! Check the native implementation against the CRC kernels proved in Lean.
Generate the expected table declarations from its eight basis values per row.
The macro recurrence chooses the low-half image or the image with the next
basis bit set, in increasing array index order. -/
open Lean Norito.Crc16

private def source := include_str "../../../../crates/makoto-cgen/src/crc16.c"
private def hexWord (w : Word) : String :=
  let digits := Nat.toDigits 16 w.toNat
  "0x" ++ String.ofList (List.replicate (4 - digits.length) '0' ++ digits)

run_cmd do
  let c := Makoto.SourceAudit.cTokens source
  let once := fun (s : String) => do
    unless (c.splitOn s).length == 2 do
      throwError "CRC-16 source differs from the checked expression: {s}"
  once "#defineMK_CCITT_B1(s,a)s,(s^a)"
  let names := ["a","b","c","d","e","f","g"]
  for n in [2:8] do
    let prev := "MK_CCITT_B" ++ toString (n-1)
    let args := String.intercalate "," (names.take (n-1))
    let next := names[n-1]!
    once ("#defineMK_CCITT_B" ++ toString n ++ "(s," ++ args ++ "," ++ next ++ ")" ++
      prev ++ "(s," ++ args ++ ")," ++ prev ++ "((s^" ++ next ++ ")," ++ args ++ ")")
  once "#defineMK_CCITT_ROW(a,b,c,d,e,f,g,h){MK_CCITT_B7(0,a,b,c,d,e,f,g),MK_CCITT_B7(h,a,b,c,d,e,f,g)}"
  let rows := (List.range 4).map fun n =>
    let basis := (List.range 8).map fun i => table n (BitVec.twoPow 8 i)
    "MK_CCITT_ROW(" ++ String.intercalate "," (basis.map hexWord) ++ ")"
  once ("staticconstuint16_tmk_ccitt_table[4][256]={" ++ String.intercalate "," rows ++ "};")
  -- Compare every expanded table entry to the bit recurrence in addition to the basis.
  for n in [0:4] do
    for j in [0:256] do
      let parts := (List.range 8).filter fun i => j.testBit i
      let image := parts.foldl (fun s i => s ^^^ table n (BitVec.twoPow 8 i)) 0
      unless image == table n (BitVec.ofNat 8 j) do
        throwError "CRC-16 table mismatch at row {n}, byte {j}"
  once ("mk_ccitt_bytes(uint16_tstate,constuint8_t*data,size_tlen){" ++
    "while(len>=4){state=mk_ccitt_table[3][(state>>8)^data[0]]^mk_ccitt_table[2][(uint8_t)state^data[1]]" ++
    "^mk_ccitt_table[1][data[2]]^mk_ccitt_table[0][data[3]];data+=4;len-=4;}" ++
    "while(len!=0){state=(uint16_t)((uint32_t)state<<8)^mk_ccitt_table[0][(state>>8)^*data++];--len;}returnstate;}")
  once ("mk_ccitt_fold(mk_ccitt_blockv){return(mk_ccitt_block)__builtin_neon_vmull_p64(v[0],0xaefc)" ++
    "^(mk_ccitt_block)__builtin_neon_vmull_p64(v[1],0x650b);}")
  once ("mk_ccitt_fold(mk_ccitt_blockv){constmk_ccitt_wordspowers={0xaefc,0x650b};" ++
    "return(mk_ccitt_block)__builtin_ia32_pclmulqdq128((mk_ccitt_words)v,powers,0x00)" ++
    "^(mk_ccitt_block)__builtin_ia32_pclmulqdq128((mk_ccitt_words)v,powers,0x11);}")
  once "mk_ccitt_reverse(mk_ccitt_blockv){return(mk_ccitt_block){__builtin_bswap64(v[1]),__builtin_bswap64(v[0])};}"
  once ("mk_ccitt_load(constuint8_t*data){mk_ccitt_blocknative;__builtin_memcpy(&native,data,sizeofnative);" ++
    "returnmk_ccitt_reverse(native);}")
  once ("mk_ccitt_blocks(constuint8_t*data,size_tlen){mk_ccitt_blockblock=mk_ccitt_load(data);" ++
    "block[1]^=UINT64_C(0xffff000000000000);data+=16;len-=16;while(len>=16){" ++
    "block=mk_ccitt_fold(block)^mk_ccitt_load(data);data+=16;len-=16;}" ++
    "mk_ccitt_blockwire=mk_ccitt_reverse(block);uint8_tlast[16];__builtin_memcpy(last,&wire,sizeoflast);" ++
    "returnmk_ccitt_bytes(mk_ccitt_bytes(0,last,sizeoflast),data,len);}")
  once "returnmk_ccitt_bytes(UINT16_C(0xffff),data,len);"
  let dispatch := "mk_crc16_ccitt(constuint8_t*data,size_tlen){#ifdefMK_CCITT_HARDWAREif(len>="
  let rest := (c.splitOn dispatch).getD 1 ""
  let digits := String.ofList (rest.toList.takeWhile Char.isDigit)
  let some minBytes := digits.toNat? | throwError "missing hardware size threshold"
  unless minBytes >= 16 do throwError "hardware entry requires one complete block"
  once (dispatch ++ digits ++ "){#ifdefined(__x86_64__)&&!defined(__PCLMUL__)" ++
    "if(__builtin_cpu_supports(\"pclmul\"))#endifreturnmk_ccitt_blocks(data,len);}#endif" ++
    "returnmk_ccitt_bytes(UINT16_C(0xffff),data,len);}")
