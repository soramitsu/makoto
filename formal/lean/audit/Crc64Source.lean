import Makoto.Crc64Fold
import Makoto.NativeLoops
import Makoto.SourceAudit
import Lean

open Lean

/- Source correspondence for the literal coefficient declarations used by the
native folding kernel. An edit to a C value, lane order, or operand selection
must agree with the polynomial identities before the formal gate passes. -/
private def nativeCrcSource := include_str "../../../crates/makoto-cgen/src/crc64.c"

private def deferredCopy := include_str "../../../crates/makoto-cgen/src/copy_crc.c"

private def cWord (w : Makoto.Crc64.Word) : String :=
  let digits := Nat.toDigits 16 w.toNat
  "UINT64_C(0x" ++ String.ofList (List.replicate (16 - digits.length) '0' ++ digits) ++ ")"

private def cPair (a b : Makoto.Crc64.Word) : String :=
  "{" ++ cWord a ++ "," ++ cWord b ++ "}"

namespace Makoto.Crc64Short

open Makoto.Crc64
open Makoto.Crc64Fold
open Makoto.NativeLoops.Suffix (move)

/-- The read windows and both nonzero shifts used by the short hardware path. -/
theorem access_bounds (n : Nat) (lo : 8 ≤ n) (hi : n < 16) :
    let extra := n - 8
    8 ≤ n ∧ extra + 8 = n ∧
      (extra ≠ 0 → 0 < extra * 8 ∧ extra * 8 < 64 ∧ 0 < 64 - extra * 8 ∧ 64 - extra * 8 < 64) := by
  dsimp only
  omega

/-- The two original-word stores implement one exact copy. They cover the
destination, agree on the overlap, and leave memory outside it alone. -/
theorem overlap_copy {Byte : Type} (m : Nat → Byte) (s d n : Nat)
    (lo : 8 ≤ n) (hi : n < 16) (disjoint : s+n ≤ d ∨ d+n ≤ s) :
    let extra := n-8
    move (move m s d 8) (s+extra) (d+extra) 8 = move m s d n := by
  dsimp only
  funext i
  simp only [move]
  by_cases tail : d+(n-8) ≤ i ∧ i < d+(n-8)+8
  · rw [if_pos tail, if_pos (show d ≤ i ∧ i < d+n by omega)]
    have index : s+(n-8)+(i-(d+(n-8))) = s+(i-d) := by omega
    rw [index, if_neg (show ¬(d ≤ s+(i-d) ∧ s+(i-d) < d+8) by omega)]
  · by_cases head : d ≤ i ∧ i < d+8
    · rw [if_neg tail, if_pos head, if_pos (show d ≤ i ∧ i < d+n by omega)]
    · rw [if_neg tail, if_neg head, if_neg (show ¬(d ≤ i ∧ i < d+n) by omega)]

/-- ARM64 uses the overlapping lane for 9–15 bytes. Exactly eight bytes
use one Barrett reduction. Other folding targets continue byte by byte. -/
def shortFold (overlap : Bool) (bytes : List (BitVec 8)) (state : Word) : Word :=
  let first := little (bytes.take 8) ^^^ state
  let extra := bytes.length - 8
  if overlap && extra != 0 then
    let bits := extra * 8
    let last := little (bytes.drop extra) ^^^ (state >>> bits)
    finish (first <<< (64-bits)) last
  else
    (bytes.drop 8).foldl byteUpdate (barrettLow first)

theorem shortFold_word (bytes : List (BitVec 8)) (state : Word) (exactWord : bytes.length = 8) :
    shortFold true bytes state = barrettLow (little (bytes.take 8) ^^^ state) := by
  simp [shortFold, exactWord, List.drop_of_length_le (by omega : bytes.length ≤ 8)]

theorem shortFold_correct (overlap : Bool) (bytes : List (BitVec 8)) (state : Word)
    (minLength : 8 ≤ bytes.length) (maxLength : bytes.length < 16) :
    shortFold overlap bytes state = bytes.foldl byteUpdate state := by
  have head := List.length_take_of_le minLength
  unfold shortFold
  dsimp only
  split
  · let front := bytes.take 8
    let tail := bytes.drop 8
    let a := front.take tail.length
    let b := front.drop tail.length
    have whole : front ++ tail = bytes := List.take_append_drop _ _
    have first : a ++ b = front := List.take_append_drop _ _
    have frontLength : front.length = 8 := head
    have tailLength : tail.length = bytes.length-8 := List.length_drop
    have fit : tail.length < 8 := by omega
    have last : bytes.drop (bytes.length-8) = b ++ tail := by
      rw [← tailLength, ← whole, List.drop_append_of_le_length (by omega : tail.length ≤ front.length)]
    have aLength : tail.length = a.length := by simp [a, front, head, Nat.min_eq_left (by omega : tail.length ≤ 8)]
    have result := overlap_finish a b tail state
      (by simpa only [← List.length_append, first] using head) aLength fit
    rw [last, ← show 8 * tail.length = (bytes.length - 8) * 8 by omega]
    simpa only [first, whole] using result
  · have barrett := barrett_correct ((little (bytes.take 8) ^^^ state).setWidth 128)
    have high : hi ((little (bytes.take 8) ^^^ state).setWidth 128) = 0#64 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i _
      simp [hi, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth]
    have low : lo ((little (bytes.take 8) ^^^ state).setWidth 128) =
        little (bytes.take 8) ^^^ state := by simp [lo]
    simp only [high, low, BitVec.zero_xor] at barrett
    rw [barrett]
    symm
    calc
      _ = (bytes.take 8 ++ bytes.drop 8).foldl byteUpdate state :=
        congrArg (List.foldl byteUpdate state) (List.take_append_drop 8 bytes).symm
      _ = _ := by rw [List.foldl_append, seeded_word (bytes.take 8) (by omega), head, BitVec.xor_comm state]

run_cmd do
  for name in [``access_bounds, ``overlap_copy, ``shortFold_word, ``shortFold_correct] do
    for dep in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains dep do
        throwError "{name} depends on disallowed dependency {dep}"

end Makoto.Crc64Short

run_cmd do
  let source := Makoto.SourceAudit.cTokens nativeCrcSource
  let once := fun (content s : String) => do
    unless (content.splitOn s).length == 2 do
      throwError "expected exactly one CRC source correspondence: {s}"
  let requireOnce := once source
  let eightBytes := (List.range 8).map fun i =>
    "(uint64_t)p[" ++ toString i ++ "]" ++ (if i == 0 then "" else "<<" ++ toString (i*8))
  let byteBasis := (List.range 8).map fun i => cWord (Makoto.Crc64.advance 8 (BitVec.twoPow 64 i))
  requireOnce ("uint64_tmk_crc64_byte[256]={MK_CRC64_ROW(" ++ String.intercalate "," byteBasis ++ ")};")
  requireOnce ("uint64_tmk_crc64_tail(uint64_tstate,constuint8_t*p,size_tn,uint8_t*dst){" ++
    "for(size_ti=0;i<n;++i){uint8_tbyte=p[i];if(dst)dst[i]=byte;" ++
    "state=(state>>8)^mk_crc64_byte[(uint8_t)(state^byte)];}returnstate;}")
  requireOnce ("uint64_tmk_crc64_word(constuint8_t*p){return" ++ String.intercalate "|" eightBytes ++ ";}")
  requireOnce ("uint64_tmk_crc64_load_word(constuint8_t*p,uint8_t*dst){uint64_tword=mk_crc64_word(p);" ++
    "if(dst)__builtin_memcpy(dst,&word,sizeof(word));returnword;}")
  requireOnce ("#if!defined(MK_CRC64_TEST_PORTABLE)&&defined(__clang__)&&defined(__aarch64__)&&" ++
    "defined(__ARM_FEATURE_AES)&&__BYTE_ORDER__==__ORDER_LITTLE_ENDIAN__" ++
    "#defineMK_CRC64_FOLD1#defineMK_CRC64_REQUIRED1")
  requireOnce ("uint64_tmk_crc64_update(uint64_tstate,constuint8_t*data,size_tlen,uint8_t*dst){" ++
    "#ifdefMK_CRC64_FOLDif(len>=8#ifndefMK_CRC64_REQUIRED&&__builtin_cpu_supports(\"pclmul\")#endif){" ++
    "returndst?mk_crc64_copy_blocks(state,data,len,dst):mk_crc64_read_blocks(state,data,len);}")
  let finalCoefficient := "constmk_crc64_blockk127={" ++ cWord Makoto.Crc64Fold.foldToWord ++ ",0};"
  let finalFold := "mk_crc64_blockvalue=mk_crc64_mul_low(first,k127)^(mk_crc64_block){first[1],0};"
  let shortFold :=
    "mk_crc64_blocks(uint64_tstate,constuint8_t*restrictp,size_tn,uint8_t*restrictdst){" ++
    "if(n<16){uint64_thead=mk_crc64_load_word(p,dst)^state;size_textra=n-8;" ++
    "#ifdefined(__aarch64__)if(!extra)returnmk_crc64_reduce((mk_crc64_block){head,0});" ++
    "unsignedbits=(unsigned)extra*8;uint64_ttail=mk_crc64_load_word(p+extra,dst?dst+extra:NULL)^(state>>bits);" ++
    "mk_crc64_blockfirst={head<<(64-bits),tail};" ++ finalCoefficient ++ finalFold ++
    "returnmk_crc64_reduce(value);#elsereturnmk_crc64_tail(mk_crc64_reduce((mk_crc64_block){head,0})," ++
    "p+8,extra,dst?dst+8:NULL);#endif}"
  let [before, after] := source.splitOn shortFold
    | throwError "expected one CRC short fold with checked overlapping windows and seed"
  let requireLongOnce := once (before ++ after)
  let table := Makoto.Crc64.hardwarePairs
  let pairAt := fun (width : Nat) => do
    let some (_, lo, hi) := table.find? (fun e => e.1 == width)
      | throwError "no certified pair for {width} blocks"
    pure (cPair lo hi)
  for (label, width) in [("step",1), ("stride2",2), ("stride4",4), ("stride",8), ("stride16",16)] do
    let decl := "constmk_crc64_block" ++ label ++ "="
    requireOnce decl
    requireOnce (decl ++ (← pairAt width) ++ ";")
  let merge ← [7,6,5,4,3,2,1].mapM pairAt
  requireOnce ("constmk_crc64_blockmerge[7]={" ++ String.intercalate "," merge ++ "};")
  requireOnce "returnmk_crc64_mul_low(a,k)^mk_crc64_mul_high(a,k);"
  -- Carry the unfinalized prefix register through every choice of suffix kernel.
  requireOnce "uint64_tstate=mk_crc64_update(UINT64_MAX,prefix,prefix_len,NULL);return~mk_crc64_update(state,src,len,dst);"
  requireOnce "return~mk_crc64_update(UINT64_MAX,data,len,dst);"
  requireOnce "returnmk_crc64_blocks(state,p,n,NULL);"
  requireOnce "returnmk_crc64_blocks(state,p,n,dst);"
  requireOnce "returnmk_crc64_tail(state,data,len,dst);"
  requireOnce "returnmk_crc64_portable(state,data,len,dst);"
  requireOnce "uint64_tlanes[4]={state};"
  requireOnce "mk_crc64_blockfirst=mk_crc64_load(p,dst,0)^(mk_crc64_block){state,0};"
  -- Match the short first lane, its full-word shift case, and both updated
  -- cursors to the alignment and tail identities in Crc64Fold.
  requireOnce ("size_thead=16;if(n%16>=8){head=n%16;unsignedshift=(unsigned)(16-head)*8;" ++
    "first=shift==64?(mk_crc64_block){0,first[0]}:" ++
    "(mk_crc64_block){first[0]<<shift,(first[1]<<shift)^(first[0]>>(64-shift))};}" ++
    "p+=head;if(dst)dst+=head;n-=head;")
  requireOnce ("if(n>=112){mk_crc64_blocklanes[8];lanes[0]=first;" ++
    "for(size_ti=1;i<8;++i)lanes[i]=mk_crc64_load(p,dst,16*(i-1));" ++
    "p+=112;if(dst)dst+=112;n-=112;")
  requireOnce "if(n>=128){mk_crc64_blockhigh[8];"
  requireOnce ("for(size_ti=0;i<8;++i)high[i]=mk_crc64_load(p,dst,16*i);" ++
    "p+=128;if(dst)dst+=128;n-=128;")
  requireOnce "for(size_ti=0;i<8;++i)lanes[i]=mk_crc64_fold(lanes[i],stride)^high[i];"
  requireOnce "for(size_ti=0;i<4;++i)lanes[i]=mk_crc64_fold(lanes[i],stride4)^lanes[i+4];"
  requireOnce "for(size_ti=0;i<2;++i)lanes[i]=mk_crc64_fold(lanes[i],stride2)^lanes[i+2];"
  requireOnce "first=mk_crc64_fold(lanes[0],step)^lanes[1];"
  requireOnce "first=lanes[7];for(size_ti=0;i<7;++i)first^=mk_crc64_fold(lanes[i],merge[i]);"
  requireOnce "__builtin_neon_vmull_p64(a[0],b[0])"
  requireOnce "__builtin_neon_vmull_p64(a[1],b[1])"
  requireOnce "__builtin_ia32_pclmulqdq128((mk_crc64_x86_words)a,(mk_crc64_x86_words)b,0x00)"
  requireOnce "__builtin_ia32_pclmulqdq128((mk_crc64_x86_words)a,(mk_crc64_x86_words)b,0x11)"
  requireOnce ("mk_crc64_try_copy(uint8_t*dst,constuint8_t*src,size_tlen,uint64_t*sum){if(len){" ++
    "if(!dst||!src)return0;uintptr_td=(uintptr_t)dst,s=(uintptr_t)src;" ++
    "if((d>=s?d-s:s-d)<len)return0;}*sum=mk_crc64_xz_copy(dst,src,len);return1;}")
  -- One local holds the original eight little-endian blocks for both consumers.
  requireOnce ("mk_crc64_fold8(mk_crc64_blocklanes[8],mk_crc64_blockstride,constuint8_t*p,uint8_t*dst){" ++
    "mk_crc64_blockwords[8];__builtin_memcpy(words,p,sizeofwords);if(dst){" ++
    "__atomic_signal_fence(__ATOMIC_ACQ_REL);__builtin_memcpy(dst,words,sizeofwords);}" ++
    "for(size_ti=0;i<8;++i)lanes[i]=mk_crc64_fold(lanes[i],stride)^words[i];}")
  requireOnce ("while(n>=256){mk_crc64_fold8(lanes,stride16,p,dst);" ++
    "mk_crc64_fold8(high,stride16,p+128,dst?dst+128:NULL);" ++
    "p+=256;if(dst)dst+=256;n-=256;}")
  for (label, width, test) in [("stride",8,"while"), ("stride4",4,"if"), ("stride2",2,"if")] do
    let loop := test ++ "(n>=" ++ toString (16 * width) ++ "){for(size_ti=0;i<" ++ toString width ++ ";++i)"
    requireOnce (loop ++ "lanes[i]=mk_crc64_fold(lanes[i]," ++ label ++ ")^mk_crc64_load(p,dst,16*i);")
  requireOnce "first=mk_crc64_fold(first,step)^mk_crc64_load(p,dst,0);"

  for (label, value) in [("reciprocal", Makoto.Crc64Fold.reciprocal),
      ("polynomial", Makoto.Crc64Fold.reductionPolynomial)] do
    requireOnce ("constmk_crc64_block" ++ label ++ "={" ++ cWord value ++ ",0};")
  requireOnce "mk_crc64_blockq=mk_crc64_mul_low(value,reciprocal);"
  requireOnce "returnvalue[1]^q[0]^mk_crc64_mul_low(q,polynomial)[1];"
  requireLongOnce (finalCoefficient ++ finalFold)
  requireOnce "returnmk_crc64_tail(mk_crc64_reduce(value),p,n,dst);"

  let deferred := Makoto.SourceAudit.cTokens deferredCopy
  for guard in [
      "mk_hold_copy(mk_pending_copy*p,uint8_t*dst,constuint8_t*src,size_tlen){uintptr_ta=(uintptr_t)dst,b=(uintptr_t)src;" ++
        "if(!len||(a<b?b-a:a-b)<len)return0;*p=(mk_pending_copy){dst,src,len};return1;}",
      "size_tprefix=len-p->len;if(p->dst!=in+prefix||(uintptr_t)out-(uintptr_t)in>prefix)return0;" ++
        "uintptr_tdst=(uintptr_t)out,src=(uintptr_t)p->src;" ++
        "if(src<dst?dst-src<p->len:src-dst<len)return0;__builtin_memmove(out,in,prefix);p->dst=out+prefix;return1;}",
      "if(p->len&&p->len<=len&&data+(len-p->len)==p->dst){size_tcount=p->len;p->len=0;" ++
        "returnmk_crc64_prefix_copy(data,len-count,p->src,count,p->dst);}"] do
    unless (deferred.splitOn guard).length == 2 do
      throwError "expected deferred CRC copy range guard: {guard}"
