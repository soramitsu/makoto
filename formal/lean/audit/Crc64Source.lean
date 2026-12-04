import Makoto.Crc64Fold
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

run_cmd do
  let source := Makoto.SourceAudit.cTokens nativeCrcSource
  let requireOnce := fun (s : String) => do
    unless (source.splitOn s).length == 2 do
      throwError "expected exactly one CRC source correspondence: {s}"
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
  requireOnce "returndst?mk_crc64_copy_blocks(state,data,len,dst):mk_crc64_read_blocks(state,data,len);"
  requireOnce "returnmk_crc64_blocks(state,p,n,NULL);"
  requireOnce "returnmk_crc64_blocks(state,p,n,dst);"
  requireOnce "returnmk_crc64_tail(state,data,len,dst);"
  requireOnce "returnmk_crc64_portable(state,data,len,dst);"
  requireOnce "uint64_tlanes[4]={state};"
  requireOnce "mk_crc64_blockvalue={mk_crc64_load_word(p,dst)^state,0};"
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

  for (label, value) in [("k127", Makoto.Crc64Fold.foldToWord),
      ("reciprocal", Makoto.Crc64Fold.reciprocal), ("polynomial", Makoto.Crc64Fold.reductionPolynomial)] do
    requireOnce ("constmk_crc64_block" ++ label ++ "={" ++ cWord value ++ ",0};")
  requireOnce "mk_crc64_blockq=mk_crc64_mul_low(value,reciprocal);"
  requireOnce "returnvalue[1]^q[0]^mk_crc64_mul_low(q,polynomial)[1];"
  requireOnce "mk_crc64_blockvalue=mk_crc64_mul_low(first,k127)^(mk_crc64_block){first[1],0};"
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
