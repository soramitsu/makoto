import Makoto.Utf8
import Makoto.Utf8Swar
import Makoto.SourceAudit

open Lean

/- These checks bind the C lane selectors, byte masks, range tests, and stream
   boundaries to Makoto.Utf8. C memory accesses and instruction lowering are
   part of the bootstrap native back end. -/
private def wordSource := include_str "../../../libraries/simdutf8/src/simdutf8.mkt"
private def source := include_str "../../../crates/makoto-cgen/src/utf8.c"

run_cmd do
  let text := Makoto.SourceAudit.cTokens source
  let check := fun (fragment : String) => do
    unless (text.splitOn fragment).length == 2 do
      throwError "expected exactly one native UTF-8 correspondence: {fragment}"
  for d in [1, 2, 3] do
    let lanes := (List.range 16).map fun i => toString (16 + i - d)
    check s!"p{d}=__builtin_shufflevector(prev,b,{String.intercalate "," lanes});"
  check "needs=(p1>=0xc0)|(p2>=0xe0)|(p3>=0xf0);"
  check "continuation=(b&0xc0)==0x80;"
  check "bad_lead=((b&0xfe)==0xc0)|(b>0xf4);"
  check ("bad_second=((p1==0xe0)&(b<0xa0))|((p1==0xed)&(b>=0xa0))|" ++
         "((p1==0xf0)&(b<0x90))|((p1==0xf4)&(b>=0x90));")
  check "return(needs^continuation)|bad_lead|bad_second;"
  check ("while(count>=64){mk_utf8_blockboth=mk_utf8_load(data)|mk_utf8_load(data+16)|" ++
         "mk_utf8_load(data+32)|mk_utf8_load(data+48);" ++
         "if(__builtin_reduce_max(both)>=0x80)break;data+=64;count-=64;}")
  check ("prev={0},errors={0};while(count>=16){mk_utf8_blockb=mk_utf8_load(data);" ++
         "errors|=mk_utf8_errors(prev,b);prev=b;data+=16;count-=16;}")
  check ("tail={0};if(count!=0)__builtin_memcpy(&tail,data,count);" ++
         "errors|=mk_utf8_errors(prev,tail);return__builtin_reduce_max(errors)==0;")
  check ("if(lead<0x80)continue;if(lead<0xc2||lead>0xf4)return0;" ++
         "size_ttail=1u+(lead>=0xe0)+(lead>=0xf0);if(count<tail)return0;")
  check ("if((lead==0xe0&&second<0xa0)||(lead==0xed&&second>=0xa0)||" ++
         "(lead==0xf0&&second<0x90)||(lead==0xf4&&second>=0x90))return0;")
  check ("for(size_ti=0;i<tail;++i)if((data[i]&0xc0)!=0x80)return0;" ++
         "data+=tail;count-=tail;")

  let words := Makoto.SourceAudit.cTokens wordSource
  let wordCheck := fun (s : String) => do
    unless (words.splitOn s).length == 2 do
      throwError "expected exactly one Makoto UTF-8 word correspondence: {s}"
  wordCheck "constUTF8_HIGH:u64=0x8080808080808080;"
  wordCheck "constUTF8_LOW:u64=0x7f7f7f7f7f7f7f7f;"
  wordCheck "letdiff=word^repeated;!(((diff&UTF8_LOW)+%UTF8_LOW)|diff)"
  for d in [1, 2, 3] do
    wordCheck s!"letp{d}=(word<<%{8*d})|(previous>>{64-8*d});"
  wordCheck ("letwant=(p1&(p1<<%1))|(p2&((p2&UTF8_LOW)+%0x2020202020202020))" ++
             "|(p3&((p3&UTF8_LOW)+%0x1010101010101010));lethave=word&!(word<<%1);")
  wordCheck ("letlow=word&UTF8_LOW;letbad_lead=word&(((word<<%1)&!(low+%0x3e3e3e3e3e3e3e3e))" ++
             "|(low+%0x0b0b0b0b0b0b0b0b));")
  wordCheck ("letat_a0=word<<%2;letat_90=at_a0|(word<<%3);letprevious_low=p1&UTF8_LOW;" ++
             "letlong_leads=p1&(previous_low+%0x2020202020202020)&UTF8_HIGH;")
  wordCheck ("letbad_second=iflong_leads==0{0}else{" ++
             "letstarts_range=equal_byte(p1&0xefefefefefefefef,0xe0e0e0e0e0e0e0e0);" ++
             "letbelow_min=starts_range&!(at_a0|((p1&word)<<%3));" ++
             "letf4_or_higher=p1&(previous_low+%0x0c0c0c0c0c0c0c0c);" ++
             "below_min|(equal_byte(p1,0xedededededededed)&at_a0)|(f4_or_higher&at_90)};")
  wordCheck "(((want^have)|bad_lead|bad_second)&UTF8_HIGH)==0"
