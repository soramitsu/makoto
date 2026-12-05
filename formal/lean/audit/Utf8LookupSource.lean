import Makoto.Utf8Lookup
import Makoto.SourceAudit

open Lean Makoto.Utf8.Lookup

private def source := include_str "../../../crates/makoto-cgen/src/utf8.c"

run_cmd do
  let text := Makoto.SourceAudit.cTokens source
  let check := fun (fragment : String) => do
    unless (text.splitOn fragment).length == 2 do
      throwError "expected one native UTF-8 classification fragment: {fragment}"
  for (name, values) in [("hi", hi), ("lo", lo), ("cur", cur)] do
    check ("constmk_utf8_block" ++ name ++ "={" ++ String.intercalate "," (values.map toString) ++ "};")
  check "return(mk_utf8_block)__builtin_neon_vqtbl1q_v((signed_block)table,(signed_block)index,48);"
  check ("pair=mk_utf8_lookup(hi,p1>>4)&mk_utf8_lookup(lo,p1&15)&" ++
         "mk_utf8_lookup(cur,b>>4);")
  check "returnpair^((mk_utf8_block)((p2>=0xe0)|(p3>=0xf0))&128);"
