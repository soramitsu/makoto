import DualSliceSyntax
import SignedSliceDecode

/-! Follow each endpoint from separate parameter slots to the checked
conversion. The helper receives exactly the two range-check results. -/
namespace Makoto.S1.DualSlice
open Windows
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

-- In a mixed call the byte to box sits between start and step.
-- Beginning with step the two callers use the same local layout.
def calculations (start step : Nat) : List Schema.Stmt → Bool
  | [⟨.Let m (.Binary .Mul (.Copy x) (.Copy y)),0,_⟩,
     ⟨.Let l (.Binary .Add (.Copy u) (.Copy m')),1,_⟩,
     ⟨.Let n (.Binary .Mul (.Copy z) (.Copy w)),2,_⟩,
     ⟨.Let h (.Binary .Add (.Copy v) (.Copy n')),3,_⟩,
     ⟨.Let a (.Cast (.Copy l') .Usize false),4,_⟩,
     ⟨.Let b (.Cast (.Copy h') .Usize false),5,_⟩] =>
    x == step && y == step+1 && u == start && v == step+2 && z == step+3 && w == step+4 &&
    m == step+5 && m' == m && l == step+6 && l' == l &&
    n == step+7 && n' == n && h == step+8 && h' == h && a == step+9 && b == step+10
  | _ => false

def arguments : List Schema.LocalDecl → Bool
  | [⟨.Source "step" 0,.Int .I64,false,false,_⟩,
     ⟨.Source "delta" 0,.Int .I64,false,false,_⟩,
     ⟨.Source "finish" 0,.Int .I64,false,false,_⟩,
     ⟨.Source "stride" 0,.Int .I64,false,false,_⟩,
     ⟨.Source "shift" 0,.Int .I64,false,false,_⟩,
     ⟨.Source "offset" 0,.Int .I64,false,false,_⟩,
     ⟨.Source "lo" 0,.Int .I64,false,false,_⟩,
     ⟨.Source "span" 0,.Int .I64,false,false,_⟩,
     ⟨.Source "hi" 0,.Int .I64,false,false,_⟩,
     ⟨.Source "a" 0,.Int .Usize,false,false,_⟩,
     ⟨.Source "b" 0,.Int .Usize,false,false,_⟩] => true
  | _ => false

def domain (n v o start step : Nat) (req : List Schema.Clause) : Option Shape := do
  let [a,b,c,d,e,f,g,h,i,j,k,l] := req | none
  return ⟨n,v,o,← SignedSlice.limits start a b,← SignedSlice.limits step c d,
    ← SignedSlice.limits (step+1) e f,← SignedSlice.limits (step+2) g h,
    ← SignedSlice.limits (step+3) i j,← SignedSlice.limits (step+4) k l⟩

private def inspect (p : Schema.Program) : Option Shape := do
  guard (p.package == "arith" && p.files == ["src/main.mkt","src/main.spec.mkt"] &&
    p.types.isEmpty && p.consts.isEmpty && p.specFns.isEmpty && p.lemmas.isEmpty &&
    p.examples.isEmpty && p.entry == some 7 && p.fns.length == 8)
  guard ((p.fns.take 5).zipIdx.all fun (f,i) => Bridge.builtin i f)
  guard (Bridge.unitEntry (← p.fns[7]?))
  let put ← p.fns[5]?
  let fill ← p.fns[6]?
  guard (SignedSlice.ordinary "put" put && SignedSlice.ordinary "fill" fill)
  let (v,o) ← SignedSlice.helper put
  let [⟨0,.RefMut⟩,⟨1,.Value⟩,⟨2,.Value⟩,⟨3,.Value⟩,⟨4,.Value⟩,
       ⟨5,.Value⟩,⟨6,.Value⟩] := fill.params | none
  let ⟨.Source "p" 0,.Array (.Int .U8) n,false,false,_⟩ ::
      ⟨.Source "start" 0,.Int .I64,false,false,_⟩ :: rest := fill.locals | none
  guard (arguments (rest.take 11))
  let [⟨.Temp 0,.Int .Usize,false,false,_⟩,⟨.Temp 1,.Int .Usize,false,false,_⟩] :=
    rest.drop 11 | none
  let body ← fill.body
  guard (SignedSlice.post n o fill.ensures && calculations 1 2 (body.take 6))
  let [⟨.RangeCheck ⟨0,[]⟩ (.Copy 11) (.Copy 12) 13 14,6,_⟩,
       ⟨.Call none (.Fn 5) [.Mut ⟨0,[.Range 13 14]⟩] [],7,_⟩,⟨.Return none,8,_⟩] :=
    body.drop 6 | none
  domain n v o 1 2 fill.requires

def interpret (p : Schema.Program) : Option Shape := do
  let q ← inspect p
  if q.Bounded then some q else none

def decode (j : NativeProof.CoreJson.J) : Option Shape :=
  (Schema.decode j).bind interpret

theorem projected {bytes : CoreBytes.Bytes} {q : Shape}
    (source : CoreBytes.Projected bytes decode q) :
    q.Bounded ∧ ∃ p, CoreBytes.Projected bytes Schema.decode p ∧ interpret p = some q := by
  obtain ⟨depth,j,raw,seen⟩ := source
  obtain ⟨p,checked,h⟩ := Option.bind_eq_some_iff.mp seen
  refine ⟨?_,p,⟨depth,j,raw,checked⟩,h⟩
  obtain ⟨_,_,result⟩ := Option.bind_eq_some_iff.mp h
  split at result
  · cases result
    assumption
  contradiction

end Makoto.S1.DualSlice
