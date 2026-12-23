import DualMixSyntax
import DualSliceDecode

/-! Check the signed arithmetic before the allocation switch. The successful
arm computes and checks a fresh pair of indices for each loan. Connected
compares the decoded call sites and bindings with the allocation and loan plans. -/
namespace Makoto.S1.DualMix
open Windows

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

private def window (root dst site : Nat) : Schema.Stmt → Schema.Stmt → Schema.Stmt → Bool
  | ⟨.Let a (.Binary .Add (.Copy 14) (.Const (.Int "0" .Usize))),s,_⟩,
    ⟨.Let b (.Binary .Add (.Copy 15) (.Const (.Int "0" .Usize))),t,_⟩,
    ⟨.RangeCheck ⟨r,[]⟩ (.Copy i) (.Copy j) lo hi,u,_⟩ =>
    r == root && s == site && t == site+1 && u == site+2 &&
    a == dst && b == dst+1 && i == a && j == b && lo == dst+2 && hi == dst+3
  | _,_,_ => false

private def granted : List Schema.Stmt → Bool
  | [a,b,c,d,e,f,g,h,i,⟨.Call none (.Fn 5)
      [.Mut ⟨0,[.Range 20 21]⟩,.Shared ⟨1,[.Range 24 25]⟩,
       .Mut ⟨2,[.Range 28 29]⟩,.Value (.Move 17)] [],17,_⟩] =>
    window 0 18 8 a b c && window 1 22 11 d e f && window 2 26 14 g h i
  | _ => false

private def caller (fill : Schema.Func) : Option Shape := do
  guard (Cross.ordinary "fill" fill && fill.effects == [.Alloc] &&
    fill.decreases.isEmpty && fill.ensures.isEmpty)
  let [⟨0,.RefMut⟩,⟨1,.RefMut⟩,⟨2,.RefMut⟩,⟨3,.Value⟩,⟨4,.Value⟩,
       ⟨5,.Value⟩,⟨6,.Value⟩,⟨7,.Value⟩,⟨8,.Value⟩,⟨9,.Value⟩] := fill.params | none
  let ⟨.Source "p0" 0,.Array (.Int .U8) n,false,false,_⟩ ::
      ⟨.Source "p1" 0,.Array (.Int .U8) m,false,false,_⟩ ::
      ⟨.Source "p2" 0,.Array (.Int .U8) k,false,false,_⟩ ::
      ⟨.Source "start" 0,.Int .I64,false,false,_⟩ ::
      ⟨.Source "x" 0,.Int .U8,false,false,_⟩ :: rest := fill.locals | none
  guard (n == m && m == k && DualSlice.arguments (rest.take 11))
  let ⟨.Temp 0,.Option (.Box (.Int .U8)),false,false,_⟩ ::
      ⟨.Source "z" 0,.Box (.Int .U8),false,false,_⟩ :: temps := rest.drop 11 | none
  guard (temps.length == 12 && temps.zipIdx.all fun
    | (⟨.Temp t,.Int .Usize,false,false,_⟩,j) => t == j+1
    | _ => false)
  let body ← fill.body
  guard (DualSlice.calculations 3 5 (body.take 6))
  let [⟨.Call (some 16) (.Fn 8) [.Value (.Copy 4)] [],6,_⟩,
       ⟨.Switch (.Move 16) [⟨.Bind 1 [some 17],yes⟩,⟨.None,[]⟩],7,_⟩,
       ⟨.Return none,18,_⟩] := body.drop 6 | none
  guard (granted yes)
  let q ← DualSlice.domain n 0 0 3 5 fill.requires
  return ⟨n,q.start,q.step,q.delta,q.finish,q.stride,q.shift⟩

private def inspect (p : Schema.Program) : Option Shape := do
  guard (p.package == "arith" && p.files == ["src/main.mkt","src/main.spec.mkt"] &&
    p.types.isEmpty && p.consts.isEmpty && p.specFns.isEmpty && p.lemmas.isEmpty &&
    p.examples.isEmpty && p.entry == some 7 && p.fns.length == 9)
  guard ((p.fns.take 5).zipIdx.all fun (f,i) => Bridge.builtin i f)
  guard (Chain.signature (← p.fns[5]?) &&
    Bridge.unitEntry (← p.fns[7]?) && Cross.allocator (← p.fns[8]?))
  caller (← p.fns[6]?)

private def Checked (p : Schema.Program) (q : Shape) :=
  q.Bounded ∧ Connected p ∧ Chain.putBody ((p.fns[5]?).bind (·.body)) = true

private instance (p : Schema.Program) (q : Shape) : Decidable (Checked p q) := by
  unfold Checked Connected
  infer_instance

def interpret (p : Schema.Program) : Option Shape := do
  let q ← inspect p
  if Checked p q then some q else none

def decode (j : NativeProof.CoreJson.J) : Option Shape :=
  (Schema.decode j).bind interpret

private theorem checked {p : Schema.Program} {q : Shape} (h : interpret p = some q) :
    Checked p q := by
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp h
  split at ok
  · cases ok
    assumption
  contradiction

theorem helper_body {p : Schema.Program} {q : Shape} (h : interpret p = some q) :
    Chain.putBody ((p.fns[5]?).bind (·.body)) = true := (checked h).2.2

theorem projected {bytes : CoreBytes.Bytes} {q : Shape}
    (source : CoreBytes.Projected bytes decode q) :
    q.Bounded ∧ ∃ p, CoreBytes.Projected bytes Schema.decode p ∧
      interpret p = some q ∧ Connected p := by
  obtain ⟨depth,j,raw,seen⟩ := source
  obtain ⟨p,read,h⟩ := Option.bind_eq_some_iff.mp seen
  exact ⟨(checked h).1,p,⟨depth,j,raw,read⟩,h,(checked h).2.1⟩

end Makoto.S1.DualMix
