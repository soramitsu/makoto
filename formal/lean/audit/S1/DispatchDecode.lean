import DispatchDecodePlans
import ForestDecode
import GridDecode

/-! Parse calls, loop entries and checked live-byte tests in source order.
The base used by the continuation is the one from before the fork. -/
namespace Makoto.S1.Dispatch
open Windows

-- Every nonempty node consumes at least one local declaration.
private def readCode (n : Nat) :
    Nat → Nat → Nat → Nat → List Schema.Stmt → Option Code
  | _,_,_,_,[] => some .done
  | fuel+1,index,dst,site,
      ⟨.Call (some opt) (.Fn 8) [.Value (.Copy x)] [],a,_⟩ ::
      ⟨.Switch (.Move test) [⟨.Bind 1 [some z],body⟩,⟨.None,[]⟩],b,_⟩ :: rest => do
    guard (a == site && b == site+1 && x == n+1 && opt == dst && test == opt && z == dst+1)
    let g ← Forest.readSite n index dst site body
    return .call g (← readCode n fuel index (dst+14) (site+12) rest)
  | fuel+1,index,dst,site,init@(⟨.Let _ (.Use (.Copy seed)),_,_⟩) :: loop :: rest => do
    guard (seed == n || seed == n+2)
    let (cap,inner) ← Grid.readLoop seed dst site [init,loop]
    let body ← readCode n fuel dst (dst+3) (site+5) inner
    let more ← readCode n fuel index (dst+3+body.slots) (site+5+body.sites) rest
    return .loop (seed == n+2) cap body more
  | fuel+1,index,dst,site,
      ⟨.Let sum (.Binary .Add (.Copy src) (.Const (.Int o .Usize))),i,_⟩ ::
      ⟨.BoundsCheck slot (.Copy a) ⟨r,[]⟩,j,_⟩ ::
      ⟨.Let value (.Load ⟨root,[.Index b]⟩),k,_⟩ ::
      ⟨.Let flag (.Binary .Lt (.Copy c) (.Const (.Int t .U8))),l,_⟩ ::
      ⟨.If (.Copy f) yes no,m,_⟩ :: rest => do
    guard (i == site && j == i+1 && k == i+2 && l == i+3 && m == i+4)
    guard (src == index && sum == dst && a == sum && slot == dst+1 && b == slot)
    guard (r == root && value == dst+2 && c == value && flag == dst+3 && f == flag)
    let y ← readCode n fuel index (dst+4) (site+5) yes
    let z ← readCode n fuel index (dst+4+y.slots) (site+5+y.sites) no
    let more ← readCode n fuel index (dst+4+y.slots+z.slots) (site+5+y.sites+z.sites) rest
    return .branch r (← Owned.decimal false o) (← Owned.decimal false t) y z more
  | _,_,_,_,_ => none

private inductive Chunk where
  | call | loop | guardByte

private def layout : Code → List Chunk
  | .done => []
  | .call _ more => .call :: layout more
  | .loop _ _ body more => .loop :: (layout body ++ layout more)

  | .branch _ _ _ y z more => .guardByte :: (layout y ++ layout z ++ layout more)

-- Temporary numbers, z shadows and loop ordinals advance independently.
private def localsOK : List Chunk → Nat → Nat → Nat → List Schema.LocalDecl → Bool
  | [],_,_,_,[] => true
  | .call::ms,t,z,d,xs =>
    Grid.armLocals t z (xs.take 14) && localsOK ms (t+13) (z+1) d (xs.drop 14)
  | .loop::ms,t,z,d,⟨.Source n 0,.Int .Usize,false,true,_⟩ ::
      ⟨.Temp a,.Bool,false,false,_⟩ :: ⟨.Temp b,.Int .Usize,false,false,_⟩ :: xs =>
    n == "n" ++ toString d && a == t && b == t+1 && localsOK ms (t+2) z (d+1) xs
  | .guardByte::ms,t,z,d,⟨.Temp i,.Int .Usize,false,false,_⟩ ::
      ⟨.Temp j,.Int .Usize,false,false,_⟩ :: ⟨.Temp k,.Int .U8,false,false,_⟩ ::
      ⟨.Temp l,.Bool,false,false,_⟩ :: xs =>
    i == t && j == t+1 && k == t+2 && l == t+3 && localsOK ms (t+4) z d xs
  | _,_,_,_,_ => false

private def caller (fill : Schema.Func) : Option Shape := do
  guard (Cross.ordinary "fill" fill && fill.effects == [.Alloc] && fill.decreases.isEmpty)
  let n := fill.params.length - 3
  let [⟨i,.Value⟩,⟨x,.Value⟩,⟨j,.Value⟩] := fill.params.drop n | none
  guard (i == n && x == n+1 && j == n+2)
  guard ((fill.params.take n).zipIdx.all fun
    | (⟨a,.RefMut⟩,b) => a == b
    | _ => false)
  let ⟨.Source "i" 0,.Int .Usize,false,false,_⟩ ::
      ⟨.Source "x" 0,.Int .U8,false,false,_⟩ ::
      ⟨.Source "j" 0,.Int .Usize,false,false,_⟩ ::
      locals := fill.locals.drop n | none
  let sizes ← (fill.locals.take n).zipIdx.mapM Grid.root
  let [a,b] := fill.requires | none
  let l ← Multi.upper i [a]
  let m ← Multi.upper j [b]
  let posts ← fill.ensures.mapM (Grid.readPost sizes)
  let body ← fill.body
  let some ⟨.Return none,last,_⟩ := body.getLast? | none
  let code ← readCode n locals.length i (n+3) 0 body.dropLast
  guard (last == code.sites && localsOK (layout code) 0 0 0 locals)
  return ⟨sizes,l,m,code,posts⟩

private def inspect (p : Schema.Program) : Option Shape := do
  guard (p.package == "arith" && p.files == ["src/main.mkt","src/main.spec.mkt"] &&
    p.types.isEmpty && p.consts.isEmpty && p.specFns.isEmpty && p.lemmas.isEmpty &&
    p.examples.isEmpty && p.entry == some 7)
  guard ((p.fns.take 5).zipIdx.all fun (f,i) => Bridge.builtin i f)
  guard (Chain.signature (← p.fns[5]?) && Bridge.unitEntry (← p.fns[7]?))
  guard (Cross.allocator (← p.fns[8]?))
  caller (← p.fns[6]?)

-- Each active guard must admit an independent outcome for the converse
-- proof. A join releases it for the continuation. A loop cut also
-- gives each written root a fresh value for the body.
def Code.independent (active : List Nat) : Code → Bool
  | .done => true
  | .call _ more => more.independent active
  | .loop _ _ body more =>
    body.independent (active.filter fun j => !(body.writes j)) && more.independent active
  | .branch r _ _ y z more =>
    !(active.contains r) && y.independent (r::active) && z.independent (r::active) &&
      more.independent active

private def Checked (p : Schema.Program) (q : Shape) :=
  q.Bounded ∧ p.fns.length = 9 ∧ Connected p q ∧
    Chain.putBody ((p.fns[5]?).bind (·.body)) = true ∧ q.code.independent [] = true

private instance (p : Schema.Program) (q : Shape) : Decidable (Checked p q) := by
  unfold Checked Connected
  infer_instance

def interpret (p : Schema.Program) : Option Shape := do
  let q ← inspect p
  if Checked p q then some q else none

def decode (j : NativeProof.CoreJson.J) : Option Shape :=
  (Schema.decode j).bind interpret

variable {p : Schema.Program} {q : Shape} {raw : CoreBytes.Bytes}

private theorem checked (h : interpret p = some q) : Checked p q := by
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp h
  split at ok
  · rename_i valid
    cases ok
    exact valid
  · contradiction

theorem bounded (h : interpret p = some q) : q.Bounded := (checked h).1

theorem put_body (h : interpret p = some q) :
    Chain.putBody ((p.fns[5]?).bind (·.body)) = true := (checked h).2.2.2.1

theorem independent (h : interpret p = some q) : q.code.independent [] = true :=
  (checked h).2.2.2.2

theorem projected (h : CoreBytes.Projected raw decode q) :
    ∃ p, CoreBytes.Projected raw Schema.decode p ∧ interpret p = some q ∧ p.fns.length = 9 := by
  obtain ⟨depth,j,bytes,ok⟩ := h
  obtain ⟨p,seen,done⟩ := Option.bind_eq_some_iff.mp ok
  exact ⟨p,⟨depth,j,bytes,seen⟩,done,(checked done).2.1⟩

theorem connected (h : CoreBytes.Projected raw decode q) :
    ∃ p, CoreBytes.Projected raw Schema.decode p ∧ interpret p = some q ∧ Connected p q := by
  obtain ⟨p,seen,ok,_⟩ := projected h
  exact ⟨p,seen,ok,(checked ok).2.2.1⟩

namespace Controls

private def sp : Schema.Span := ⟨0,0,1⟩

private def fork (src check read r test site : Nat) : List Schema.Stmt :=
  [⟨.Let 6 (.Binary .Add (.Copy src) (.Const (.Int "2" .Usize))),0,sp⟩,
   ⟨.BoundsCheck 7 (.Copy check) ⟨1,[]⟩,1,sp⟩,
   ⟨.Let 8 (.Load ⟨r,[.Index read]⟩),2,sp⟩,
   ⟨.Let 9 (.Binary .Lt (.Copy 8) (.Const (.Int "17" .U8))),3,sp⟩,
   ⟨.If (.Copy test) [] [],site,sp⟩]

private def parse := readCode 3 4 3 6 0

theorem guard_scopes :
    let test := Code.branch 0 2 10 .done .done .done
    (Code.branch 0 1 20 .done .done test).independent [] = true ∧
    (Code.branch 0 1 20 test .done .done).independent [] = false ∧
    (Code.branch 0 1 20 .done (.loop true 2 test .done) .done).independent [] = false := by
  decide +kernel

theorem guarded_load :
    parse (fork 3 6 7 1 9 4) = some (.branch 1 2 17 .done .done .done) ∧
    parse (fork 5 6 7 1 9 4) = none ∧ parse (fork 3 5 7 1 9 4) = none ∧
    parse (fork 3 6 6 1 9 4) = none ∧ parse (fork 3 6 7 2 9 4) = none ∧
    parse (fork 3 6 7 1 8 4) = none ∧ parse (fork 3 6 7 1 9 3) = none := by
  decide +kernel

end Controls
end Makoto.S1.Dispatch
