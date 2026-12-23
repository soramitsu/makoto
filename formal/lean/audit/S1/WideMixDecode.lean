import WideMixSyntax

/-! Check the source argument order, helper, range operands, and all
fresh locals. The ordinary call adapter independently recovers the
ordered loans and moved argument from the decoded statements. -/
namespace Makoto.S1.WideMix
open Windows

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

def copies (n : Nat) : List Nat → List Schema.Stmt → Bool
  | [],code => match code with
    | [⟨.Return none,s,_⟩] => s == 2*n+1
    | _ => false
  | j :: js,code => match code with
    | ⟨.BoundsCheck dst (.Const (.Int "0" .Usize)) ⟨a,[]⟩,s,_⟩ ::
      ⟨.Assign ⟨b,[.Index idx]⟩ (.Copy y),t,_⟩ :: tail =>
      dst == n+3+j && a == j && s == 2*j+1 && b == j && idx == dst && y == n+2 &&
        t == s+1 && copies n js tail
    | _ => false

def helperBody (n : Nat) : Option (List Schema.Stmt) → Bool
  | some (⟨.BoundsCheck i (.Const (.Int "0" .Usize)) ⟨0,[]⟩,0,_⟩ ::
      ⟨.Let y (.Load ⟨0,[.Index a]⟩),1,_⟩ ::
      ⟨.BoundsCheck j (.Const (.Int "0" .Usize)) ⟨1,[]⟩,2,_⟩ ::
      ⟨.Let x (.Unbox (.Move z)),3,_⟩ ::
      ⟨.Assign ⟨1,[.Index b]⟩ (.Copy u),4,_⟩ :: tail) =>
    i == n+1 && y == n+2 && a == i && j == n+3 && x == n+4 && z == n && b == j &&
      u == x && copies n (List.range' 2 (n-2)) tail
  | _ => false

private def signature (n : Nat) (f : Schema.Func) : Bool :=
  Cross.ordinary "put" f && f.ensures.isEmpty && f.effects.isEmpty && f.decreases.isEmpty &&
  f.requires.length == n && (f.requires.zipIdx.all fun (r,j) => Cross.need j r) &&
  (match f.params.drop n with | [⟨z,.Value⟩] => z == n | _ => false) &&
  ((f.params.take n).zipIdx.all fun
    | (⟨0,.Ref⟩,0) => true
    | (⟨k,.RefMut⟩,j) => j != 0 && j == k
    | _ => false) &&
  ((f.locals.take n).zipIdx.all fun
    | (⟨.Source name 0,.Slice (.Int .U8),false,false,_⟩,j) => name == "d" ++ toString j
    | _ => false) &&
  match f.locals.drop n with
  | ⟨.Source "z" 0,.Box (.Int .U8),false,false,_⟩ ::
    ⟨.Temp 0,.Int .Usize,false,false,_⟩ :: ⟨.Source "y" 0,.Int .U8,false,false,_⟩ ::
    ⟨.Temp 1,.Int .Usize,false,false,_⟩ :: ⟨.Temp 2,.Int .U8,false,false,_⟩ :: ts =>
    ts.length == n-2 && (ts.zipIdx.all fun
      | (⟨.Temp k,.Int .Usize,false,false,_⟩,j) => k == j+3
      | _ => false)
  | _ => false

private def root : Schema.LocalDecl × Nat → Option Nat
  | (⟨.Source name 0,.Array (.Int .U8) m,false,false,_⟩,i) =>
    if name == "p" ++ toString i then some m else none
  | _ => none

private def endpoint (n : Nat) : Schema.Stmt × Nat → Option Nat
  | (⟨.RangeCheck ⟨r,[]⟩ (.Copy i) (.Const (.Int h .Usize)) lo hi,s,_⟩,j) => do
    guard (r == j && i == n && s == j+2 && lo == slots n j && hi == lo+1)
    Owned.decimal false h
  | _ => none

def caller (fill : Schema.Func) : Option Shape := do
  guard (Cross.ordinary "fill" fill && fill.effects == [.Alloc] &&
    fill.decreases.isEmpty && fill.ensures.isEmpty)
  let n := fill.params.length - 2
  let [⟨i,.Value⟩,⟨x,.Value⟩] := fill.params.drop n | none
  guard (i == n && x == n+1)
  guard ((fill.params.take n).zipIdx.all fun
    | (⟨j,.RefMut⟩,k) => j == k
    | _ => false)
  let sizes ← (fill.locals.take n).zipIdx.mapM root
  let ⟨.Source "i" 0,.Int .Usize,false,false,_⟩ :: ⟨.Source "x" 0,.Int .U8,false,false,_⟩ ::
      ⟨.Temp 0,.Option (.Box (.Int .U8)),false,false,_⟩ ::
      ⟨.Source "z" 0,.Box (.Int .U8),false,false,_⟩ :: ts := fill.locals.drop n | none
  guard (ts.length == 2*n && ts.zipIdx.all fun
    | (⟨.Temp k,.Int .Usize,false,false,_⟩,j) => k == j+1
    | _ => false)
  let [⟨.Call (some opt) (.Fn 8) [.Value (.Copy v)] [],0,_⟩,
       ⟨.Switch (.Move test) [⟨.Bind 1 [some z],yes⟩,⟨.None,[]⟩],1,_⟩,
       ⟨.Return none,last,_⟩] ← fill.body | none
  guard (opt == n+2 && test == opt && v == x && z == n+3 && last == n+3)
  let [⟨.Call none (.Fn 5) args [],site,_⟩] := yes.drop n | none
  guard (site == n+2 && args.length == n+1)
  let ends ← (yes.take n).zipIdx.mapM (endpoint n)
  return ⟨sizes,ends,← Multi.upper n fill.requires⟩

private def inspect (p : Schema.Program) : Option Shape := do
  guard (p.package == "arith" && p.files == ["src/main.mkt","src/main.spec.mkt"] &&
    p.types.isEmpty && p.consts.isEmpty && p.specFns.isEmpty && p.lemmas.isEmpty &&
    p.examples.isEmpty && p.entry == some 7 && p.fns.length == 9)
  guard ((p.fns.take 5).zipIdx.all fun (f,i) => Bridge.builtin i f)
  let q ← caller (← p.fns[6]?)
  guard (signature q.n (← p.fns[5]?) &&
    Bridge.unitEntry (← p.fns[7]?) && Cross.allocator (← p.fns[8]?))
  return q

def Checked (p : Schema.Program) (q : Shape) :=
  q.Bounded ∧ Connected p q ∧ helperBody q.n ((p.fns[5]?).bind (·.body)) = true

private instance (p : Schema.Program) (q : Shape) : Decidable (Checked p q) := by
  unfold Checked Connected
  infer_instance

def interpret (p : Schema.Program) : Option Shape := do
  let q ← inspect p
  if Checked p q then some q else none

def decode (j : NativeProof.CoreJson.J) : Option Shape :=
  (Schema.decode j).bind interpret

theorem checked {p : Schema.Program} {q : Shape} (h : interpret p = some q) :
    Checked p q := by
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp h
  split at ok
  · cases ok
    assumption
  contradiction

theorem decoded_ranges {p : Schema.Program} {q : Shape} (h : interpret p = some q) :
    (p.fns[6]?).bind caller = some q := by
  obtain ⟨_,read,ok⟩ := Option.bind_eq_some_iff.mp h
  split at ok
  · cases ok
    unfold inspect at read
    simp only [Bind.bind,Option.bind_eq_some_iff] at read
    obtain ⟨_,_,_,_,fill,at6,d,args,_,_,_,_,_,_,_,_,result⟩ := read
    cases result
    exact Option.bind_eq_some_iff.mpr ⟨fill,at6,args⟩
  contradiction

theorem projected {bytes : CoreBytes.Bytes} {q : Shape}
    (source : CoreBytes.Projected bytes decode q) :
    q.Bounded ∧ ∃ p, CoreBytes.Projected bytes Schema.decode p ∧
      interpret p = some q ∧ Connected p q := by
  obtain ⟨depth,j,raw,seen⟩ := source
  obtain ⟨p,read,h⟩ := Option.bind_eq_some_iff.mp seen
  exact ⟨(checked h).1,p,⟨depth,j,raw,read⟩,h,(checked h).2.1⟩

end Makoto.S1.WideMix
