import ScatterMixSyntax

/-! Check the source argument order, helper, range operands, and all
fresh locals. The ordinary call adapter independently recovers the
ordered loans and moved argument from the decoded statements. -/
namespace Makoto.S1.ScatterMix
open Windows

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

private def argument (f : Schema.Func) (m : Nat) : Schema.Stmt × Nat → Option Arg
  | (⟨.RangeCheck ⟨r,[]⟩ (.Copy i) (.Const (.Int h .Usize)) lo hi,s,_⟩,j) => do
    guard (i == m+j && s == j+2 && lo == slots f.params.length j && hi == lo+1)
    let ⟨⟨.Binary .Le ⟨.Int l,.MathInt,_⟩
      ⟨.Lift ⟨.Local a,.Int .Usize,_⟩,.MathInt,_⟩,.Bool,_⟩,.Inline,_⟩ ← f.requires[2*j]? | none
    guard (i == a)
    let cap ← Multi.upper i [← f.requires[2*j+1]?]
    return ⟨r,← Owned.decimal false l,cap,← Owned.decimal false h⟩
  | _ => none

def caller (fill : Schema.Func) : Option Shape := do
  guard (Cross.ordinary "fill" fill && fill.effects == [.Alloc] &&
    fill.decreases.isEmpty && fill.ensures.isEmpty)
  let n := fill.requires.length / 2
  let m := fill.params.length - (n+1)
  let dst := fill.params.length
  guard (fill.requires.length == 2*n && dst == m+n+1)
  guard ((fill.params.take m).zipIdx.all fun
    | (⟨j,.RefMut⟩,k) => j == k
    | _ => false)
  guard ((fill.params.drop m).zipIdx.all fun
    | (⟨j,.Value⟩,k) => j == m+k
    | _ => false)
  let sizes ← (fill.locals.take m).zipIdx.mapM WideMix.root
  guard (((fill.locals.drop m).take n).zipIdx.all fun
    | (⟨.Source name 0,.Int .Usize,false,false,_⟩,j) => name == "i" ++ toString j
    | _ => false)
  let ⟨.Source "x" 0,.Int .U8,false,false,_⟩ ::
      ⟨.Temp 0,.Option (.Box (.Int .U8)),false,false,_⟩ ::
      ⟨.Source "z" 0,.Box (.Int .U8),false,false,_⟩ :: ts := fill.locals.drop (m+n) | none
  guard (ts.length == 2*n && ts.zipIdx.all fun
    | (⟨.Temp k,.Int .Usize,false,false,_⟩,j) => k == j+1
    | _ => false)
  let [⟨.Call (some opt) (.Fn 8) [.Value (.Copy v)] [],0,_⟩,
       ⟨.Switch (.Move test) [⟨.Bind 1 [some z],yes⟩,⟨.None,[]⟩],1,_⟩,
       ⟨.Return none,last,_⟩] ← fill.body | none
  guard (opt == dst && test == opt && v == m+n && z == dst+1 && last == n+3)
  let [⟨.Call none (.Fn 5) args [],site,_⟩] := yes.drop n | none
  guard (site == n+2 && args.length == n+1)
  return ⟨sizes,← (yes.take n).zipIdx.mapM (argument fill m)⟩

private def inspect (p : Schema.Program) : Option Shape := do
  guard (p.package == "arith" && p.files == ["src/main.mkt","src/main.spec.mkt"] &&
    p.types.isEmpty && p.consts.isEmpty && p.specFns.isEmpty && p.lemmas.isEmpty &&
    p.examples.isEmpty && p.entry == some 7 && p.fns.length == 9)
  guard ((p.fns.take 5).zipIdx.all fun (f,i) => Bridge.builtin i f)
  let q ← caller (← p.fns[6]?)
  guard (WideMix.signature q.n (← p.fns[5]?) &&
    Bridge.unitEntry (← p.fns[7]?) && Cross.allocator (← p.fns[8]?))
  return q

def Checked (p : Schema.Program) (q : Shape) :=
  q.Bounded ∧ Connected p q ∧ WideMix.helperBody q.n ((p.fns[5]?).bind (·.body)) = true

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

end Makoto.S1.ScatterMix
