import SplitMixSyntax
import GridDecode
import SignedSliceDecode

/-! Follow each signed argument through its own checked cast and
index addition. Both countdowns precede the common base calculation.
Each range result belongs to the same root passed to the helper. -/
namespace Makoto.S1.SplitMix
open Windows

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

private def window (root dst site : Nat) : Schema.Stmt → Schema.Stmt → Schema.Stmt → Bool
  | ⟨.Let a (.Binary .Add (.Copy 24) (.Copy l)),s,_⟩,
    ⟨.Let b (.Binary .Add (.Copy 24) (.Copy h)),t,_⟩,
    ⟨.RangeCheck ⟨r,[]⟩ (.Copy i) (.Copy j) lo hi,u,_⟩ =>
    l == 12+2*root && h == l+1 && r == root && s == site && t == site+1 && u == site+2 &&
    a == dst && b == dst+1 && i == a && j == b && lo == dst+2 && hi == dst+3
  | _,_,_ => false

private def granted : List Schema.Stmt → Bool
  | [a,b,c,d,e,f,g,h,i,⟨.Call none (.Fn 5)
      [.Mut ⟨0,[.Range 29 30]⟩,.Shared ⟨1,[.Range 33 34]⟩,
       .Mut ⟨2,[.Range 37 38]⟩,.Value (.Move 26)] [],28,_⟩] =>
    window 0 27 19 a b c && window 1 31 22 d e f && window 2 35 25 g h i
  | _ => false

private def nested (u v : Nat) (body : List Schema.Stmt) : Option Unit := do
  guard ((body.take 6).zipIdx.all fun
    | (⟨.Let dst (.Cast (.Copy src) .Usize false),site,_⟩,i) =>
      dst == i+12 && src == i+6 && site == i
    | _ => false)
  let [init,loop,⟨.Return none,29,_⟩] := body.drop 6 | none
  let (l,outer) ← Grid.readLoop 3 18 6 [init,loop]
  let (m,inner) ← Grid.readLoop 5 21 11 outer
  guard (l == u && m == v)
  let [⟨.Let 24 (.Binary .Add (.Copy 18) (.Copy 21)),16,_⟩,
       ⟨.Call (some 25) (.Fn 8) [.Value (.Copy 4)] [],17,_⟩,
       ⟨.Switch (.Move 25) [⟨.Bind 1 [some 26],yes⟩,⟨.None,[]⟩],18,_⟩] := inner | none
  guard (granted yes)

private def locals : List Schema.LocalDecl → Bool
  | ⟨.Source "i" 0,.Int .Usize,false,false,_⟩ ::
    ⟨.Source "x" 0,.Int .U8,false,false,_⟩ ::
    ⟨.Source "j" 0,.Int .Usize,false,false,_⟩ :: rest =>
    let names := ["a","b","d","e","f","g"]
    (rest.take 6).zipIdx.all (fun
      | (⟨.Source name 0,.Int .I64,false,false,_⟩,i) => names[i]? == some name
      | _ => false) &&
    ((rest.drop 6).take 6).zipIdx.all (fun
      | (⟨.Source name 0,.Int .Usize,false,false,_⟩,i) =>
        (names[i]?).map (fun x => x ++ x) == some name
      | _ => false) &&
    match rest.drop 12 with
    | ⟨.Source "n" 0,.Int .Usize,false,true,_⟩ ::
      ⟨.Temp 0,.Bool,false,false,_⟩ :: ⟨.Temp 1,.Int .Usize,false,false,_⟩ ::
      ⟨.Source "m" 0,.Int .Usize,false,true,_⟩ ::
      ⟨.Temp 2,.Bool,false,false,_⟩ :: ⟨.Temp 3,.Int .Usize,false,false,_⟩ ::
      ⟨.Source "k" 0,.Int .Usize,false,false,_⟩ :: arm => Grid.armLocals 4 0 arm
    | _ => false
  | _ => false

private def caller (fill : Schema.Func) : Option Shape := do
  guard (Cross.ordinary "fill" fill && fill.effects == [.Alloc] &&
    fill.decreases.isEmpty && fill.ensures.isEmpty)
  guard (fill.params.length == 12 && fill.params.zipIdx.all fun
    | (⟨i,.RefMut⟩,j) => i == j && i < 3
    | (⟨i,.Value⟩,j) => i == j && i ≥ 3
    | _ => false)
  let [n0,n1,n2] ← (fill.locals.take 3).zipIdx.mapM Grid.root | none
  guard (locals (fill.locals.drop 3))
  let [p,q,a,b,c,d,e,f,g,h,i,j,k,l] := fill.requires | none
  let u ← Multi.upper 3 [p]
  let v ← Multi.upper 5 [q]
  nested u v (← fill.body)
  return ⟨n0,n1,n2,u,v,← SignedSlice.limits 6 a b,← SignedSlice.limits 7 c d,
    ← SignedSlice.limits 8 e f,← SignedSlice.limits 9 g h,
    ← SignedSlice.limits 10 i j,← SignedSlice.limits 11 k l⟩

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

-- Recover the individual source slots and the checked range results
-- from an accepted program. The spans are unconstrained here.
def RangeSteps (r dst site : Nat) (xs : List Schema.Stmt) :=
  ∃ s t u, xs =
    [⟨.Let dst (.Binary .Add (.Copy 24) (.Copy (12+2*r))),site,s⟩,
     ⟨.Let (dst+1) (.Binary .Add (.Copy 24) (.Copy (12+2*r+1))),site+1,t⟩,
     ⟨.RangeCheck ⟨r,[]⟩ (.Copy dst) (.Copy (dst+1)) (dst+2) (dst+3),site+2,u⟩]

private theorem triple {r dst site : Nat} {x y z : Schema.Stmt}
    (ok : window r dst site x y z = true) : RangeSteps r dst site [x,y,z] := by
  unfold window at ok
  split at ok
  · simp only [Bool.and_eq_true,beq_iff_eq,and_assoc] at ok
    rcases ok with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨_,_,_,rfl⟩
  contradiction

def GrantSteps (xs : List Schema.Stmt) :=
  ∃ a b c span, RangeSteps 0 27 19 a ∧ RangeSteps 1 31 22 b ∧ RangeSteps 2 35 25 c ∧
    xs = a ++ b ++ c ++ [⟨.Call none (.Fn 5)
      [.Mut ⟨0,[.Range 29 30]⟩,.Shared ⟨1,[.Range 33 34]⟩,
       .Mut ⟨2,[.Range 37 38]⟩,.Value (.Move 26)] [],28,span⟩]

private theorem loans {xs : List Schema.Stmt} (ok : granted xs = true) : GrantSteps xs := by
  unfold granted at ok
  split at ok
  · simp only [Bool.and_eq_true] at ok
    exact ⟨_,_,_,_,triple ok.1.1,triple ok.1.2,triple ok.2,rfl⟩
  contradiction

def EndpointFlow (u v : Nat) (body : List Schema.Stmt) :=
  ∃ init loop returnSpan outer yes sumSpan allocSpan testSpan,
    (∀ j < 6, ∃ span, body[j]? =
      some ⟨.Let (j+12) (.Cast (.Copy (j+6)) .Usize false),j,span⟩) ∧
    body.drop 6 = [init,loop,⟨.Return none,29,returnSpan⟩] ∧
    Grid.readLoop 3 18 6 [init,loop] = some (u,outer) ∧
    Grid.readLoop 5 21 11 outer = some (v,
      [⟨.Let 24 (.Binary .Add (.Copy 18) (.Copy 21)),16,sumSpan⟩,
       ⟨.Call (some 25) (.Fn 8) [.Value (.Copy 4)] [],17,allocSpan⟩,
       ⟨.Switch (.Move 25) [⟨.Bind 1 [some 26],yes⟩,⟨.None,[]⟩],18,testSpan⟩]) ∧ GrantSteps yes

private theorem flow {u v : Nat} {body : List Schema.Stmt}
    (ok : nested u v body = some ()) : EndpointFlow u v body := by
  unfold nested at ok
  obtain ⟨_,casts,rest⟩ := Option.bind_eq_some_iff.mp ok
  split at rest
  · rename_i init loop span tail
    obtain ⟨⟨l,outer⟩,left,first⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨⟨m,inner⟩,right,second⟩ := Option.bind_eq_some_iff.mp first
    obtain ⟨_,limits,last⟩ := Option.bind_eq_some_iff.mp second
    have caps : l = u ∧ m = v := by simpa [guard] using limits
    obtain ⟨rfl,rfl⟩ := caps
    split at last
    · rename_i sumSpan allocSpan yes testSpan
      refine ⟨init,loop,span,outer,yes,sumSpan,allocSpan,testSpan,?_,tail,left,right,
        loans (by simpa [guard] using last)⟩
      intro j lt
      have len := congrArg List.length tail
      simp only [List.length_drop,List.length_cons,List.length_nil] at len
      have bound : j < body.length := by omega
      unfold guard at casts
      split at casts
      · rename_i checked
        have atj := List.getElem?_eq_getElem bound
        have cast := List.all_eq_true.mp checked (body[j],j)
          (List.mk_mem_zipIdx_iff_getElem?.mpr (by rw [List.getElem?_take,if_pos lt,atj]))
        split at cast
        · simp only [Bool.and_eq_true,beq_iff_eq] at cast
          rename_i index
          obtain ⟨stmt,rfl⟩ := Prod.mk.inj index
          rw [atj,stmt,cast.1.1,cast.1.2,cast.2]
          exact ⟨_,rfl⟩
        contradiction
      contradiction
    contradiction
  contradiction

theorem endpoint_flow {p : Schema.Program} {q : Shape} (seen : interpret p = some q) :
    ∃ fill body, p.fns[6]? = some fill ∧ fill.body = some body ∧ EndpointFlow q.u q.v body := by
  obtain ⟨_,read,ok⟩ := Option.bind_eq_some_iff.mp seen
  split at ok
  · cases ok
    unfold inspect at read
    simp only [Bind.bind,Option.bind_eq_some_iff] at read
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,fill,site,seen⟩ := read
    unfold caller at seen
    simp only [Bind.bind,Option.bind_eq_some_iff] at seen
    obtain ⟨_,_,_,_,_,_,r⟩ := seen
    split at r
    · simp only [Option.bind_eq_some_iff] at r
      obtain ⟨_,_,args⟩ := r
      split at args
      · simp only [Option.bind_eq_some_iff] at args
        obtain ⟨_,_,_,_,body,source,⟨⟩,yes,_,_,_,_,_,_,_,_,_,_,_,_,given⟩ := args
        cases given
        exact ⟨fill,body,site,source,flow yes⟩
      contradiction
    contradiction
  contradiction

end Makoto.S1.SplitMix
