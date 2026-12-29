import DataCallGuardCode
import DataCallGuardResume

/-! An obligation to resume a caller starts at the actual call and
    follows each nested step. The first visit to its original depth
    reinstates its proof at exactly the saved continuation. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000

variable {p : Program} {sites : List Site} {f g : Func} {b : Budget}
    {s t : State} {d : Change} {c z : Config Window}
    {fr : Raw.Frame Window} {rest : List (Raw.Frame Window)} {i j k : Nat}
    {xs : List Arg} {dst : Option Nat} {gs : List Spec} {body : Block}
    {next : Window} {sp : Spine Window}

theorem stackSaved :
    Saved p sites f b c s (fr::rest) ↔
      Resumes p sites f b c s fr rest.length ∧ Saved p sites f b c s rest := by
  constructor
  · intro held
    exact ⟨held [] fr rest rfl,fun pre y tail eq =>
      held (fr::pre) y tail (by rw [eq];rfl)⟩
  · rintro ⟨head,below⟩ pre y tail eq
    cases pre with
    | nil =>
      simp only [List.nil_append,List.cons.injEq] at eq
      obtain ⟨rfl,rfl⟩ := eq
      exact head
    | cons x pre =>
      exact below pre y tail (List.cons.inj eq).2

theorem continued (held : Saved p sites f b c s c.saved) (height : c.saved.length = s.saved.length)
    (go : Go machine engine p f b c s d) :
    Saved p sites f b (step machine p b d.advice c).state d.data c.saved := by
  intro pre fr tail split n z t path back first
  refine held pre fr tail split (n+1) z t (.more go path) back ?_
  intro r y a earlier prefixPath
  cases prefixPath with
  | here => simp [split] at height; omega
  | more initial prior =>
    have eq := Except.ok.inj (initial.1.symm.trans go.1)
    subst_vars
    exact first _ _ _ (Nat.lt_of_succ_lt_succ earlier) prior

theorem resumed (held : Resumes p sites f b c s fr rest.length)
    (height : rest.length = s.saved.length) : Current p sites fr.fid s.live.store fr.stack :=
  held 0 c s (.here _ _) height.symm (by intros; omega)

theorem ordinaryCall {g : Func} (target : p.fns[k]? = some g) (present : g.body = some body)
    (ok : perform p s (.Call dst (.Fn k) xs gs) = .ok d) :
    call p s dst k xs gs = .ok d ∧ d.advice = {} := by
  simp only [perform,bindOk,mustOk,reqOk] at ok
  obtain ⟨_,_,_,_,ok⟩ := ok
  simp only [reach,bindOk,mustOk,target,Option.some.injEq] at ok
  obtain ⟨_,rfl,ok⟩ := ok
  have plain : opOf g = none := by simp [opOf,present]
  simp only [plain,output,readTarget,present,Option.isSome_some,Bool.true_or,if_true,
    Bool.false_eq_true,if_false] at ok
  refine ⟨ok,?_⟩
  simp only [call,bindOk,mustOk,reqOk,pureOk,Prod.exists] at ok
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,rfl⟩ := ok
  rfl

theorem parked {cross : Bool} (active : Distinct s.live.store i j)
    (left : i ∉ dst.toList ++ xs.flatMap claimed) (right : j ∉ dst.toList ++ xs.flatMap claimed)
    (ok : call p s dst k xs gs = .ok d) (height : rest.length = s.saved.length)
    (top : fr.stack = .block next :: sp) (tail : Tail p sites fr.fid (.unequal i j cross) sp)
    (later : Code p sites fr.fid (.unequal i j cross) (machine.rest next)) :
    Resumes p sites f b z d.data fr rest.length := by
  rw [height]
  intro n y t path back first
  rw [top]
  exact ⟨_,later,Suspension.firstReturn active left right ok path back first,tail⟩

#print axioms stackSaved
#print axioms continued
#print axioms resumed
#print axioms ordinaryCall
#print axioms parked
end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard
