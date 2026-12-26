import DataCallPlaces

/-! Obligations of one run, by evaluation. A run has one next stack, so a
    finite run meets its obligations if a walk along it finds them met. -/
namespace Makoto.S1.Raw.Full.Calls
open Schema Static
set_option autoImplicit false

variable {p : Program} {f : Func} {b : Budget} {c : Config Window} {s : State} {fid n : Nat} {args : List Value}

/-- The obligation of the call that runs next. -/
def dueNow (p : Program) (c : Config Window) (s : State) : Bool :=
  match c.live.stack with
  | .block w::_ => (machine.fetch w).all fun x => match x.1.kind with
    | .Call _ (.Fn i) args _ => (p.fns[i]?).all fun g => due p g s.live.store args
    | _ => true
  | _ => true

theorem dueNowOk (ok : dueNow p c s = true) : Owes Sound p c s := by
  intro w k x next dst i args ghosts f g top found call _ fn
  exact dueIff.mp (by simpa [dueNow,top,found,call,fn] using ok)

/-- The obligations of a run that ends within `n` statements. -/
def meets (p : Program) (f : Func) (b : Budget) : Nat → Config Window → State → Bool
  | 0,_,_ => false
  | n+1,c,s => dueNow p c s && match effectAt machine engine p f s c.live.stack with
    | .ok d =>
      let next := step machine p b d.advice c
      next.status != .running || meets p f b n next.state d.data
    | .error _ => true

theorem meetsOk (ok : meets p f b n c s = true) : Obliged Sound p f b c s := by
  induction n generalizing c s with
  | zero => simp [meets] at ok
  | succ n ih =>
    simp only [meets,Bool.and_eq_true] at ok
    intro k z t path
    cases path with
    | here => exact dueNowOk ok.1
    | more go later =>
      obtain ⟨eff,_,running,_⟩ := go
      have rest := ok.2
      rw [eff] at rest
      simp only [running,bne_self_eq_false,Bool.false_or] at rest
      exact ih rest _ _ _ later

/-- The arguments are admissible, and their run meets its obligations. -/
def ready' (p : Program) (fid : Nat) (args : List Value) (b : Budget) (n : Nat) : Bool :=
  match p.fns[fid]?,beginAt machine p fid with
  | some f,some c => decide (args.length = f.params.length) &&
      (args.zip f.locals).all (fun (v,d) => fits p false 64 d.ty v) && args.all Value.live &&
      decide (args.flatMap Value.owners).Nodup &&
      (prepare p f args).all fun s => meets p f b n c (boot f fid s b)
  | _,_ => false

theorem readyOk (ok : ready' p fid args b n = true) (index : p.fns[fid]? = some f) :
    Admissible p f args ∧ ∀ c m, Begins p fid args b f c m → Obliged Sound p f b c (boot f fid m b) := by
  unfold ready' at ok
  rw [index] at ok
  split at ok <;> try contradiction
  rename_i f' c found start
  cases found
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨count,typed⟩,live⟩,distinct⟩,rest⟩ := ok
  refine ⟨⟨count,fun i v d here decl => typed (v,d) ?_,live,distinct⟩,fun c' m begins => ?_⟩
  · exact List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨here,decl⟩)
  · obtain ⟨_,_,start',_,store⟩ := begins
    rw [start] at start'; cases start'
    rw [store] at rest
    exact meetsOk rest

/-- A program with a met obligation is safe. -/
theorem metRuns {code : Block} (ok : accepts places p = true) (index : p.fns[fid]? = some f) (body : f.body = some code) (met : ready' p fid args b n = true) (m : Nat) :
    (∃ out, enter p fid args b m = .success out) ∨
    ∃ why i ticks, enter p fid args b m = .rejected why i ticks ∧
      why ∈ [Fault.bounds,.overflow,.divZero,.shift,.variant,.unreachable,.limit] :=
  outcome placesLend ok index body (readyOk met index).1 (readyOk met index).2

#print axioms meetsOk
#print axioms metRuns
end Makoto.S1.Raw.Full.Calls
