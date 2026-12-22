import ConditionBranches

/-! Total read and write widths of all projected normal helper traces.
Compare the two directions separately, including both LSE2 choices.
A pair may use one joint event or two consecutive events. -/
namespace NiuePay.Transfers
open Effects (entries lookup Tree Statement Event Env event events)
open Body (action access)
open RetailDecode (Registers Memory Effect)
open Trajectory.Dispatch (Origin)
set_option autoImplicit false
set_option maxHeartbeats 500000000
set_option maxRecDepth 65536

abbrev Count := Nat × Nat

def count : List Event → Count
  | [] => (0,0)
  | (op,args)::rest =>
    let n := count rest
    let k := args[1]?.getD 0
    match op with
    | .Mem_read | .Mem_read__1 => (n.1+k,n.2)
    | .Mem_set | .Mem_set__1 => (n.1,n.2+k)
    | _ => n

def total (env : Env) : Tree → Option Count
  | .leaf a xs => some (count (event false env 0 a :: events false env 1 xs))
  | .test no yes => do
    let l ← total env no
    let r ← total env yes
    guard (l == r)
    return l

theorem allPaths {env : Env} {n : Count} (t : Tree) (ok : total env t = some n)
    (decisions : Nat → Bool) (depth : Nat) :
    let path := t.choose decisions depth
    count (event false env 0 path.1 :: events false env 1 path.2) = n := by
  induction t generalizing depth with
  | leaf => exact Option.some.inj ok
  | test no yes ih jh =>
    simp only [total,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨l,h,r,k,u,same,ret⟩ := ok
    cases ret
    have hEq : n = r := by
      by_cases eq : n = r
      · exact eq
      · simp [guard,eq] at same
    subst r
    simp only [Tree.choose]
    split <;> first | exact ih h _ | exact jh k _

def bytes (write : Bool) (size : Nat) : Count :=
  if write then (0,size) else (size,0)

def memoryWidth (p : SailMemory.Plan) : Count :=
  bytes p.store (if p.pair then p.size*2 else p.size)

def predicted (req : SailFields.Call) : Count :=
  ((access req).map memoryWidth).getD (0,0)

def Checked (env : Env) (tag : Nat) : Prop :=
  (entries tag).map (fun x => total env x.2) =
  (entries tag).map (fun x => some (predicted (tag,x.1)))

theorem checked (env : Env) : ∀ tag, Checked env tag
  | 0 => by rfl
  | 1 => by rfl
  | 2 => by rfl
  | 3 => by rfl
  | 4 => by rfl
  | 5 => by rfl
  | 6 => by rfl
  | 7 => by rfl
  | 8 => by rfl
  | 9 => by rfl
  | 10 => by rfl
  | 11 => by rfl
  | 12 => by rfl
  | 13 => by rfl
  | 14 => by rfl
  | 15 => by rfl
  | 16 => by rfl
  | 17 => by rfl
  | 18 => by rfl
  | 19 => by rfl
  | 20 => by rfl
  | 21 => by rfl
  | 22 => by rfl
  | 23 => by rfl
  | 24 => by rfl
  | 25 => by rfl
  | 26 => by rfl
  | 27 => by rfl
  | 28 => by rfl
  | 29 => by rfl
  | 30 => by rfl
  | 31 => by rfl
  | 32 => by rfl
  | 33 => by rfl
  | 34 => by rfl
  | 35 => by rfl
  | _ + 36 => by rfl

theorem observed (req : SailFields.Call) (t : Tree) (hit : lookup req = some t)
    (c : Bool) (env : Env) (choices : Nat → Bool) :
    count (t.observe c env choices) = predicted req := by
  obtain ⟨x,found,rfl⟩ := Option.map_eq_some_iff.mp hit
  have m := List.find?_some found
  have matched : x.1 = req.2 := beq_iff_eq.mp m
  have spec := List.map_inj_left.mp (checked env req.1) x (List.mem_of_find?_eq_some found)
  rw [matched,show (req.1,req.2) = req by rfl] at spec
  have same := allPaths x.2 spec choices 0
  cases c
  · exact same
  · rw [(Effects.equivalence _ _ _).1]
    exact same

def wanted : Body.Action → Count
  | .mem p => memoryWidth p
  | _ => (0,0)

theorem outside (req : SailFields.Call) (h : req.1 < 17 ∨ 22 < req.1) :
    predicted req = (0,0) := by
  rcases req with ⟨tag,args⟩
  dsimp only at h
  unfold predicted access
  split <;> first | rfl | (rename_i heq; have e := congrArg Prod.fst heq; dsimp only at e; omega)

theorem planned {pc : Nat} {req : SailFields.Call} {a : Body.Action} (hit : action pc req = some a) :
    predicted req = wanted a := by
  simp only [action,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at hit
  split at hit
  · obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hit
    exact outside _ (by omega)
  split at hit
  · obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hit
    exact outside _ (by omega)
  split at hit
  · obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hit
    exact outside _ (by omega)
  split at hit
  · obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hit
    exact outside _ (by omega)
  obtain ⟨_,accessed,rfl⟩ := Option.map_eq_some_iff.mp hit
  rw [predicted,accessed]
  rfl

def measured (e : Effect) : Count :=
  match e.data with
  | none => (0,0)
  | some t => bytes t.store t.bytes

theorem issued {r : Registers} {m : Memory} {pc : Nat} {a : Body.Action} {e : Effect}
    (ok : Body.issue r m pc a = some e) : wanted a = measured e := by
  cases a with
  | mem p =>
    simp only [Body.issue,SailMemory.issue] at ok
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,result⟩ := Option.bind_eq_some_iff.mp rest
    split at result <;>
      obtain ⟨_,_,ret⟩ := Option.bind_eq_some_iff.mp result <;> cases ret <;> rfl
  | branch p =>
    cases p <;> simp only [Body.issue,SailControl.effect,Option.pure_def] at ok
    all_goals first | (cases ok; rfl)
                    | (obtain ⟨_,_,ret⟩ := Option.bind_eq_some_iff.mp ok; cases ret; rfl)
  | scalar p =>
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp ok
    rfl
  | add p => cases ok; rfl
  | simd p => cases ok; rfl

theorem faithful {req : SailFields.Call} {pc : Nat} {a : Body.Action} {t : Tree} {e : Effect}
    {o : Origin} {r : Registers} {m : Memory}
    (plan : action pc req = some a) (hit : lookup req = some t)
    (ok : Condition.issue o r m pc a = some e) (c : Bool) (env : Env) (choices : Nat → Bool) :
    count (t.observe c env choices) = measured e := by
  rw [Condition.issued,Body.verifiedEq] at ok
  rw [observed req t hit,planned plan,issued ok]

#print axioms allPaths
#print axioms checked
#print axioms observed
#print axioms planned
#print axioms issued
#print axioms faithful
open Trajectory
open Trajectory.Flat (State layout boot Allowed reserved)
open Trajectory.RetailTrajectory (table)

theorem everyStep (j : Nat) (lt : j < 20069979) :
    ∃ (u : Machine), ∃ e req a t, Allowed j e ∧ SailMemory.Loads e ∧
      action u.1.pc req = some a ∧ lookup req = some t ∧
      (∀ env choices, t.observe true env choices = t.observe false env choices ∧
        t.observe false env choices ≠ [] ∧
        ∀ c, count (t.observe c env choices) = measured e) ∧
      ∀ origin extra,
        Condition.advance origin j (boot extra) = some (layout table extra u) ∧
        Body.request origin (RetailTrace.word RetailTraceData.pages u.1.pc) = some req ∧
        Condition.effect origin (layout table extra u) = some e ∧
        ∀ a, ¬ reserved a → (layout table extra u).bytes a = (boot extra).bytes a := by
  obtain ⟨u,e,req,a,t,safe,reads,taken,found,agree,all⟩ := Condition.everyStep j lt
  refine ⟨u,e,req,a,t,safe,reads,taken,found,?_,all⟩
  intro env choices
  have h := agree env choices
  refine ⟨h.1,h.2,?_⟩
  let empty : Memory := fun _ => none
  obtain ⟨lead,asked,fired,_⟩ := all .sail empty
  obtain ⟨x,ok,_⟩ := Option.map_eq_some_iff.mp (RetailTrajectory.agreement .sail).2
  obtain ⟨u',v,prefix',edge⟩ := Flat.cutRun ok j lt
  have located : SailPath.located u'.1.pc = true := by
    apply Classical.byContradiction
    intro bad
    simp [projected,guard,bad,failure] at edge
  rw [Condition.advanceEq] at lead
  have same := (Body.trajectory .sail prefix' empty).symm.trans lead
  have eq : u'.1.pc = u.1.pc := congrArg State.pc (Option.some.inj same)
  rw [eq] at located
  rw [Condition.effect,show (layout table empty u).pc = u.1.pc by rfl,Flat.fetched located] at fired
  simp only [bind,Option.bind_some,asked,taken] at fired
  intro c
  exact faithful taken found fired c env choices

#print axioms everyStep
end NiuePay.Transfers
