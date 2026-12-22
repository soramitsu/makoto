import ConditionCensus

/-! Instantiate the symbolic helper trees for the covered control
transfers. Recover each next PC and the link-register write by interpreting
the resulting ordered calls. The branch-type event of RET is checked but
does not live in the retail register file. -/
namespace NiuePay.BranchCalls
open Trajectory.Dispatch (Origin)
open RetailDecode (Registers Memory Effect)
open SailControl (Plan readX)
open Effects (Tree Statement Event literal slot arg0 arg1 Env lookup entries)
open Body (branches action)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 120000000

def conditional (test : Statement) : Tree :=
  .test (.leaf test [(.BranchNotTaken,[literal 128,literal 1])])
        (.leaf test [(.BranchTo,[arg0,literal 128,literal 1])])

def tree : Plan → Tree
  | .compare _ t n _ => conditional (.X_read,[literal t,literal n])
  | .test _ t _ => conditional (.X_read,[literal t,literal 32])
  | .flags _ d => conditional (.ConditionHolds,[literal d])
  | .jump _ false => .leaf (.BranchTo,[arg0,literal 128,literal 0]) []
  | .jump _ true => .leaf (.X_set,[literal 30,literal 64,slot]) [(.BranchTo,[arg0,literal 129,literal 0])]
  | .ret => .leaf (.X_read,[literal 30,literal 64])
      [(.BTypeNext,[arg1]),(.BranchTo,[slot,literal 130,literal 0])]

theorem tables (pc tag : Nat) (small : tag ≤ 5) :
    (entries tag).map (fun x => (branches pc (tag,x.1)).map tree) =
    (entries tag).map (fun x => some x.2) := by
  have cases6 : tag = 0 ∨ tag = 1 ∨ tag = 2 ∨ tag = 3 ∨ tag = 4 ∨ tag = 5 := by omega
  rcases cases6 with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem shape (pc : Nat) (req : SailFields.Call) (t : Tree) (p : Plan)
    (small : req.1 ≤ 5) (hit : lookup req = some t) (plan : branches pc req = some p) :
    tree p = t := by
  obtain ⟨x,found,rfl⟩ := Option.map_eq_some_iff.mp hit
  have m := List.find?_some found
  have matched : x.1 = req.2 := beq_iff_eq.mp m
  have q := List.map_inj_left.mp (tables pc _ small) x (List.mem_of_find?_eq_some found)
  rw [matched,show (req.1,req.2) = req by rfl,plan,Option.map_some] at q
  exact Option.some.inj q

def taken (o : Origin) (r : Registers) : Plan → Option Bool
  | .flags _ d => Condition.checkFlags o (r 32) d
  | .compare _ t width zero => some ((readX r t width == 0) == zero)
  | .test _ t bit => some ((readX r t 32).testBit bit)
  | _ => some true

def env (r : Registers) (pc : Nat) (p : Plan) : Env := fun i _ _ =>
  match p with
  | .ret => r 30
  | .jump a true => if i == 0 then (pc+4)%2^64 else a
  | .jump a false | .compare a .. | .test a .. | .flags a .. => a

def retire (pc : Nat) : List Event → Option Effect
  | [(.BranchTo,[a,128,0])] => some ⟨a,[],none⟩
  | [(.X_set,[30,64,link]),(.BranchTo,[a,129,0])] => some ⟨a,[(30,link)],none⟩
  | [(.X_read,reg),(.BTypeNext,[0]),(.BranchTo,[a,130,0])] =>
      if reg == [30,64] then some ⟨a,[],none⟩ else none
  | [(.X_read,[_,_]),(.BranchNotTaken,[128,1])]
  | [(.ConditionHolds,[_]),(.BranchNotTaken,[128,1])] => some ⟨(pc+4)%2^64,[],none⟩
  | [(.X_read,[_,_]),(.BranchTo,[a,128,1])]
  | [(.ConditionHolds,[_]),(.BranchTo,[a,128,1])] => some ⟨a,[],none⟩
  | _ => none

def invoke (o : Origin) (r : Registers) (pc : Nat) (p : Plan) (t : Tree) : Option Effect := do
  let bit ← taken o r p
  retire pc (t.observe (CarryBody.compiled o) (env r pc p) (fun _ => bit))

def Valid : Plan → Prop
  | .ret => True
  | .compare a .. | .test a .. | .flags a .. | .jump a .. => a < 2^64

theorem value (x : Nat) (h : x < 2^64) :
    ((arg0.pair (fun _ => x)).1) = x := by
  change (BitVec.ofNat 64 x).toNat = x
  exact Nat.mod_eq_of_lt h

theorem recovered (o : Origin) (r : Registers) (pc : Nat) (p : Plan) (ok : Valid p) :
    invoke o r pc p (tree p) = SailControl.effect r pc p := by
  have calls (t : Tree) (v : Env) (b : Bool) :
      t.observe (CarryBody.compiled o) v (fun _ => b) = t.observe false v (fun _ => b) := by
    cases o
    · rfl
    · exact (Effects.equivalence t v _).1
  simp only [invoke,calls]
  cases p with
  | ret => rfl
  | jump a link =>
    have fit := value a ok
    cases link
    · change some (⟨(arg0.pair (fun _ => a)).1,[],none⟩ : Effect) = some ⟨a,[],none⟩
      rw [fit]
    · change some (⟨(arg0.pair (fun _ => a)).1,[(30,(pc+4)%2^64)],none⟩ : Effect) =
        some ⟨a,[(30,(pc+4)%2^64)],none⟩
      rw [fit]
  | flags a d =>
    simp only [tree,taken,Condition.flagsEq,SailControl.effect]
    cases SailControl.holds (r 32) d with
    | none => rfl
    | some b =>
      cases b
      · rfl
      · change some (⟨(arg0.pair (fun _ => a)).1,[],none⟩ : Effect) = some ⟨a,[],none⟩
        rw [value a ok]
  | compare a t width zero =>
    simp only [tree,taken,SailControl.effect]
    cases (readX r t width == 0) == zero
    · rfl
    · change some (⟨(arg0.pair (fun _ => a)).1,[],none⟩ : Effect) = some ⟨a,[],none⟩
      rw [value a ok]
  | test a t bit =>
    simp only [tree,taken,SailControl.effect]
    cases (readX r t 32).testBit bit
    · rfl
    · change some (⟨(arg0.pair (fun _ => a)).1,[],none⟩ : Effect) = some ⟨a,[],none⟩
      rw [value a ok]

theorem valid (pc : Nat) (req : SailFields.Call) (p : Plan)
    (plan : branches pc req = some p) : Valid p := by
  unfold branches at plan
  split at plan <;> cases plan <;> first
    | exact True.intro
    | exact Nat.mod_lt _ (by decide : 0 < 2^64)

theorem raw (pc : Nat) (req : SailFields.Call) (p : Plan)
    (h : action pc req = some (.branch p)) :
    req.1 ≤ 5 ∧ branches pc req = some p := by
  unfold action at h
  split at h
  · rename_i small
    refine ⟨small,?_⟩
    obtain ⟨q,ok,eq⟩ := Option.map_eq_some_iff.mp h
    cases eq
    exact ok
  · split at h
    · obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp h
      contradiction
    · split at h
      · obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp h
        contradiction
      · split at h <;> obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp h <;> contradiction

theorem connects (o : Origin) (r : Registers) (m : Memory) (pc : Nat) (req : SailFields.Call)
    (p : Plan) (t : Tree) (h : action pc req = some (.branch p)) (hit : lookup req = some t) :
    invoke o r pc p t = Condition.issue o r m pc (.branch p) := by
  obtain ⟨small,plan⟩ := raw pc req p h
  rw [← shape pc req t p small hit plan,recovered _ _ _ _ (valid pc req p plan),Condition.issued,
      Body.verifiedEq]
  rfl

theorem sites {pc w : Nat} (site : (pc,w) ∈ HiddenRegisters.sites)
    (branch : SailControl.isBranch w = true) :
    ∃ req t p, (∀ o, Body.request o w = some req) ∧
      action pc req = some (.branch p) ∧ lookup req = some t ∧
      ∀ o r m, invoke o r pc p t = RetailDecode.execute r m pc w := by
  obtain ⟨req,a,asked,act,prev⟩ := Body.agreement site
  obtain ⟨t,hit,_⟩ := Effects.reached site (asked .sail)
  rw [Body.expected,if_pos branch] at prev
  obtain ⟨p,_,rfl⟩ := Option.map_eq_some_iff.mp prev
  refine ⟨req,t,p,asked,act,hit,?_⟩
  intro o r m
  rw [connects o r m pc req p t act hit,Condition.issued,← Body.faithful site o]
  simp only [Body.dispatch,asked,act,bind,Option.bind_some]

#print axioms tables
#print axioms shape
#print axioms recovered
#print axioms connects
#print axioms sites
end NiuePay.BranchCalls
