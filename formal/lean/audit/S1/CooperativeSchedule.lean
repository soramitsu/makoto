import Cooperative

namespace Makoto.S1.Cooperative
set_option autoImplicit false

abbrev Seed := BitVec 64

/-- SplitMix64::next. Both multiplications and the increment wrap. -/
def draw (seed : Seed) : Seed × Seed :=
  let s := seed + 0x9e3779b97f4a7c15
  let a := (s ^^^ (s >>> 30)) * 0xbf58476d1ce4e5b9
  let b := (a ^^^ (a >>> 27)) * 0x94d049bb133111eb
  (s,b ^^^ (b >>> 31))

variable {K V : Type}
abbrev Queue (K V : Type) := List (Thread K V)

def ready (t : Thread K V) := t.status.result.isNone && t.status.wait == .ready

def deadline (t : Thread K V) : Option Nat :=
  if t.status.result.isSome then none
  else match t.status.wait with
    | .sleep d | .park (some d) => if d = never then none else some d
    | _ => none

theorem finite (t : Thread K V) (d : Nat) : deadline t = some d ↔
    t.status.result = none ∧ d ≠ never ∧
    (t.status.wait = .park (some d) ∨ t.status.wait = .sleep d) := by
  cases h : t.status.result <;> cases w : t.status.wait with
  | park limit => cases limit <;> simp [deadline,w,h] <;> omega
  | _ => simp [deadline,h,w] <;> omega

abbrev Timed (K V : Type) := Nat × Thread K V

def byTime (x y : Timed K V) :=
  x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2.status.id ≤ y.2.status.id)
instance (x y : Timed K V) : Decidable (byTime x y) := by unfold byTime; infer_instance

def minimum : List (Timed K V) → Option (Timed K V)
  | [] => none
  | x::xs =>
    match minimum xs with
    | none => some x
    | some y => if byTime x y then some x else some y

theorem earliest (xs : List (Timed K V)) :
    match minimum xs with
    | none => xs = []
    | some x => x ∈ xs ∧ ∀ y ∈ xs, byTime x y := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [minimum]
    cases hy : minimum xs with
    | none =>
      simp [hy] at ih
      simp [ih,byTime]
    | some y =>
      rw [hy] at ih
      obtain ⟨mem,best⟩ := ih
      by_cases xy : byTime x y <;> simp only [xy,↓reduceIte]
      · refine ⟨by simp,?_⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · simp [byTime]
        · have := best z hz
          unfold byTime at *
          omega
      · refine ⟨List.mem_cons_of_mem _ mem,?_⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · unfold byTime at *
          omega
        · exact best z hz

def timed (xs : Queue K V) := xs.filterMap fun t => (deadline t).map (·,t)

theorem member (xs : Queue K V) (d : Nat) (t : Thread K V) :
    (d,t) ∈ timed xs ↔ t ∈ xs ∧ deadline t = some d := by
  simp [timed,List.mem_filterMap]
  constructor
  · rintro ⟨a,h,e,r,rfl,rfl⟩; exact ⟨h,r⟩
  · rintro ⟨h,r⟩; exact ⟨t,h,d,r,rfl,rfl⟩

structure Pick (K V : Type) where
  task : Thread K V
  seed : Seed
  expiry : Option Nat

/-- The input contains the running task after a voluntary switch and
    excludes a worker that just returned, unless its result was retained.
    Iteration follows BTreeMap order. -/
def pick (seed : Seed) (xs : Queue K V) : Option (Pick K V) :=
  match xs.filter ready with
  | [] => (minimum (timed xs)).map (fun (d,t) => ⟨t,seed,some d⟩)
  | [t] => some ⟨t,seed,none⟩
  | a::b::rest =>
    let (next,z) := draw seed
    let all := a::b::rest
    let i := z.toNat % all.length
    some ⟨all[i]'(Nat.mod_lt _ (by simp [all])),next,none⟩

def Stalled (xs : Queue K V) :=
  ∀ t ∈ xs, ready t = false ∧ deadline t = none

theorem blockedIff (seed : Seed) (xs : Queue K V) :
    pick seed xs = none ↔ Stalled xs := by
  have no : (xs.filter ready) = [] ↔ ∀ t ∈ xs, ready t = false := by
    simp [List.filter_eq_nil_iff]
  have gone : minimum (timed xs) = none ↔ ∀ t ∈ xs, deadline t = none := by
    constructor
    · intro e t ht
      have h := earliest (timed xs)
      rw [e] at h
      cases hd : deadline t with
      | none => rfl
      | some d =>
        have seen := (member xs d t).mpr ⟨ht,hd⟩
        rw [show timed xs = [] from h] at seen
        contradiction
    · intro h
      have best := earliest (timed xs)
      cases eq : minimum (timed xs) with
      | none => rfl
      | some pair =>
        obtain ⟨d,t⟩ := pair
        rw [eq] at best
        obtain ⟨ht,hd⟩ := (member xs d t).mp best.1
        rw [h _ ht] at hd
        contradiction
  have alt : Stalled xs ↔ xs.filter ready = [] ∧ minimum (timed xs) = none := by
    rw [no,gone]
    exact ⟨fun h => ⟨fun t ht => (h t ht).1,fun t ht => (h t ht).2⟩,
      fun h t ht => ⟨h.1 t ht,h.2 t ht⟩⟩
  rw [alt]
  unfold pick
  split <;> rename_i h <;> simp [h]

def Legal (seed : Seed) (xs : Queue K V) (p : Pick K V) :=
  p.task ∈ xs ∧ match p.expiry with
   | none => ready p.task ∧
      p.seed = (if (xs.filter ready).length < 2 then seed else (draw seed).1)
   | some d => xs.filter ready = [] ∧ p.seed = seed ∧ deadline p.task = some d ∧
      ∀ t ∈ xs, ∀ e, deadline t = some e → byTime (d,p.task) (e,t)

theorem selected (seed : Seed) (xs : Queue K V) (p : Pick K V)
    (exec : pick seed xs = some p) : Legal seed xs p := by
  unfold pick at exec
  split at exec
  · rename_i empty
    obtain ⟨⟨d,t⟩,found,rfl⟩ := Option.map_eq_some_iff.mp exec
    have good := earliest (timed xs)
    rw [found] at good
    obtain ⟨ht,hd⟩ := (member xs d t).mp good.1
    exact ⟨ht,empty,rfl,hd,fun a hm e ha => good.2 _ ((member _ _ _).mpr ⟨hm,ha⟩)⟩
  · rename_i t eq
    cases exec
    have ht : t ∈ xs.filter ready := by simp [eq]
    obtain ⟨mem,r⟩ := List.mem_filter.mp ht
    exact ⟨mem,r,by simp [eq]⟩
  · rename_i a b rest eq
    cases exec
    have ht := List.getElem_mem (l := a::b::rest) (n := (draw seed).2.toNat % (a::b::rest).length)
        (Nat.mod_lt _ (by simp))
    have see : ∀ y ∈ a::b::rest, y ∈ xs.filter ready := by rw [eq]; simp
    replace ht := see _ ht
    obtain ⟨mem,r⟩ := List.mem_filter.mp ht
    exact ⟨mem,r,by rw [eq, if_neg (by simp)]; rfl⟩

def expire (code : Codes V) (t : Thread K V) : Thread K V :=
  let answer := match t.status.wait with | .park _ => code.timeout | _ => code.ok
  {t with status := t.status.woken answer}

def running (code : Codes V) (deliver : K → V → K) (p : Pick K V) :=
  resume deliver (if p.expiry.isSome then expire code p.task else p.task)

def clock (now : Nat) (p : Pick K V) := max now (p.expiry.getD now)

def parked (xs : Queue K V) (p : Pick K V) :=
  xs.filter fun t => t.status.id != p.task.status.id

/-- An expired task always receives the correct wake value in its own
    suspended stack, while ready dispatch uses the existing wake slot. -/
theorem dispatch (seed : Seed) (xs : Queue K V) (p : Pick K V)
    (ok : pick seed xs = some p) (code : Codes V) (deliver : K → V → K) (now : Nat) :
    let r := running code deliver p
    Active r.status ∧ Stable p.task.status r.status ∧ now ≤ clock now p ∧
    (p.expiry = none → r = resume deliver p.task ∧ clock now p = now) ∧
    (∀ d, p.expiry = some d → clock now p = max now d ∧
      ((p.task.status.wait = .park (some d) ∧ r.continuation = deliver p.task.continuation code.timeout)
      ∨ (p.task.status.wait = .sleep d ∧ r.continuation = deliver p.task.continuation code.ok))) := by
  obtain ⟨_,condition⟩ := selected seed xs p ok
  cases h : p.expiry with
  | none =>
    rw [h] at condition
    have readyNow := condition.1
    simp [ready] at readyNow
    simp [running,h,readyNow,Active,Stable,resume,clock]
  | some d =>
    rw [h] at condition
    obtain ⟨alive,_,caseOf⟩ := (finite _ _).mp condition.2.2.1
    rcases caseOf with hw | hw <;>
      simp [running,h,Active,Stable,resume,clock,expire,Meta.woken,alive,hw,Nat.le_max_left]

def ids (xs : Queue K V) := xs.map (fun t => t.status.id)

theorem permutes (seed : Seed) (xs : Queue K V) (p : Pick K V)
    (ok : pick seed xs = some p) (distinct : (ids xs).Nodup) :
    (p.task :: parked xs p).Perm xs := by
  have mem := (selected seed xs p ok).1
  clear ok
  unfold parked
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    simp only [ids,List.map_cons,List.nodup_cons] at distinct
    rw [List.filter_cons]
    rcases List.mem_cons.mp mem with hx | tail
    · subst x
      have eq := List.filter_eq_self.mpr (show ∀ t ∈ xs, (t.status.id != p.task.status.id) = true by
        intro t ht
        exact bne_iff_ne.mpr (fun bad => distinct.1 (List.mem_map.mpr ⟨t,ht,bad⟩)))
      simp [eq]
    · have ne : x.status.id ≠ p.task.status.id :=
        fun bad => distinct.1 (List.mem_map.mpr ⟨p.task,tail,bad.symm⟩)
      rw [if_pos (bne_iff_ne.mpr ne)]
      exact (List.Perm.swap _ _ _).trans ((ih distinct.2 tail).cons x)

#print axioms finite
#print axioms earliest
#print axioms member
#print axioms blockedIff
#print axioms selected
#print axioms dispatch
#print axioms permutes
end Makoto.S1.Cooperative

