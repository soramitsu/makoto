import Flow

namespace Norito.Release.Bounds
open Norito.Native.Flow

inductive Transfer
  | ret | abort | go (dst : Nat) | choose (a b : Nat) | call (dst resume : Nat)
  deriving Repr, DecidableEq

-- Imports count as one caller instruction under their Darwin ABI contract.
-- In a local bound, calls consume one caller instruction and execution inside
-- callees is outside the count. A tail transfer completes the caller.
def decode (env : Env) (localOnly : Bool) (lo hi pc w : Nat) : Option Transfer := do
  if w == 0xd65f03c0 then return .ret
  if w == 0xd63f0200 then
    guard (env.probes.contains pc)
    return .go (pc+4)
  if w &&& 0x7c000000 == 0x14000000 then
    let d ← target pc (bits w 0 26) 26
    if bits w 31 1 == 0 then
      return if localOnly && !(lo ≤ d && d < hi) then .ret else .go d
    if env.noreturns.contains d then return .abort
    if env.imports.contains d then return .go (pc+4)
    guard (env.entries.contains d)
    return if localOnly then .go (pc+4) else .call d (pc+4)
  if w &&& 0xff000010 == 0x54000000 || w &&& 0x7e000000 == 0x34000000 ||
      w &&& 0x7e000000 == 0x36000000 then
    let width := if w &&& 0x7e000000 == 0x36000000 then 14 else 19
    let d ← target pc (bits w 5 width) width
    return .choose (pc+4) d
  let _ ← stackEffect w
  return .go (pc+4)

structure Word where
  code : Nat
  credit : Nat
  start : Nat
  finish : Nat
  deriving Inhabited

inductive Table
  | nil | node (pc : Nat) (word : Word) (left right : Table)

def lookup : Table → Nat → Word
  | .nil, _ => ⟨0,0,0,0⟩
  | .node k w l r, pc => if k = pc then w else if pc < k then lookup l pc else lookup r pc

def fits (r : Nat → Nat) (credit : Nat) : Transfer → Bool
  | .ret | .abort => 0 < credit
  | .go d => 0 < r d && r d < credit
  | .choose a b => 0 < r a && 0 < r b && r a < credit && r b < credit
  | .call d c => 0 < r d && 0 < r c && r d + r c < credit

def validates (ok : Nat → Word → Bool) : Table → Bool
  | .nil => true
  | .node k w l r => ok k w && validates ok l && validates ok r

theorem found {ok : Nat → Word → Bool} (t : Table) (pc : Nat)
    (h : validates ok t = true) (positive : 0 < (lookup t pc).credit) :
    ok pc (lookup t pc) = true := by
  induction t with
  | nil => simp [lookup] at positive
  | node k w l r il ir =>
    simp only [validates, Bool.and_eq_true] at h
    by_cases eq : k = pc
    · subst pc
      simpa [lookup] using h.1.1
    · by_cases lt : pc < k
      · simp only [lookup, if_neg eq, if_pos lt] at positive ⊢
        exact il h.1.2 positive
      · simp only [lookup, if_neg eq, if_neg lt] at positive ⊢
        exact ir h.2 positive

def advance (pick : Bool) (rest : List Nat) : Transfer → List Nat
  | .ret => rest
  | .abort => []
  | .go d => d :: rest
  | .choose a b => (if pick then a else b) :: rest
  | .call d c => d :: c :: rest

def weight (r : Nat → Nat) (s : List Nat) := (s.map r).sum
def valid (r : Nat → Nat) (s : List Nat) := ∀ x ∈ s, 0 < r x

theorem decreases (r : Nat → Nat) (pc : Nat) (t : Transfer) (rest : List Nat) (pick : Bool)
    (h : fits r (r pc) t = true) (v : valid r rest) :
    weight r (advance pick rest t) < weight r (pc::rest) ∧ valid r (advance pick rest t) := by
  cases t <;> cases pick <;>
    simp_all [advance, fits, valid, weight, List.mem_cons, forall_eq_or_imp] <;> omega

def runs (program : Nat → Option Transfer) (choice : Nat → Nat → Bool) : Nat → List Nat → Bool
  | 0, s => s.isEmpty
  | _+1, [] => true
  | n+1, pc :: rest =>
    match program pc with
    | none => false
    | some op => runs program choice n (advance (choice pc n) rest op)

def program (env : Env) (localOnly : Bool) (table : Table) (pc : Nat) :=
  let w := lookup table pc
  decode env localOnly w.start w.finish pc w.code
def creditAt (table : Table) (pc : Nat) := (lookup table pc).credit
def check (env : Env) (localOnly : Bool) (table : Table) :=
  validates (fun pc w => ((decode env localOnly w.start w.finish pc w.code).map (fits (creditAt table) w.credit)).getD false) table

theorem finishes (env : Env) (localOnly : Bool) (tab : Table) (cert : check env localOnly tab = true)
    (choice : Nat → Nat → Bool) (fuel : Nat) (s : List Nat)
    (v : valid (creditAt tab) s) (h : weight (creditAt tab) s ≤ fuel) :
    runs (program env localOnly tab) choice fuel s = true := by
  induction fuel generalizing s with
  | zero =>
    cases s with
    | nil => rfl
    | cons pc rest =>
      have hp := v pc (by simp)
      simp [weight] at h
      omega
  | succ n ih =>
    cases s with
    | nil => rfl
    | cons pc rest =>
      have pos := v pc (by simp)
      have vr : valid (creditAt tab) rest := fun x hx => v x (by simp [hx])
      have lifted := found tab pc cert pos
      change ((program env localOnly tab pc).map (fits (creditAt tab) (creditAt tab pc))).getD false = true at lifted
      cases eq : program env localOnly tab pc with
      | none => simp [eq] at lifted
      | some op =>
        simp only [eq, Option.map_some, Option.getD_some] at lifted
        obtain ⟨lt, inv⟩ := decreases (creditAt tab) pc op rest (choice pc n) lifted vr
        simp only [runs, eq]
        exact ih _ inv (by omega)

end Norito.Release.Bounds
