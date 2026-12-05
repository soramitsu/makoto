namespace Norito.Release.Acyclic
open Norito.Native.Flow Norito.Release.Bounds

inductive Op where
  | ret | go (dst : Nat) | choose (a b : Nat) | call (dst resume : Nat)
  | leafCall (dst resume cap : Nat) | leafTail (dst cap : Nat)
  deriving DecidableEq, Repr

-- A direct B can enter a certified leaf only at a qualified tail site. Internal
-- BLs with no leaf summary are ordinary nested calls, whose body must be ranked.
-- Every other transfer uses the linked PC decoder in full interprocedural mode.
def decodeOp (env : Env) (summary : Nat → Nat → Option Nat) (pc : Nat) (w : Word) : Option Op := do
  match ← decode env false w.start w.finish pc w.code with
  | .ret => return .ret
  | .abort => none
  | .go q =>
    if w.code >>> 26 = 5 then
      if let some n := summary pc q then return .leafTail q n
    return .go q
  | .choose a b => return .choose a b
  | .call q resume =>
    if let some n := summary pc q then return .leafCall q resume n
    return .call q resume

def fits (r : Nat → Nat) (credit : Nat) : Op → Bool
  | .ret => 0 < credit
  | .go d => 0 < r d && r d < credit
  | .choose a b => 0 < r a && 0 < r b && max (r a) (r b) < credit
  | .call d c => 0 < r d && 0 < r c && r d + r c < credit
  | .leafCall _ c n => 0 < r c && n + r c < credit
  | .leafTail _ n => n < credit

def available (summary : Nat → Nat → Option Nat) (pc : Nat) : Op → Bool
  | .leafCall d _ cap | .leafTail d cap => summary pc d == some cap
  | _ => true

def certificate (env : Env) (summary : Nat → Nat → Option Nat) (table : Table) :=
  validates (fun pc w => ((decodeOp env summary pc w).map (fun op => fits (creditAt table) w.credit op && available summary pc op)).getD false) table

-- The call-site stack distinguishes repeated invocations of the same subroutine.
-- Leaf certificates retain the actual admitted machine arguments and a native
-- return witness. A tail call has no edge to the next instruction.
inductive Returns (op : Nat → Option Op) (pick : List Nat → Nat → Bool)
    (leaf : List Nat → Nat → Nat → Nat → Prop) : List Nat → Nat → Nat → Prop where
  | ret {h p} (decoded : op p = some .ret) : Returns op pick leaf h p 1
  | go {h p q n} (decoded : op p = some (.go q)) (next : Returns op pick leaf h q n) :
      Returns op pick leaf h p (1+n)
  | choose {h p a b n} (decoded : op p = some (.choose a b))
      (next : Returns op pick leaf h (if pick h p then a else b) n) : Returns op pick leaf h p (1+n)
  | call {h p d q n c} (decoded : op p = some (.call d q))
      (callee : Returns op pick leaf (p::h) d n) (afterCall : Returns op pick leaf h q c) :
      Returns op pick leaf h p (1+n+c)
  | leafCall {h p d q cap n c} (decoded : op p = some (.leafCall d q cap))
      (callee : leaf h p d n) (afterCall : Returns op pick leaf h q c) : Returns op pick leaf h p (1+n+c)
  | leafTail {h p d cap n} (decoded : op p = some (.leafTail d cap)) (callee : leaf h p d n) :
      Returns op pick leaf h p (1+n)

theorem composed {env summary table} (checked : certificate env summary table = true)
    (pick : List Nat → Nat → Bool) (leaf : List Nat → Nat → Nat → Nat → Prop)
    (total : ∀ h p d cap, summary p d = some cap → ∃ n, leaf h p d n ∧ n ≤ cap)
    (h : List Nat) (pc : Nat) (positive : 0 < creditAt table pc) :
    ∃ n, Returns (fun p => decodeOp env summary p (lookup table p)) pick leaf h pc n ∧ n ≤ creditAt table pc := by
  let program := fun p => decodeOp env summary p (lookup table p)
  let r := creditAt table
  suffices aux : ∀ bound pc h, 0 < r pc → r pc ≤ bound → ∃ n, Returns program pick leaf h pc n ∧ n ≤ r pc from
    aux (r pc) pc h positive (Nat.le_refl _)
  intro bound
  induction bound using Nat.strongRecOn with
  | ind bound ih =>
    intro p h pos le
    have good := found table p checked pos
    change ((program p).map (fun op => fits r (r p) op && available summary p op)).getD false = true at good
    cases eq : program p with
    | none => simp [eq] at good
    | some t =>
      simp only [eq, Option.map_some, Option.getD_some, Bool.and_eq_true] at good
      obtain ⟨good,registered⟩ := good
      have recurse (q : Nat) (inTable : 0 < r q) (less : r q < r p) (path : List Nat) :=
        ih (r q) (by omega) q path inTable (Nat.le_refl _)
      cases t with
      | ret => exact ⟨1,.ret eq,by omega⟩
      | go q =>
        simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at good
        obtain ⟨n,done,cap⟩ := recurse q good.1 good.2 h
        exact ⟨_,.go eq done,by omega⟩
      | choose a b =>
        simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at good
        cases ch : pick h p with
        | false =>
          obtain ⟨n,done,cap⟩ := recurse b good.1.2 (by omega) h
          exact ⟨_,.choose eq (by simpa [ch] using done),by omega⟩
        | true =>
          obtain ⟨n,done,cap⟩ := recurse a good.1.1 (by omega) h
          exact ⟨_,.choose eq (by simpa [ch] using done),by omega⟩
      | call d q =>
        simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at good
        obtain ⟨n,done,lim⟩ := recurse d good.1.1 (by omega) (p::h)
        obtain ⟨c,afterCall,cap⟩ := recurse q good.1.2 (by omega) h
        exact ⟨_,.call eq done afterCall,by omega⟩
      | leafCall d q cap =>
        simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at good
        obtain ⟨n,done,lim⟩ := total h p d cap (by simpa [available] using registered)
        obtain ⟨c,afterCall,clim⟩ := recurse q good.1 (by omega) h
        exact ⟨_,.leafCall eq done afterCall,by omega⟩
      | leafTail d cap =>
        simp only [fits,decide_eq_true_eq] at good
        obtain ⟨n,done,lim⟩ := total h p d cap (by simpa [available] using registered)
        exact ⟨_,.leafTail eq done,by omega⟩

end Norito.Release.Acyclic
