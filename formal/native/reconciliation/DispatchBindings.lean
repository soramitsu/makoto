import Dispatch

/-! Entry to an instruction decoder. The C and Sail formals are
paired positionally by the two source readers. The unit ABI uses no
data bindings. Each non-unit parameter carries a word of the declared
width on the Sail side and a 64-bit unsigned word in C. -/
namespace NiuePay.Dispatch.Binding
open SailFields (Field slice)
set_option autoImplicit false
set_option maxRecDepth 65536

structure Formal where
  sail : String
  c : String
  bits : Nat

structure Signature where
  handler : String
  params : List Formal

structure Local where
  name : String
  bits : Nat
  value : BitVec bits

def loadSail : List Formal → List Nat → Option (List Local)
  | [], [] => some []
  | p :: ps, x :: xs => do
    let rest ← loadSail ps xs
    return ⟨p.sail,p.bits,.ofNat p.bits x⟩ :: rest
  | _, _ => none

def loadC : List Formal → List Nat → Option (List (String × BitVec 64))
  | [], [] => some []
  | p :: ps, x :: xs => do
    let rest ← loadC ps xs
    return (p.c,.ofNat 64 x) :: rest
  | _, _ => none

/-- Both separate loads preserve every original value at the declared
position. No wrapping or loss of high bits can be hidden by agreement. -/
inductive Preserved : List Formal → List Nat → List Local → List (String × BitVec 64) → Prop
  | nil : Preserved [] [] [] []
  | cons {p : Formal} {x : Nat} {v : BitVec p.bits} {u : BitVec 64} {ps xs s c}
      (pos : 0 < p.bits) (width : p.bits ≤ 64)
      (exactS : v.toNat = x) (exactC : u.toNat = x)
      (rest : Preserved ps xs s c) :
      Preserved (p::ps) (x::xs) (⟨p.sail,p.bits,v⟩::s) ((p.c,u)::c)

def Ready (ps : List Formal) (xs : List Nat) : Prop :=
  (ps.map Formal.sail).Nodup ∧ (ps.map Formal.c).Nodup ∧
  ∃ s c, loadSail ps xs = some s ∧ loadC ps xs = some c ∧ Preserved ps xs s c

def fit : List Field → List Formal → Bool
  | [], [] => true
  | (_,bits)::fs, p::ps =>
    decide (p.bits = bits ∧ 0 < bits ∧ bits ≤ 64) && fit fs ps
  | _, _ => false

theorem exact_load (fs : List Field) (ps : List Formal) (h : fit fs ps = true) (w : Nat) :
    let xs := fs.map (slice w)
    ∃ s c, loadSail ps xs = some s ∧ loadC ps xs = some c ∧ Preserved ps xs s c := by
  induction fs generalizing ps with
  | nil =>
    cases ps with
    | nil => exact ⟨[],[],rfl,rfl,.nil⟩
    | cons => contradiction
  | cons f fs ih =>
    obtain ⟨off,bits⟩ := f
    cases ps with
    | nil => contradiction
    | cons p ps =>
      simp only [fit,Bool.and_eq_true_iff,decide_eq_true_eq] at h
      obtain ⟨⟨width,pos,small⟩,tail⟩ := h
      obtain ⟨s,c,hs,hc,rest⟩ := ih ps tail
      let x := slice w (off,bits)
      have bound : x < 2^bits := Nat.mod_lt _ (Nat.two_pow_pos _)
      have limit : x < 2^64 := Nat.lt_of_lt_of_le bound (Nat.pow_le_pow_right (by decide) small)
      refine ⟨⟨p.sail,p.bits,BitVec.ofNat p.bits x⟩::s,(p.c,BitVec.ofNat 64 x)::c,?_,?_,?_⟩
      · simp [loadSail,hs,x]
      · simp [loadC,hc,x]
      · refine .cons (by omega) (by omega) ?_ ?_ rest
        · rw [BitVec.toNat_ofNat,width,Nat.mod_eq_of_lt bound]
        · rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt limit]

def matchesRow (r : Row) (q : Signature) :=
  decide (q.handler = r.target ∧ (q.params.map Formal.sail).Nodup ∧
    (q.params.map Formal.c).Nodup) && fit r.fields q.params

def checked : List Row → List Signature → Bool
  | [], [] => true
  | r::rs, q::qs => matchesRow r q && checked rs qs
  | _, _ => false

def Covers (rs : List Row) (qs : List Signature) :=
  ∀ r ∈ rs, ∃ q ∈ qs, matchesRow r q = true

theorem covers {rs : List Row} {qs : List Signature} (pass : checked rs qs = true) :
    Covers rs qs := by
  induction rs generalizing qs with
  | nil => simp [Covers]
  | cons r rs ih =>
    cases qs with
    | nil => contradiction
    | cons q qs =>
      obtain ⟨good,tail⟩ := Bool.and_eq_true_iff.mp pass
      intro t mem
      rcases List.mem_cons.mp mem with rfl|m
      · exact ⟨q,.head _,good⟩
      · obtain ⟨u,h,k⟩ := ih tail t m
        exact ⟨u,.tail _ h,k⟩

theorem join {a b : List Row} {x y : List Signature} (h : Covers a x) (k : Covers b y) :
    Covers (a ++ b) (x ++ y) := by
  intro r mem
  rcases List.mem_append.mp mem with u|v
  · obtain ⟨q,l,m⟩ := h r u
    exact ⟨q,List.mem_append.mpr (.inl l),m⟩
  · obtain ⟨q,l,m⟩ := k r v
    exact ⟨q,List.mem_append.mpr (.inr l),m⟩

def Good (qs : List Signature) (res : Outcome) : Prop :=
  ∀ fn args, res.2 = .call fn args →
    ∃ q ∈ qs, q.handler = fn ∧ Ready q.params args

theorem miss (qs : List Signature) (see : Int) (loc : String) :
    Good qs (see,.undefined loc) := by
  intro fn args h
  contradiction

theorem group {rs : List Row} {qs : List Signature} (ok : Covers rs qs)
    (loc : String) (w : Nat) (see : Int) :
    Good qs (dispatch false rs loc w see) := by
  unfold dispatch choose
  cases e : rs.find? (eligible false w see) with
  | none => exact miss _ _ _
  | some r =>
    obtain ⟨q,mem,hq⟩ := ok r (List.mem_of_find?_eq_some e)
    simp only [matchesRow,Bool.and_eq_true_iff,decide_eq_true_eq] at hq
    obtain ⟨⟨name,ds,dc⟩,width⟩ := hq
    intro fn args call
    simp only [Option.map_some,Option.getD_some,Bool.false_eq_true,if_false] at call
    split at call
    · contradiction
    · cases call
      exact ⟨q,mem,name,ds,dc,exact_load _ _ width w⟩

#print axioms exact_load
#print axioms covers
#print axioms join
#print axioms group
end NiuePay.Dispatch.Binding
