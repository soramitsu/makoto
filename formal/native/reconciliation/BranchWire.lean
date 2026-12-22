import BranchTransfer

/-! Each sample of the native branch observer is one byte, paired here
with its PC from the opening bank or the corresponding step packet.
The recorder and extraction of those pairs from files are external. -/
namespace NiuePay.BranchWire
open Trajectory
open Trajectory.Dispatch (Origin)
open Trajectory.Flat (layout boot)
open Trajectory.RetailTrajectory (table)
open RetailDecode (Memory)
open BranchHelper
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 7000000

abbrev Sample := Nat × Nat

def tag : Kind → Nat
  | .call => 0
  | .direct => 1
  | .ret => 2
  | .reset => 3
  | .unknown => 4

def pack (s : State) : Sample :=
  (s.pc, tag s.kind + 8*s.taken.toNat + 16*s.previousValid.toNat + 32*s.lastValid.toNat)

private def unpack (row : Sample) : State :=
  let k := match row.2 % 8 with
    | 0 => Kind.call
    | 1 => Kind.direct
    | 2 => Kind.ret
    | 3 => Kind.reset
    | _ => Kind.unknown
  ⟨row.1, k, decide (row.2 / 8 % 2 = 1),
    decide (row.2 / 16 % 2 = 1), decide (row.2 / 32 % 2 = 1)⟩

def parse (row : Sample) : Option State :=
  let s := unpack row
  if (pack s).2 = row.2 then some s else none

theorem inverse (s : State) : parse (pack s) = some s ∧ (pack s).2 < 64 := by
  rcases s with ⟨pc,k,a,b,c⟩
  cases k <;> cases a <;> cases b <;> cases c <;>
    simp [parse,unpack,pack,tag,Bool.toNat]

theorem exactByte (row : Sample) (s : State) : parse row = some s ↔ row = pack s := by
  constructor
  · intro h
    unfold parse at h
    dsimp only at h
    split at h
    · rename_i heq
      cases h
      exact Prod.ext rfl heq.symm
    contradiction
  · rintro rfl
    exact (inverse _).1

def readAll : List Sample → Option (List State)
  | [] => some []
  | r::rs => do
    let h ← parse r
    let hs ← readAll rs
    return h::hs

theorem exactStream (rows : List Sample) (states : List State) :
    readAll rows = some states ↔ rows = states.map pack := by
  induction rows generalizing states with
  | nil => cases states <;> simp [readAll]
  | cons r rs ih =>
    cases states <;> simp [readAll,bind,Option.bind_eq_some_iff,Option.pure_def,exactByte,ih]

def observe (m : Model) (a : Origin) (lse dev : Flat.State → Bool) :
    Nat → Flat.State → State → Option (List State)
  | 0, _, h => some [h]
  | k+1, s, h => do
    let (t,v,_) ← BranchOperands.issue m a lse dev s h
    let hs ← observe m a lse dev k t v
    return h::hs

def accepts (m : Model) (a : Origin) (lse dev : Flat.State → Bool)
    (n : Nat) (s : Flat.State) (h : State) (rows : List Sample) : Bool :=
  match observe m a lse dev n s h, readAll rows with
  | some hs, some xs => decide (xs = hs)
  | _, _ => false

variable {m : Model} {a : Origin} {lse dev : Flat.State → Bool}
  {s t : Flat.State} {h z : State} {ev : List (Option Nat)}
  {o : Origin} {img : Image} {i n : Nat} {x y : Machine}

theorem faithful (ok : BranchOperands.drive m a lse dev n s h = some (t,z,ev)) :
    ∃ hs, observe m a lse dev n s h = some hs ∧ hs.length = n+1 ∧
      hs.head? = some h ∧ hs.getLast? = some z := by
  induction n generalizing s h ev with
  | zero =>
    rw [BranchOperands.drive] at ok
    cases ok
    exact ⟨[z],rfl,rfl,rfl,rfl⟩
  | succ n ih =>
    rw [BranchOperands.drive] at ok
    simp only [bind,Option.bind_eq_some_iff,Option.pure_def] at ok
    obtain ⟨⟨u,v,e⟩,edge,⟨t',z',es⟩,ran,eq⟩ := ok
    cases eq
    obtain ⟨hs,seen,len,_,last⟩ := ih ran
    refine ⟨h::hs,?_,by simp [len],rfl,?_⟩
    · simp only [observe,edge,bind,Option.bind_some,seen,Option.pure_def]
    · cases hs with
      | nil => contradiction
      | cons => exact last

theorem unique {hs : List State} (seen : observe m a lse dev n s h = some hs)
    (rows : List Sample) : accepts m a lse dev n s h rows = true ↔ rows = hs.map pack := by
  rw [← exactStream]
  unfold accepts
  rw [seen]
  cases readAll rows <;> simp

/-- All matched projections, even with different memory feature selectors
and surrounding memory, give exactly the same stream of raw state samples. -/
theorem matched (ok : Trajectory.run (projected o img) n i x = some y)
    (fits : y.1.pc < 2^64) (valid : Valid m) (start : h.pc = x.1.pc)
    (b : Origin) (l d : Flat.State → Bool) (extra other : Memory) :
    observe m a lse dev n (layout img extra x) h =
      observe m b l d n (layout img other x) h := by
  induction n generalizing x i h with
  | zero => rfl
  | succ n ih =>
    change (projected o img i x).bind (Trajectory.run (projected o img) n (i+1)) = some y at ok
    obtain ⟨u,edge,rest⟩ := Option.bind_eq_some_iff.mp ok
    have small := bound rest fits
    obtain ⟨_,_,all⟩ := one edge small
    obtain ⟨v,r,addr,left⟩ := all m valid a lse dev extra h start
    obtain ⟨w,r',_,right⟩ := all m valid b l d other h start
    cases Option.some.inj (r.symm.trans r')
    simp only [observe,BranchOperands.sameIssue edge small,left,right,bind,Option.bind_some,
      ih rest addr]

#print axioms inverse
#print axioms exactByte
#print axioms exactStream
#print axioms faithful
#print axioms unique
#print axioms matched


open BranchArbitrary (bounded)
variable {m' : Model}

/-- Any in-scope prefix, including one stopped by a missing read, has
one accepted stream. Its first sample is the observed opening bank. -/
theorem arbitrary (valid : Valid m) (eq : m = m') (n : Nat)
    (s : Flat.State) (h : State) (start : h.pc = s.pc) :
    let r := Prefix.run bounded n s
    Prefix.Boundary bounded n r ∧
      ∃ rows : List Sample, rows.length = r.trace.length + 1 ∧ rows.head? = some (pack h) ∧
        ∀ l d raw,
          (accepts m .sail l d r.trace.length s h raw = true ↔ raw = rows) ∧
          (accepts m' .generated l d r.trace.length s h raw = true ↔ raw = rows) := by
  subst m'
  have common (budget : Nat) (state : Flat.State) (z : State) (init : z.pc = state.pc) :
      ∃ hs, ∀ o l d,
        observe m o l d (Prefix.run bounded budget state).trace.length state z = some hs := by
    induction budget generalizing state z with
    | zero => exact ⟨[z],fun _ _ _ => rfl⟩
    | succ n ih =>
      rw [Prefix.run]
      split
      · exact ⟨[z],fun _ _ _ => rfl⟩
      · rename_i w read
        split
        · rename_i site
          split
          · exact ⟨[z],fun _ _ _ => rfl⟩
          · rename_i e ok
            obtain ⟨v,next,stepEq⟩ := BranchArbitrary.retire read site ok m valid z init
            obtain ⟨hs,rest⟩ := ih (Flat.commit state e) v.state next
            refine ⟨z::hs,?_⟩
            intro o l d
            simp only [observe,stepEq,bind,Option.bind_some,rest,Option.pure_def]
        · exact ⟨[z],fun _ _ _ => rfl⟩
  obtain ⟨hs,all⟩ := common n s h start
  obtain ⟨_,_,_,_,live⟩ := BranchArbitrary.advance m valid n s h start
  let off : Flat.State → Bool := fun _ => false
  obtain ⟨_,seen,len,first,_⟩ := faithful (live .sail off off)
  cases Option.some.inj (seen.symm.trans (all .sail off off))
  refine ⟨Prefix.boundary _ _ _,hs.map pack,by rw [List.length_map,len],?_,?_⟩
  · rw [List.head?_map,first]
    rfl
  · exact fun l d raw => ⟨unique (all .sail l d) raw, unique (all .generated l d) raw⟩

private theorem finalFlags {e : Option Nat}
    (ret : (Flat.fetch s.bytes s.pc).bind (select a s) = some (.branch 0x340000000 .ret))
    (ok : issue m a lse dev s h = some (t,z,e)) :
    z.taken = true ∧ z.previousValid = false ∧ z.lastValid = false := by
  obtain ⟨w,read,chosen⟩ := Option.bind_eq_some_iff.mp ret
  simp only [issue,read,chosen,bind,Option.bind_some] at ok
  obtain ⟨_,_,out⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,action,eq⟩ := Option.bind_eq_some_iff.mp out
  cases eq
  simp only [BranchHelper.step,bind] at action
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp action
  cases eq
  exact ⟨rfl,rfl,rfl⟩

theorem flags (ok : Trajectory.run (projected o img) n i x = some y)
    (pos : 0 < n) (halt : y.1.pc = 0x340000000)
    (valid : Valid m) (extra : Memory) (start : h.pc = x.1.pc)
    (ran : BranchOperands.drive m a lse dev n (layout img extra x) h = some (t,z,ev)) :
    z.taken = true ∧ z.previousValid = false ∧ z.lastValid = false := by
  have fits : y.1.pc < 2^64 := by rw [halt]; decide
  induction n generalizing x i h ev with
  | zero => contradiction
  | succ n ih =>
    change (projected o img i x).bind (Trajectory.run (projected o img) n (i+1)) = some y at ok
    obtain ⟨u,edge,rest⟩ := Option.bind_eq_some_iff.mp ok
    have small := bound rest fits
    obtain ⟨_,_,all⟩ := one edge small
    obtain ⟨v,_,addr,live⟩ := all m valid a lse dev extra h start
    rw [BranchOperands.drive,BranchOperands.sameIssue edge small,live] at ran
    simp only [bind,Option.bind_some] at ran
    obtain ⟨⟨_,_,es⟩,tail,eq⟩ := Option.bind_eq_some_iff.mp ran
    cases eq
    by_cases empty : n = 0
    · subst n
      change some u = some y at rest
      cases rest
      rw [BranchOperands.drive] at tail
      cases tail
      exact finalFlags (BranchHalt.lastSelector edge halt a extra).1 live
    · exact ih rest (Nat.pos_of_ne_zero empty) addr tail

def Retail (left right : Model) : Prop :=
  ∃ rows : List Sample, rows.length = 20069980 ∧
    rows.head? = some (Trajectory.start.1.pc,11) ∧
    rows.getLast? = some (0x340000000,10) ∧
    ∀ extra lse dev raw, let s := boot extra
      let initial := opened s.pc .reset false
      (accepts left .sail lse dev 20069979 s initial raw = true ↔ raw = rows) ∧
      (accepts right .generated lse dev 20069979 s initial raw = true ↔ raw = rows)

/-- Applies to any verified pair with the newer writes. The initial last-valid
bit is false. Boot emits RESET and taken (11), the final RET emits 10. -/
theorem retail (pair : BranchTransfer.Matches m m') : Retail m m' := by
  obtain ⟨u,ok,_⟩ := Option.map_eq_some_iff.mp (RetailTrajectory.agreement .sail).2
  obtain ⟨_,r,stop,ran⟩ := Flat.retail
  let empty : Memory := fun _ => none
  let off : Flat.State → Bool := fun _ => false
  have same : layout table empty u = layout table empty r :=
    Option.some.inj ((Flat.trajectory .sail ok _).symm.trans (ran .sail _).1)
  have halt : u.1.pc = 0x340000000 := (congrArg Flat.State.pc same).trans stop
  let init := opened Trajectory.start.1.pc .reset false
  obtain ⟨v,es,pc,ret,all⟩ := BranchTransfer.landing pair ok (by decide) halt init rfl
  have live := (all empty off off).1
  obtain ⟨taken,previous,last⟩ := flags ok (by decide) halt pair.1 empty rfl live
  obtain ⟨hs,seen,len,first,final⟩ := faithful live
  refine ⟨hs.map pack,by rw [List.length_map,len],?_,?_,?_⟩
  · rw [List.head?_map,first]
    rfl
  · rw [List.getLast?_map,final,Option.map_some]
    simp only [pack,pc,ret,taken,previous,last]
    rfl
  · intro extra lse dev raw
    have oneSide (a : Origin) : observe m a lse dev 20069979 (boot extra) init = some hs :=
      (matched ok (by rw [halt]; decide) pair.1 (h := init) rfl .sail off off extra empty).trans seen
    have eq := pair.2.2.2
    subst m'
    exact ⟨unique (oneSide .sail) raw,unique (oneSide .generated) raw⟩

#print axioms arbitrary
#print axioms flags
#print axioms retail
end NiuePay.BranchWire
