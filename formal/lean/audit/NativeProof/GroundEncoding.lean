import audit.NativeProof.RadixDeclaration
import audit.NativeProof.RadixCodec
import audit.NativeProof.GroundValues

namespace NativeProof.GroundEncoding
open Derivation

/-- The accepted predicate's forward equation at every recursive call,
including the input bounds. It can include additional source guards. -/
def Law (r length : Int) (cell : Int → Int) (enc : Int → Int → Prop) : Prop :=
  ∀ i v, enc i v → 0≤v ∧ i<length ∧
    (if v<r then cell i=v else cell i=r+v%r ∧ enc (i+1) (v/r))

theorem recognized_radix (w : RadixSyntax.World) (f : RadixSyntax.Head) (s i v : Nat)
    (body : RadixSyntax.E) (r : Int) (fresh : i ≠ v)
    (recognized : RadixSyntax.recognize f [(s,.list),(i,.int),(v,.int)] .prop body=some (.shortest r))
    (published : RadixSyntax.Publishes w f [(s,.list),(i,.int),(v,.int)] body) (xs : List Int) :
    2≤r ∧ Law r (Makoto.Seq.len xs) (Makoto.Seq.get xs) (RadixSyntax.shortCall w f xs) := by
  obtain ⟨lo,_,law⟩ := RadixSyntax.short_decl w f s i v body r fresh recognized published
  refine ⟨lo,?_⟩
  intro j x ok
  obtain ⟨_,positive,_,bound,step⟩ := (law xs j x).mp ok
  exact ⟨positive,bound,step⟩

/-- Ukehi's raw-body matcher permits arbitrary source element bounds.
The compact scans only need the forward domain and radix equations. -/
theorem raw_radix (w : RadixSyntax.World) (f : RadixSyntax.Head) (d : RadixSyntax.RawCodec)
    (s i v j : Nat) (lo hi r : Int) (fresh : i≠v)
    (admitted : RadixSyntax.RawMatch d f s i v j lo hi r)
    (published : ∀ ρ : RadixSyntax.Env, RadixSyntax.shortCall w f (ρ.seqs s) (ρ.ints i) (ρ.ints v) ↔ d.interpret w ρ 0)
    (xs : List Int) : 2≤r ∧ Law r (Makoto.Seq.len xs) (Makoto.Seq.get xs) (RadixSyntax.shortCall w f xs) := by
  obtain ⟨minRadix,law⟩ := RadixSyntax.raw_decl w f d s i v j lo hi r fresh admitted published
  refine ⟨minRadix,?_⟩
  intro at_ value ok
  obtain ⟨_,nonneg,_,bound,step⟩ := (law xs at_ value).mp ok
  exact ⟨nonneg,bound,step⟩

def outside (known : Option Int) (i : Int) := known.any (fun n => decide (i≥n))
def conflict (observed : Option Int) (expected : Int) := observed.any (fun v => v != expected)

def observedAt (read : Int → Option Int) (cell : Int → Int) := ∀ i x, read i=some x → cell i=x
def lengthAgrees (known : Option Int) (actual : Int) := ∀ n, known=some n → actual=n

private theorem inside (h : lengthAgrees known length) (bound : i<length) : outside known i=false := by
  cases known with
  | none => rfl
  | some n => have eqn := h n rfl; simp [outside,←eqn,Int.not_le.mpr bound]

private theorem compatible {read : Int → Option Int} {cell : Int → Int} (h : observedAt read cell) (i : Int) : conflict (read i) (cell i)=false := by
  cases seen : read i with
  | none => rfl
  | some x => simp [conflict,h _ _ seen]

/-- Forward observations when the predicate value is known. Exhaustion or
an unrepresentable host index may stop earlier than the full encoding. -/
def forward (r : Int) (len : Option Int) (read : Int → Option Int) :
    Nat → Int → Int → List (Int×Int) × Bool
  | 0,_,_ => ([],false)
  | n+1,i,v =>
    if outside len i then ([],true) else
    let digit := if v<r then v else r+v%r
    if conflict (read i) digit then ([(i,digit)],true) else
    if v<r then ([(i,digit)],false) else
    let tail := forward r len read n (i+1) (v/r)
    ((i,digit)::tail.1,tail.2)

theorem forward_sound (r len : Int) (cell : Int → Int) (enc : Int → Int → Prop)
    (law : Law r len cell enc) (known : Option Int) (read : Int → Option Int)
    (length : lengthAgrees known len) (obs : observedAt read cell) (n : Nat) (i v : Int) (ok : enc i v) :
    let result := forward r known read n i v
    result.2=false ∧ ∀ p ∈ result.1, cell p.1=p.2 := by
  induction n generalizing i v with
  | zero => simp [forward]
  | succ n ih =>
    obtain ⟨_,bound,raw⟩ := law _ _ ok
    have yes := inside length bound
    by_cases stop : v<r
    · simp only [if_pos stop] at raw
      have h := compatible obs i
      rw [raw] at h
      simp [forward,yes,stop,h,raw]
    · simp only [if_neg stop] at raw
      have h := compatible obs i
      obtain ⟨good,rest⟩ := ih _ _ raw.2
      rw [raw.1] at h
      simp only [forward,yes,Bool.false_eq_true,↓reduceIte,if_neg stop,h]
      refine ⟨good,?_⟩
      intro p member
      rcases List.mem_cons.mp member with hit | more
      · subst p; exact raw.1
      · exact rest p more

/-- Conditions able to set the conflict flag in the reverse compact scan.
Missing cells stop inference. An exact recheck independently controls a
candidate value or end index when the scan reaches a terminal digit. -/
def reverseConflict (r : Int) (len : Option Int) (read : Int → Option Int) : Nat → Int → Bool → Bool
  | 0,_,_ => false
  | n+1,i,later =>
    if outside len i then true else match read i with
      | none => false
      | some b =>
        if b<0 || b/r≥2 || (later && b==0) then true else
        if b<r then false else reverseConflict r len read n (i+1) true

theorem reverse_sound (r len : Int) (hr : 2≤r) (cell : Int → Int) (enc : Int → Int → Prop)
    (law : Law r len cell enc) (known : Option Int) (read : Int → Option Int)
    (length : lengthAgrees known len) (obs : observedAt read cell) (n : Nat) (i v : Int)
    (later : Bool) (nonzero : later=true → 0<v) (ok : enc i v) :
    reverseConflict r known read n i later=false := by
  induction n generalizing i v later with
  | zero => rfl
  | succ n ih =>
    obtain ⟨nonneg,bound,raw⟩ := law _ _ ok
    rw [reverseConflict,if_neg (by simp [inside length bound])]
    cases seen : read i with
    | none => rfl
    | some b =>
      have observed := obs _ _ seen
      by_cases stop : v<r
      · simp only [if_pos stop] at raw
        have eqb : b=v := observed.symm.trans raw
        have div : v/r<2 := (Int.ediv_lt_iff_lt_mul (by omega)).mpr (by omega)
        cases later <;> simp_all <;> omega
      · simp only [if_neg stop] at raw
        have eqb : b=r+v%r := observed.symm.trans raw.1
        obtain ⟨blo,bhi,pos⟩ := marked_digit r v hr (by omega)
        have div : b/r<2 := (Int.ediv_lt_iff_lt_mul (by omega)).mpr (by omega)
        have tail := ih _ _ true (fun _ => pos) raw.2
        simp [show ¬b<0 by omega, show ¬b/r≥2 by omega,show b≠0 by omega,show ¬b<r by omega,tail]

theorem candidate_value (r len : Int) (hr : 2≤r) (cell : Int → Int) (enc : Int → Int → Prop)
    (law : Law r len cell enc) (at_ expected proposal : Int)
    (fact : enc at_ expected) (checked : enc at_ proposal) : expected=proposal := by
  apply radix_unique r hr cell enc _ at_ expected proposal fact checked
  intro i v hv
  have e := law i v hv
  exact ⟨e.1,e.2.2⟩

theorem candidate_prefix (r len : Int) (hr : 2≤r) (cell : Int → Int) (enc : Int → Int → Prop)
    (law : Law r len cell enc) (at_ width fixed : Int) (groups : Int→Int) (mode : Bool)
    (accepts : Int→Int→Prop)
    (meaning : ∀ e v, accepts e v → (mode=true → e=at_+groups v ∧ enc at_ v) ∧
                                   (mode≠true → e=at_+width ∧ fixed=v))
    (end₁ end₂ value proposal : Int) (fact : accepts end₁ value) (checked : accepts end₂ proposal) :
    end₁=end₂ ∧ value=proposal :=
  prefix_unique mode at_ width groups _ fixed (candidate_value r len hr cell enc law at_)
    accepts meaning _ _ _ _ fact checked

/-- Dropping the candidate recheck permits a concrete value and endpoint
unrelated to the actual accepted fixed-width word. -/
theorem unchecked_candidate : (let accepts := fun e v : Int => e=8 ∧ v=17
    accepts 8 17 ∧ ¬accepts 9 18 ∧ ((8:Int)≠9 ∨ (17:Int)≠18)) := by decide

end NativeProof.GroundEncoding
