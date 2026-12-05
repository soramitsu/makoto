import audit.NativeProof.RadixRangeWalk
import audit.NativeProof.RadixCodecSource

namespace NativeProof.RadixSyntax
open Makoto.Seq
open NativeProof.RadixRange (R)

structure RawCodec where
  domain : E
  range : R .prop
  digit : E
  whenOutside : E
  whenInvalid : E

/-- Ukehi's four raw forms of a conditional share these three data parts.
A proof bound by dite is inaccessible to the accepted digit expressions.
For the range, RadixRange tracks exactly which parameters and aliases are
available, including while visiting the dependent conditional. -/
noncomputable def RawCodec.interpret (d : RawCodec) (w : World) (ρ : Env) (witness : Int) : Prop :=
  @ite _ (eval w ρ d.domain).holds (Classical.propDecidable _)
    (@ite _ (RadixRange.ev ρ witness d.range) (Classical.propDecidable _)
      (eval w ρ d.digit).holds (eval w ρ d.whenOutside).holds)
    (eval w ρ d.whenInvalid).holds

/-- Successful decoded fields of radix_codec_radix. The element interval
is genuinely arbitrary here, in contrast with the observed-body checker. -/
structure RawMatch (d : RawCodec) (f : Head) (s i v j : Nat) (lo hi r : Int) : Prop where
  min : codecMinimum ≤ r
  domain : d.domain = .bin .conj (wf (.s s) j lo hi) (.bin .ge (.i v) (.num 0))
  range : RadixRange.Trace [s,i,v] [] d.range (RadixRange.legal s i)
  digit : d.digit = codecYes f (.s s) (.i i) (.i v) (.num r)
  outside : d.whenOutside = .no
  invalid : d.whenInvalid = .no

private def exactRange (s i : Nat) : R .prop → Bool
  | .both (.le (.lit n) (.iv a)) (.lt (.iv b) (.len (.seq w))) =>
    decide (n=0 ∧ a=i ∧ b=i ∧ w=s)
  | _ => false

private theorem exact_range (s i : Nat) (t : R .prop) (ok : exactRange s i t = true) :
    t = RadixRange.legal s i := by
  unfold exactRange at ok
  split at ok <;> try contradiction
  obtain ⟨rfl,rfl,rfl,rfl⟩ := decide_eq_true_eq.mp ok
  rfl

/-- Compare the arbitrary extracted literal and quantifier-binder fields,
normalize the original cursor guard with Ukehi's budget of 64 nodes, and
compare its result to the exact range required by the raw matcher. -/
def acceptsRaw (d : RawCodec) (f : Head) (s i v j : Nat) (lo hi r : Int) : Bool :=
  match RadixRange.walk [s,i,v] d.range [] cursorFuel with
  | none => false
  | some (range,_) => exactRange s i range && decide (codecMinimum ≤ r ∧
      d.domain = .bin .conj (wf (.s s) j lo hi) (.bin .ge (.i v) (.num 0)) ∧
      d.digit = codecYes f (.s s) (.i i) (.i v) (.num r) ∧ d.whenOutside = .no ∧ d.whenInvalid = .no)

theorem accepts_raw (d : RawCodec) (f : Head) (s i v j : Nat) (lo hi r : Int)
    (ok : acceptsRaw d f s i v j lo hi r = true) : RawMatch d f s i v j lo hi r := by
  unfold acceptsRaw at ok
  split at ok <;> try contradiction
  rename_i norm remaining done
  obtain ⟨range,other⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨minimum,domain,digit,low,high⟩ := decide_eq_true_eq.mp other
  obtain rfl := exact_range s i norm range
  exact ⟨minimum,domain,RadixRange.walk_trace _ _ _ _ _ _ done,digit,low,high⟩

def InDomain (s : List Int) (lo hi : Int) := ∀ j, 0 ≤ j → j < len s → lo ≤ get s j ∧ get s j ≤ hi

theorem raw_equation (w : World) (ρ : Env) (f : Head) (d : RawCodec) (s i v j : Nat)
    (lo hi r witness : Int) (matched : RawMatch d f s i v j lo hi r) :
    2 ≤ r ∧ (d.interpret w ρ witness ↔ InDomain (ρ.seqs s) lo hi ∧ 0 ≤ ρ.ints v ∧
      0 ≤ ρ.ints i ∧ ρ.ints i < len (ρ.seqs s) ∧
      (if ρ.ints v < r then get (ρ.seqs s) (ρ.ints i) = ρ.ints v else
        get (ρ.seqs s) (ρ.ints i) = r+(ρ.ints v)%r ∧ shortCall w f (ρ.seqs s) (ρ.ints i+1) (ρ.ints v/r))) := by
  refine ⟨matched.min,?_⟩
  classical
  have rangeIff := RadixRange.bounds_iff s i v d.range matched.range ρ witness
  unfold RawCodec.interpret
  rw [matched.domain,matched.digit,matched.outside,matched.invalid]
  have dom : (eval w ρ (wf (.s s) j lo hi)).holds ↔ InDomain (ρ.seqs s) lo hi := wf_sem ..
  by_cases small : ρ.ints v < r <;> by_cases digit : get (ρ.seqs s) (ρ.ints i)=r+(ρ.ints v)%r <;>
    simp [codecYes,eval,interp,dom,rangeIff,shortCall,small,digit,and_assoc]

def RawLaw (lo hi r : Int) (enc : List Int → Int → Int → Prop) :=
  ∀ s i v, enc s i v ↔ InDomain s lo hi ∧ 0 ≤ v ∧ 0 ≤ i ∧ i < len s ∧
    (if v < r then get s i = v else get s i = r+v%r ∧ enc s (i+1) (v/r))

theorem raw_decl (w : World) (f : Head) (d : RawCodec) (s i v j : Nat) (lo hi r : Int)
    (fresh : i ≠ v) (matched : RawMatch d f s i v j lo hi r)
    (eqn : ∀ ρ : Env, shortCall w f (ρ.seqs s) (ρ.ints i) (ρ.ints v) ↔ d.interpret w ρ 0) :
    2 ≤ r ∧ RawLaw lo hi r (shortCall w f) := by
  refine ⟨matched.min,?_⟩
  intro seq at_ value
  let ρ : Env := ⟨fun id => if id=i then at_ else value,fun _ => seq⟩
  have h := (eqn ρ).trans (raw_equation w ρ f d s i v j lo hi r 0 matched).2
  simpa [ρ,Ne.symm fresh] using h

theorem raw_unique (r lo hi : Int) (hr : 2 ≤ r) (enc : List Int → Int → Int → Prop)
    (law : RawLaw lo hi r enc) (s : List Int) (i x y : Int) (hx : enc s i x) (hy : enc s i y) : x=y := by
  apply Derivation.radix_unique r hr (get s) (enc s) _ i x y hx hy
  intro pos v h
  have eq := (law s pos v).mp h
  exact ⟨eq.2.1,eq.2.2.2.2⟩

/-- Successful checks in encoded_prefix_ranges and prefix_codec fix these
argument positions and the two guarded arms. The pure common predicate,
width function and fixed reader can have arbitrary interpretations here. -/
def Wrapper (common : List Int → Int → Int → Bool → Int → Prop)
    (width : Int → Int) (digits : List Int → Int → Int → Prop)
    (count : Int) (fixed : List Int → Int → Int → Int) (s : List Int) (i end_ : Int)
    (mode : Bool) (v : Int) := wrapperBody (common s i end_ mode v) (digits s i v) mode
      i end_ (width v) count (fixed s i count) v

theorem wrapper_unique (r lo hi : Int) (hr : 2 ≤ r) (enc : List Int → Int → Int → Prop)
    (law : RawLaw lo hi r enc) (common : List Int → Int → Int → Bool → Int → Prop)
    (width : Int → Int) (count : Int) (fixed : List Int → Int → Int → Int)
    (s : List Int) (i e f x y : Int) (mode : Bool)
    (one : Wrapper common width enc count fixed s i e mode x)
    (two : Wrapper common width enc count fixed s i f mode y) : e=f ∧ x=y := by
  exact Derivation.prefix_unique mode i count width (enc s i) (fixed s i count)
    (raw_unique _ _ _ hr enc law s i) (fun end_ v => Wrapper common width enc count fixed s i end_ mode v)
    (fun _ _ h => h.2) e f x y one two

end NativeProof.RadixSyntax
