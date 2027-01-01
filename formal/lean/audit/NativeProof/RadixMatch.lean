import audit.NativeProof.RadixMatchSource

namespace NativeProof.RadixSyntax

inductive ArgSort | int | list | prop deriving DecidableEq
inductive Kind | power | width (r : Int) | marked | shortest (r : Int) deriving DecidableEq

/-- Return the candidate literal only from the node that `base_of` inspects. A
successful arm still compares the entire selected expression with the
extracted term, including each occurrence of the recursive call head. -/
def cutoff : E → Option Int
  | .ite (.bin .lt _ (.num r)) _ _ => if minimum ≤ r ∧ r ≤ maximum then some r else none
  | _ => none

def allBytes (s : Nat) : E → Bool
  | t@(.allI j _) => decide (t = wf (.s s) j 0 255)
  | _ => false

/-- The result sort and every parameter sort are part of recognition. -/
def asPower (f : Head) (b n : Nat) : E → Option Kind
  | .ite guard body dflt =>
    if guard=powerGuard (.i b) (.i n) ∧ body=powerYes f (.i b) (.i n) ∧ dflt=.num 0 then some .power else none
  | _ => none
def asWidth (f : Head) (v : Nat) : E → Option Kind
  | .ite guard body dflt => match cutoff body with
    | none => none
    | some r => if guard=.bin .ge (.i v) (.num 0) ∧ body=widthYes f (.i v) (.num r) ∧ dflt=.num 0
        then some (.width r) else none
  | _ => none
def asMarked (f : Head) (s i n b m v : Nat) : E → Option Kind
  | .ite guard body dflt =>
    if conjunct (.bin .ge (.i n) (.num 0)) guard ∧ body=markedYes f (.s s) (.i i) (.i n) (.i b) (.i m) (.i v)
        ∧ dflt=.no then some .marked else none
  | _ => none
def asShort (f : Head) (s i v : Nat) : E → Option Kind
  | .ite (.bin .conj wf_ positive) (.ite range body fail) dflt => match cutoff body with
    | none => none
    | some r => if allBytes s wf_ ∧ positive=.bin .ge (.i v) (.num 0) ∧ range=bounds (.s s) (.i i)
        ∧ body=shortYes f (.s s) (.i i) (.i v) (.num r) ∧ fail=.no ∧ dflt=.no
      then some (.shortest r) else none
  | _ => none

def recognize (f : Head) (xs : List (Nat × ArgSort)) (result : ArgSort) (t : E) : Option Kind :=
  match xs,result with
  | [(b,.int),(n,.int)],.int => asPower f b n t
  | [(v,.int)],.int => asWidth f v t
  | [(s,.list),(i,.int),(n,.int),(b,.int),(m,.int),(v,.int)],.prop => asMarked f s i n b m v t
  | [(s,.list),(i,.int),(v,.int)],.prop => asShort f s i v t
  | _,_ => none

@[simp] theorem proj_int (v : Int) : (V.z v).int = v := rfl
@[simp] theorem proj_seq (v : List Int) : (V.ls v).list = v := rfl
@[simp] theorem proj_prop (v : Prop) : (V.p v).holds ↔ v := Iff.rfl
@[simp] theorem ite_prop (v : Prop) [Decidable v] (a b : V) :
    (if v then a else b).holds ↔ if v then a.holds else b.holds := by split <;> rfl
@[simp] theorem ite_int (v : Prop) [Decidable v] (a b : V) :
    (if v then a else b).int = if v then a.int else b.int := by split <;> rfl

theorem cutoff_range (t : E) (r : Int) (found : cutoff t = some r) : 2 ≤ r ∧ r ≤ 65536 := by
  unfold cutoff at found
  split at found <;> try contradiction
  split at found <;> simp_all [minimum,maximum]

theorem allBytes_holds (w : World) (ρ : Env) (s : Nat) (t : E) (ok : allBytes s t = true) :
    (eval w ρ t).holds ↔ ∀ a, 0 ≤ a → a < Makoto.Seq.len (ρ.seqs s) →
        0 ≤ Makoto.Seq.get (ρ.seqs s) a ∧ Makoto.Seq.get (ρ.seqs s) a ≤ 255 := by
  cases t <;> simp only [allBytes,decide_eq_true_eq,Bool.false_eq_true] at ok
  rw [ok]
  exact wf_sem ..

def powerCall (w : World) (f : Head) (r n : Int) := (w.call f [.z r,.z n]).int
def widthCall (w : World) (f : Head) (v : Int) := (w.call f [.z v]).int
def shortCall (w : World) (f : Head) (s : List Int) (i v : Int) := (w.call f [.ls s,.z i,.z v]).holds
def markCall (w : World) (f : Head) (s : List Int) (i n b m v : Int) :=
  (w.call f [.ls s,.z i,.z n,.z b,.z m,.z v]).holds

theorem power_eq (w : World) (ρ : Env) (f : Head) (b n : Nat) (t : E)
    (ok : recognize f [(b,.int),(n,.int)] .int t = some .power) :
    (eval w ρ t).int = if 0 < ρ.ints b ∧ 0 ≤ ρ.ints n then
      if ρ.ints n=0 then 1 else ρ.ints b * powerCall w f (ρ.ints b) (ρ.ints n-1) else 0 := by
  cases t <;> simp only [recognize,asPower] at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i h
  obtain ⟨rfl,rfl,rfl⟩ := h
  classical
  simp [powerGuard,powerYes,eval,interp,powerCall]

theorem width_eq (w : World) (ρ : Env) (f : Head) (v : Nat) (t : E) (r : Int)
    (ok : recognize f [(v,.int)] .int t = some (.width r)) :
    2 ≤ r ∧ r ≤ 65536 ∧ (eval w ρ t).int = if 0 ≤ ρ.ints v then
      if ρ.ints v < r then 1 else 1+widthCall w f (ρ.ints v/r) else 0 := by
  cases t <;> simp only [recognize,asWidth] at ok <;> try contradiction
  rename_i dom body dflt
  cases q : cutoff body with
  | none => simp [q] at ok
  | some d =>
    simp only [q] at ok
    split at ok <;> try contradiction
    rename_i h
    have id : d=r := by simpa using ok
    subst d
    obtain ⟨lo,hi⟩ := cutoff_range body r q
    obtain ⟨rfl,rfl,rfl⟩ := h
    refine ⟨lo,hi,?_⟩
    classical
    simp [widthYes,eval,interp,widthCall]

/-- Success of a marked predicate only implies its exact digit recurrence.
The matcher admits arbitrary extra conjuncts in the totalization guard. -/
theorem marked_eq (w : World) (ρ : Env) (f : Head) (s i n b m v : Nat) (t : E)
    (accepted : recognize f [(s,.list),(i,.int),(n,.int),(b,.int),(m,.int),(v,.int)] .prop t = some .marked)
    (ok : (eval w ρ t).holds) : 0 ≤ ρ.ints n ∧ (ρ.ints n=0 ∨
      Makoto.Seq.get (ρ.seqs s) (ρ.ints i) = ρ.ints m + (ρ.ints v)%(ρ.ints b) ∧
      markCall w f (ρ.seqs s) (ρ.ints i+1) (ρ.ints n-1) (ρ.ints b) (ρ.ints m) (ρ.ints v/ρ.ints b)) := by
  cases t <;> simp only [recognize,asMarked] at accepted <;> try contradiction
  rename_i dom body dflt
  split at accepted <;> try contradiction
  rename_i h
  obtain ⟨found,rfl,rfl⟩ := h
  classical
  by_cases hd : (eval w ρ dom).holds
  · have hn := conjunct_holds w ρ dom _ found hd
    refine ⟨hn,?_⟩
    by_cases zero : ρ.ints n = 0
    · exact Or.inl zero
    · right
      simpa [markedYes,eval,interp,hd,zero,markCall,ite_prop] using ok
  · simp [eval,hd] at ok

theorem short_eq (w : World) (ρ : Env) (f : Head) (s i v : Nat) (t : E) (r : Int)
    (accepted : recognize f [(s,.list),(i,.int),(v,.int)] .prop t = some (.shortest r)) :
    2 ≤ r ∧ r ≤ 65536 ∧ ((eval w ρ t).holds ↔
      (∀ j, 0 ≤ j → j < Makoto.Seq.len (ρ.seqs s) →
        0 ≤ Makoto.Seq.get (ρ.seqs s) j ∧ Makoto.Seq.get (ρ.seqs s) j ≤ 255) ∧
      0 ≤ ρ.ints v ∧ 0 ≤ ρ.ints i ∧ ρ.ints i < Makoto.Seq.len (ρ.seqs s) ∧
      (if ρ.ints v < r then Makoto.Seq.get (ρ.seqs s) (ρ.ints i) = ρ.ints v else
        Makoto.Seq.get (ρ.seqs s) (ρ.ints i) = r + (ρ.ints v)%r ∧
        shortCall w f (ρ.seqs s) (ρ.ints i+1) (ρ.ints v/r))) := by
  change asShort f s i v t = _ at accepted
  unfold asShort at accepted
  split at accepted <;> try contradiction
  rename_i wf_ positive range body fail dflt
  cases q : cutoff body with
  | none => simp [q] at accepted
  | some d =>
    simp only [q] at accepted
    split at accepted <;> try contradiction
    rename_i h
    have id : d=r := by simpa using accepted
    subst d
    obtain ⟨lo,hi⟩ := cutoff_range body r q
    obtain ⟨wfOK,rfl,rfl,rfl,rfl,rfl⟩ := h
    refine ⟨lo,hi,?_⟩
    classical
    have domain := allBytes_holds w ρ s wf_ wfOK
    by_cases small : ρ.ints v < r <;> by_cases digit : Makoto.Seq.get (ρ.seqs s) (ρ.ints i) = r+(ρ.ints v)%r <;>
      simp [shortYes,bounds,eval,interp,domain,shortCall,small,digit,and_assoc]

end NativeProof.RadixSyntax
