import NestedLoanAccess

/-! One action consumes an actual loan from the checked call. Resolution
of an index may use the caller's original slots because snapshot protects
those slots against every exclusive root in the argument list. -/
namespace Makoto.S1.Loans.Nested

def Separated (s : Frame) (a b : Loan) := apart s a b = true ∨ apart s b a = true

structure Fixed (all : List Loan) (base s : Frame) : Prop where
  stable : Loans.stable all = true
  slots : ∀ n, protectedSlot all n → s n = base n

structure Input (entry out s : Frame) (l : Loan) : Prop where
  supported : Supported l.place.path
  read : ∃ x, Loans.read s l = some x ∧ entry l.formal = some x
  reply : l.exclusive = true → Reply entry out l

/-- A shared loan performs no write. A mutable loan writes the properly
repacked callee reply through the current root. -/
inductive Action (out s : Frame) (l : Loan) : Frame → Prop
  | skip : l.exclusive = false → Action out s l s
  | edit {p x y z} : l.exclusive = true → Focus s l p x → out l.formal = some y →
      Repack l.asSlice x y z → p.Width z → z.allowed .read = true →
      Action out s l (replace s l p z)

variable {s t u base out entry : Frame} {l a b : Loan} {all ls : List Loan}
  {p q : Path} {x y v z : Value}

theorem Input.step (h : Input entry out s l) : ∃ t, Action out s l t := by
  cases ex : l.exclusive with
  | false => exact ⟨_,.skip ex⟩
  | true =>
    obtain ⟨r,read,src⟩ := h.read
    obtain ⟨w,y,initial,reply,live,size⟩ := h.reply ex
    cases src.symm.trans initial
    obtain ⟨p,x,focus,old,shown⟩ := focus_of_read h.supported read
    obtain ⟨z,conv,same⟩ := shown.materialize size
    obtain ⟨_,_,found⟩ := focus.source
    exact ⟨_,.edit ex focus reply conv (found.transferWidth same) (conv.live old live)⟩

theorem Action.restore (h : Action out s l t) (ls : List Loan) :
    Loans.restore out (l::ls) s = Loans.restore out ls t := by
  cases h with
  | skip ex => simp [Loans.restore,ex]
  | edit ex seen reply conv size _ => simp [Loans.restore,ex,reply,seen.writes conv size]

theorem Fixed.after (fx : Fixed all base s) (aMem : a ∈ all) (h : Action out s a t) :
    Fixed all base t := by
  refine ⟨fx.stable,fun n safe => ?_⟩
  cases h with
  | skip => exact fx.slots n safe
  | edit ex => exact (slot_frame _ _ (safe a aMem ex)).trans (fx.slots n safe)

theorem Fixed.link (fx : Fixed all base s) (mem : l ∈ all)
    (h : Linked s l.place.path p) : Linked base l.place.path p :=
  h.stable fx.stable mem (fun i ok => (fx.slots i ok).symm)

theorem Separated.symm (h : Separated base a b) : Separated base b a := Or.symm h

theorem Separated.paths (fx : Fixed all base s) (sep : Separated base a b)
    (aMem : a ∈ all) (bMem : b ∈ all) (ex : a.exclusive = true)
    (eq : a.place.root = b.place.root) (left : Focus s a p x) (right : Focus s b q y) :
    p.Apart q := by
  have l := fx.link aMem left.linked
  have r := fx.link bMem right.linked
  rcases sep with h | h
  · exact l.apart r (by simpa [apart,ex,eq] using h)
  · exact (r.apart l (by simpa [apart,ex,eq] using h)).symm

private theorem afterEdit (fx : Fixed all base s) (aMem : a ∈ all)
    (ex : a.exclusive = true) (p : Path) (z : Value) :
    Fixed all base (replace s a p z) :=
  ⟨fx.stable,fun n safe => (slot_frame _ _ (safe a aMem ex)).trans (fx.slots n safe)⟩

theorem Focus.off (fx : Fixed all base s) (sep : Separated base a b)
    (aMem : a ∈ all) (bMem : b ∈ all) (ex : a.exclusive = true)
    (left : Focus s a p x) (right : Focus s b q y) (size : p.Width z) :
    Focus (replace s a p z) b q y := by
  have later := afterEdit fx aMem ex p z
  refine ⟨(fx.link bMem right.linked).stable fx.stable bMem later.slots,?_⟩
  obtain ⟨r,src,sub⟩ := right.source
  by_cases same : a.place.root = b.place.root
  · have dis := Separated.paths fx sep aMem bMem ex same left right
    obtain ⟨old,eq,found⟩ := left.source
    rw [same] at eq
    cases src.symm.trans eq
    exact ⟨_,by simp [replace,setSlot,same,src],sub.kept found dis.symm size⟩
  · exact ⟨_,(slot_frame _ _ (Ne.symm same)).trans src,sub⟩

theorem Focus.updated (fx : Fixed all base s) (mem : a ∈ all)
    (ex : a.exclusive = true) (old : Focus s a p x) (size : p.Width z) :
    Focus (replace s a p z) a p z := by
  have later := afterEdit fx mem ex p z
  obtain ⟨r,src,sub⟩ := old.source
  exact ⟨(fx.link mem old.linked).stable fx.stable mem later.slots,
    p.put r z,by simp [replace,setSlot,src],sub.written size⟩

theorem Input.after (fx : Fixed all base s) (sep : Separated base a b)
    (aMem : a ∈ all) (bMem : b ∈ all) (act : Action out s a t)
    (other : Input entry out s b) : Input entry out t b := by
  cases act with
  | skip => exact other
  | edit ex left _ _ size =>
    obtain ⟨y,src,entryEq⟩ := other.read
    obtain ⟨_,_,right,live,shown⟩ := focus_of_read other.supported src
    have next := Focus.off fx sep aMem bMem ex left right size
    exact ⟨other.supported,⟨_,next.replay live shown,entryEq⟩,other.reply⟩

def expected (entry out : Frame) (l : Loan) :=
  if l.exclusive then out l.formal else entry l.formal

theorem Action.readback (fx : Fixed all base s) (mem : a ∈ all)
    (input : Input entry out s a) (act : Action out s a t) :
    read t a = expected entry out a := by
  unfold expected
  cases act with
  | skip ex =>
    obtain ⟨_,seen,initial⟩ := input.read
    rw [ex,seen,initial]
    rfl
  | edit ex focus posted conv size live =>
    rw [if_pos ex,posted]
    exact (Focus.updated fx mem ex focus size).replay live conv.exposes

theorem Action.swap (fx : Fixed all base s) (sep : Separated base a b)
    (aMem : a ∈ all) (bMem : b ∈ all) (first : Action out s a t) (second : Action out s b u) :
    ∃ final, Action out t b final ∧ Action out u a final := by
  cases first with
  | skip ex => exact ⟨_,second,.skip ex⟩
  | @edit p x _ z ex left post conv size live =>
    cases second with
    | skip no => exact ⟨_,.skip no,.edit ex left post conv size live⟩
    | @edit q y _ w ex' right post' conv' width live' =>
      have after := Focus.off fx sep aMem bMem ex left right size
      have before := Focus.off fx sep.symm bMem aMem ex' right left width
      have equal : replace (replace s a p z) b q w = replace (replace s b q w) a p z := by
        funext n
        by_cases eq : a.place.root = b.place.root
        · have dis := Separated.paths fx sep aMem bMem ex eq left right
          obtain ⟨r,src,f⟩ := left.source
          obtain ⟨v,old,g⟩ := right.source
          rw [eq] at src
          cases src.symm.trans old
          simp [replace,setSlot,eq,src,f.commute g dis size width]
          split <;> rfl
        · by_cases ha : n = a.place.root
          · simp [replace,setSlot,ha,eq]
          · simp [replace,setSlot,ha,Ne.symm eq]
      refine ⟨_,.edit ex' after post' conv' width live',?_⟩
      rw [equal]
      exact .edit ex before post conv size live

end Makoto.S1.Loans.Nested
