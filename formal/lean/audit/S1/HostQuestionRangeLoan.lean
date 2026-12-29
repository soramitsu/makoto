import HostQuestionRangeStep
import HostOperands

/-! A checked loan passed to a host call is exactly the byte sequence
    seen by the raw machine. The correspondence includes empty slices. -/
namespace Makoto.S1.Raw.Full.HostQuestions
open Schema Goal HostLive
set_option autoImplicit false
set_option maxHeartbeats 6000000

variable {p : Schema.Program} {f g : Func} {s : Store} {r a b n k width : Nat}
  {i j : Int} {bs : Host.Bytes}

/- These two expressions expose the endpoint computation inside
   readArg. The kernel checks that the expressions reduce to its code. -/
private def rawInt : Raw.Full.Value → Option (IntTy × Int)
  | .node (.number z t) [] => do
    guard (Data.inRange t z)
    return (t,z)
  | _ => none

private def readEnd (f : Func) (s : Store) (l : Nat) : Option Nat := do
  let (t,z) ← (do
    let d ← f.locals[l]?
    let x ← s.locals[l]?
    let (t,z) ← rawInt x
    guard (d.ghost = false ∧ d.ty = .Int t)
    return (t,z))
  guard (t = .Usize)
  return z.toNat

private theorem endOk (idx : indexLocal f a = true)
    (value : s.locals[a]? = some (number i .Usize)) (valid : typed p f s = true) :
    readEnd f s a = some i.toNat := by
  simp only [indexLocal,Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    Bool.not_eq_true'] at idx
  obtain ⟨d,decl,ghost,ty⟩ := idx
  have fit := Static.zipAll.mp (Bool.and_eq_true_iff.mp valid).2 a _ _ value decl
  have range : Data.inRange .Usize i = true := by simpa [ty,number,fits] using fit
  simp [readEnd,rawInt,decl,value,ghost,ty,guard,number,range]

theorem sharedAfter (p : Schema.Program) (base : ByteLocal f s r bs)
    (valid : typed p f s = true) (ia : indexLocal f a = true) (ib : indexLocal f b = true)
    (first : s.locals[a]? = some (number i .Usize)) (last : s.locals[b]? = some (number j .Usize))
    (low : Data.Ticket.mk r [] a bs.length i.toNat ∈ s.tickets)
    (high : Data.Ticket.mk r [] b bs.length j.toNat ∈ s.tickets)
    (bounds : 0 ≤ i ∧ i ≤ j ∧ j ≤ bs.length) :
    readArg p f s (.Shared ⟨r,[.Range a b]⟩) = some (.shared ((bs.take j.toNat).drop i.toNat)) := by
  have whole := readWhole base p
  simp only [readArg,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at whole
  obtain ⟨_,_,_,get,eq⟩ := whole
  cases eq
  simp only [readArg,Option.bind_eq_bind,get,Option.bind_some]
  change (do
    let result ← (do
      let x ← readEnd f s a
      let y ← readEnd f s b
      guard (Data.Ticket.mk r [] a bs.length x ∈ s.tickets ∧
        Data.Ticket.mk r [] b bs.length y ∈ s.tickets ∧ x ≤ y ∧ y ≤ bs.length)
      return (bs.take y).drop x)
    return Actual.shared result) = _
  have ordered : i.toNat ≤ j.toNat := by omega
  have bounded : j.toNat ≤ bs.length := by omega
  simp [endOk ia first valid,endOk ib last valid,guard,low,high,ordered,bounded]

variable [Meaning] {ℓ : Nat → Nat} {ρ : Valuation} {τ : Sym} {buf t : Term}

private theorem seesBytes {d : Image} (seen : Sees d (encode bs)) :
    d = bytes (HostBuffers.integers bs) := by
  obtain ⟨ds,rfl,len,parts⟩ := seesNode (l := .list) (k := .array) rfl seen
  unfold bytes
  congr 1
  apply List.ext_getElem
  · simpa [HostBuffers.integers] using len
  · intro i idx ok
    have inside : i < bs.length := by simpa [HostBuffers.integers] using ok
    have one := parts i ds[i] (number bs[i].val .U8) (List.getElem?_eq_getElem idx)
      (by simp [inside])
    simpa [HostBuffers.integers] using seesNumber one

theorem loanAfter (state : Holds p f ℓ ρ τ s)
    (linked : Linked p ρ τ s n r a b buf i j width) (base : ByteLocal f s r bs)
    (passed : pass p f τ g k .Ref (.Shared ⟨r,[.Range a b]⟩) = some t) :
    let ys := (bs.take j.toNat).drop i.toNat
    width = bs.length ∧ t.val p ρ = bytes (HostBuffers.integers ys) ∧
    (t.len.val p ρ).num = j - i ∧
    readArg p f s (.Shared ⟨r,[.Range a b]⟩) = some (.shared ys) ∧
    view s ⟨r,[.Range a b]⟩ true = some (encode ys) ∧ RangeSource f s ⟨r,[.Range a b]⟩ ys := by
  obtain ⟨_,_,_,slot,_,seen⟩ := state.sim r _ linked.root
  rw [base.1] at slot
  cases slot
  have image := seesBytes seen
  have size : width = bs.length := by
    have length := linked.size
    have eq := (congrArg Image.num length).symm
    simp [image,bytes,HostBuffers.integers] at eq
    omega
  subst width
  simp only [pass,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Bool.and_eq_true,
    linked.root,linked.left,linked.right,Option.bind_some,linked.loan,Option.some.injEq] at passed
  obtain ⟨_,⟨⟨_,ia⟩,ib⟩,_,_,_,_,_,_,rfl⟩ := passed
  have read := sharedAfter p base state.shape ia ib linked.leftSlot linked.rightSlot
    linked.leftCheck linked.rightCheck linked.bounds
  obtain ⟨_,_,_,value,len⟩ := loanValue p linked.loan state.facts image
  rw [linked.first,linked.last,Image.numInt,Image.numInt] at value len
  rcases readShared read with ⟨_,eq,view',source⟩ | ⟨_,bad,_⟩
  · cases eq
    have diff : (j-i).toNat = j.toNat - i.toNat := by have := linked.bounds; omega
    exact ⟨rfl,by simpa [V2.list_slice,HostBuffers.integers,List.map_drop,List.map_take,List.drop_take,diff] using value,
      len,read,view',source⟩
  · contradiction

#print axioms sharedAfter
#print axioms loanAfter
end Makoto.S1.Raw.Full.HostQuestions
