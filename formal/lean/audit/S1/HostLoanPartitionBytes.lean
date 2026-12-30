import HostLoanPartitionTrace
import DataCallBytes

/-! A decoded package passes only if its ordinary place checks and every
    dynamic separation claim succeed. Operations that need a separate
    heap precondition are outside this rule. -/
namespace Makoto.S1.Raw.Full.Calls.Partition
open Schema Static
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

def rule : Rule := fun p f st g args => do
  guard (!(opOf g).any demands)
  placesWith true p f st g args

theorem lends : Lends rule needs where
  asks := by
    intro p f g st u s args _ ok _ op vs looks back t is _
    simp only [rule,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded] at ok
    obtain ⟨_,free,_⟩ := ok
    exact undemanding (by simpa [is] using free)
  ok := by
    intro p f g st u s args ty own models sig ok far apart
    simp only [rule,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded] at ok
    obtain ⟨_,free,ok⟩ := ok
    exact (placesWithLend true).ok ty own models sig ok far ⟨apart,
      fun op vs looks back t is _ => undemanding (by simpa [is] using free)⟩

def verify (p : Program) (depth : Nat) := accepts rule p && scanAll p depth

def checkedCore (bs : List UInt8) (depth : Nat) : Option Program := do
  let p ← decodeAll bs
  guard (verify p depth)
  return p

variable {p : Program} {f : Func} {b : Budget} {code : Block} {args : List Value}
  {depth fid n : Nat} {bs : List UInt8}

theorem checked (ok : checkedCore bs depth = some p) :
    decodeAll bs = some p ∧ accepts rule p = true ∧ All p := by
  simp only [checkedCore,verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Bool.and_eq_true,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,read,_,⟨accept,scanOk⟩,rfl⟩ := ok
  exact ⟨read,accept,scanned scanOk⟩

theorem verifiedBytes (ok : checkedCore bs depth = some p) (index : p.fns[fid]? = some f)
    (body : f.body = some code) (good : Admissible p f args) :
    (∀ q, Represents bs q ↔ q = p) ∧
    ((∃ out, entryAt (bs.length+1) bs fid args b n = .success out ∧
      Ensures p fid args b n out ∧ Lengths p f args out) ∨
    ∃ why i ticks, entryAt (bs.length+1) bs fid args b n = .rejected why i ticks ∧
      why ∈ [Fault.bounds,.overflow,.divZero,.shift,.variant,.unreachable,.limit]) := by
  obtain ⟨read,accept,all⟩ := checked ok
  exact ⟨uniqueAt read,fromBytesAt read lends accept index body good fun _ _ begins => paidCalls all begins⟩

theorem admitted {input : Oracle} (accept : accepts rule p = true) (all : All p)
    (index : p.fns[fid]? = some f) (body : f.body = some code) (good : Admissible p f args) :
    ((∃ out, enter p fid args b n input = .success out ∧
      Ensures p fid args b n out input ∧ Lengths p f args out) ∨
    ∃ why i ticks, enter p fid args b n input = .rejected why i ticks ∧
      why ∈ [Fault.bounds,.overflow,.divZero,.shift,.variant,.unreachable,.limit]) := by
  rcases outcome (b := b) (n := n) (input := input) lends accept index body good
      (fun _ _ begins => paidCalls all begins) with ⟨out,done⟩ | bad
  · obtain ⟨g,c,m,begins,_⟩ := Calls.opened done
    obtain rfl : g = f := Option.some.inj (begins.2.1.symm.trans index)
    exact .inl ⟨out,done,ensured done,lengths lends accept begins (paidCalls all begins) done⟩
  · exact .inr bad

theorem withInput {input : Oracle} (ok : checkedCore bs depth = some p)
    (index : p.fns[fid]? = some f) (body : f.body = some code) (good : Admissible p f args) :
    (∀ q, Represents bs q ↔ q = p) ∧
    ((∃ out, enter p fid args b n input = .success out ∧
      Ensures p fid args b n out input ∧ Lengths p f args out) ∨
    ∃ why i ticks, enter p fid args b n input = .rejected why i ticks ∧
      why ∈ [Fault.bounds,.overflow,.divZero,.shift,.variant,.unreachable,.limit]) := by
  obtain ⟨read,accept,all⟩ := checked ok
  exact ⟨uniqueAt read,admitted accept all index body good⟩

#print axioms lends
#print axioms checked
#print axioms verifiedBytes
#print axioms admitted
#print axioms withInput
end Makoto.S1.Raw.Full.Calls.Partition
