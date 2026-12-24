import CounterGoals

/-! Regenerate statement, class, label, selector and preparation before
    inspecting the release. Only numeric matrices remain as a parameter.
    A matching receipt refutes the rows on the same ordinal. -/
namespace Makoto.S1.Counter.Goals
open NativeProof EvidenceReplay CoreVC.Native
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

structure Matrix where
  width : Nat
  signed : List (List (List Int))

def attach (g : Goals.Goal) (m : Matrix) : Evidence.Input :=
  ⟨g.name,g.kind,g.statement,g.selector,m.width,m.signed⟩

def inputs (gs : List Goals.Goal) (ms : List Matrix) := List.zipWith attach gs ms

def check (fuel : Nat) (prelude : Bytes) (pkg : Published.Package) (ms : List Matrix) :=
  match read fuel pkg.core with
  | none => false
  | some gs => decide (gs.length = ms.length) && Packet.check fuel prelude pkg (inputs gs ms)

def Matched (base : Bytes) (g : Goals.Goal) (m : Matrix) (r : Receipt) :=
  Evidence.Replayed base (attach g m) r ∧ ∃ c, EvidenceRead.read r.bytes = some c ∧
    c.translation = g.selector ∧ c.prepared = g.prepared ∧
    c.toExpected = (attach g m).expected base r.digest

def Rows (pkg : Published.Package) (gs : List Goals.Goal) (ms : List Matrix) :=
  ∃ doc h rs, Verify.parse 256 pkg.ofuda = some doc ∧ Aggregate.header doc = some h ∧
    Published.Associated pkg.files h.rows rs ∧ rs.length = gs.length ∧
    ∀ (i : Nat) g, gs[i]? = some g → ∃ m r, ms[i]? = some m ∧ rs[i]? = some r ∧ Matched h.base g m r

variable {gs : List Goals.Goal} {ms : List Matrix} {pkg : Published.Package}
variable {p : Schema.Program} {prelude : Bytes} {fuel : Nat}

theorem aligned (der : Derived p fuel gs) (length : gs.length = ms.length)
    (ledger : Packet.Ledger prelude pkg (inputs gs ms) p) : Rows pkg gs ms := by
  obtain ⟨_,_,_,_,_,_,ord,_⟩ := der
  obtain ⟨doc,h,d,names,rs,read,_,header,_,_,_,_,files,len,replay⟩ := ledger
  refine ⟨doc,h,rs,read,header,files,by simpa [inputs,length] using len.symm,?_⟩
  intro i g seen
  have pos := List.getElem?_eq_some_iff.mp seen
  have ok : i < ms.length := length ▸ pos.choose
  let m := ms[i]
  have atIndex : (inputs gs ms)[i]? = some (attach g m) := by
    simp [inputs,List.getElem?_zipWith,seen,ok,m]
  obtain ⟨r,hit,bound⟩ := replay _ _ atIndex
  obtain ⟨c,found,accepted,_⟩ := bound.2.1
  have agree := List.all_eq_true.mp ord g (List.mem_of_getElem? seen)
  have flag : g.prepared = (attach g m).field :=
    beq_iff_eq.mp (Bool.and_eq_true_iff.mp agree).2
  exact ⟨m,r,List.getElem?_eq_getElem ok,hit,bound,c,found,accepted.2.1,
    accepted.2.2.1.trans flag.symm,accepted.1⟩

theorem sound (ok : check fuel prelude pkg ms = true) :
    ∃ p h gs, (∀ q, Projected pkg.core q ↔ q = p) ∧ Checked p fuel h ∧
      read fuel pkg.core = some gs ∧ Derived p fuel gs ∧ gs.length = ms.length ∧
      Packet.Ledger prelude pkg (inputs gs ms) p ∧ Rows pkg gs ms := by
  unfold check at ok
  split at ok <;> try contradiction
  rename_i gs readOk
  obtain ⟨p,unique,der,_⟩ := fromBytes readOk
  obtain ⟨same,accepted⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨q,h,unique',done,ledger⟩ := Packet.sound accepted
  cases (unique q).mp ((unique' q).mpr rfl)
  exact ⟨_,h,gs,unique,done,readOk,der,of_decide_eq_true same,ledger,
    aligned der (of_decide_eq_true same) ledger⟩

#print axioms aligned
#print axioms sound
end Makoto.S1.Counter.Goals
