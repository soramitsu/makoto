import BridgeStore
import BridgeLayout
import PushCopy

/-!
The same memory holds the 96-byte ledger and the eight headers.
Reservation returns the headers in scratch space. Copy, clear and
push all preserve the initial ledger and the allocated ranges.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Bridge
open NiuePay.Batch ColumnMemory Pusher
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option format.width 200

abbrev record (sp : Word) := offset sp 128
abbrev columns (sp : Word) := offset sp 224
abbrev receipt (sp : Word) := offset sp 416

structure State (sp : Word) (v : Vectors) (b : Bases) (m : Memory) (s : Totals) : Prop where
  layout : Layout sp v b
  space : Allocated v b
  header : LiveHeaders m (columns sp) v b
  data : Mirrors m v b
  ledger : RecordMemory.Represents m (record sp) s

variable {sp : Word} {v : Vectors} {b : Bases} {m post : Memory} {s : Totals}

theorem separate (l : Layout sp v b) : Disjoint (columns sp) v b := by
  intro c hc
  have sep := l.away c hc
  change (allocation v b c).stop ≤ (offset sp 224).toNat ∨
    (offset sp 224).toNat + 192 ≤ (b c).toNat
  rw [l.position (by decide)]
  omega

private theorem intact (l : Layout sp v b) (rep : RecordMemory.Represents m (record sp) s)
    (same : ∀ q, ¬(heads (columns sp)).contains q →
      (∀ c, c < 8 → ¬(allocation v b c).contains q) → post q = m q) :
    RecordMemory.Represents post (record sp) s := by
  refine ⟨rep.toValid,?_⟩
  intro i hi
  have pos := rep.toValid.address hi
  unfold record at pos
  rw [l.position (by decide)] at pos
  refine (same _ ?_ ?_).trans (rep.bytes i hi)
  · change ¬((offset sp 224).toNat ≤ (offset (offset sp 128) i).toNat ∧ _)
    rw [l.position (by decide),pos]
    omega
  · intro c hc hit
    have bound := l.away c hc
    have lo : (b c).toNat ≤ (offset (offset sp 128) i).toNat := hit.1
    have high : (offset (offset sp 128) i).toNat < (allocation v b c).stop := hit.2
    omega

private theorem moved {w : Vectors} (l : Layout sp v b) (a : Allocated w b)
    (h : LiveHeaders post (columns sp) w b) (data : Mirrors m v b)
    (rep : RecordMemory.Represents m (record sp) s)
    (cap : ∀ c, c < 8 → (w c).cap = (v c).cap)
    (payload : ∀ c, c < 8 → (w c).bytes = (v c).bytes)
    (same : ∀ q, ¬(heads (columns sp)).contains q → post q = m q) :
    State sp w b post s := by
  refine ⟨l.transfer cap,a,h,?_,intact l rep (fun q miss _ => same q miss)⟩
  intro c hc t hit
  rw [allocation,cap c hc] at hit
  rw [same t (away (separate l c hc) hit),payload c hc]
  exact data c hc t hit

-- The cached vectors and the saved bank are live over the entire
-- loop. The generator still uses a separate relative cache model.
def Keep (sp : Word) (m post : Memory) :=
  ∀ k, k < 768 → (32 ≤ k ∧ k < 128 ∨ 672 ≤ k) → post (offset sp k) = m (offset sp k)

theorem Keep.trans {last : Memory} (h : Keep sp m post) (rest : Keep sp post last) :
    Keep sp m last := fun k hi part => (rest k hi part).trans (h k hi part)

theorem framed (l : Layout sp v b)
    (same : ∀ q, ¬(heads (columns sp)).contains q →
      (∀ c, c < 8 → ¬(allocation v b c).contains q) → post q = m q) :
    Keep sp m post := by
  intro k hi part
  have pos := l.position hi
  apply same
  · change ¬((offset sp 224).toNat ≤ _ ∧ _ < (offset sp 224).toNat + 192)
    rw [l.position (by decide),pos]
    omega
  · intro c hc hit
    have sep := l.away c hc
    have lo : (b c).toNat ≤ (offset sp k).toNat := hit.1
    have high := hit.2
    omega

theorem copyFrame (l : Layout sp v b) (m : Memory) : Keep sp m (Copy.run m sp) :=
  framed l (fun q miss _ => Copy.outside m (by have := l.fit; omega) q miss)

theorem copied (l : Layout sp v b) (a : Allocated v b)
    (src : LiveHeaders m (receipt sp) v b) (data : Mirrors m v b)
    (rep : RecordMemory.Represents m (record sp) s) :
    State sp v b (Copy.run m sp) s := by
  have bound := l.fit
  have align := l.aligned
  exact moved l a (Copy.ready (by omega) (by omega) src) data rep
    (fun _ _ => rfl) (fun _ _ => rfl) (Copy.outside m (by omega))

def reset (sp : Word) (m : Memory) := writeLengths m (columns sp) (fun _ => 0)

theorem resetFrame (h : State sp v b m s) : Keep sp m (reset sp m) :=
  framed h.layout (fun q miss _ => Pusher.outside h.header.fit (fun _ => 0) q miss)

theorem cleared (h : State sp v b m s) :
    State sp (clear v) b (reset sp m) s :=
  moved h.layout ⟨h.space.fits,h.space.aligned,h.space.apart⟩ (resets h.header)
    h.data h.ledger (fun _ _ => rfl) (fun _ _ => rfl)
    (Pusher.outside h.header.fit (fun _ => 0))

theorem added (h : State sp v b m s) (ok : spare v = true) (r : Row) :
    let z := combined (columns sp) m v b r 8
    store (columns sp) r 8 0 m = some z ∧ State sp (append stores v r) b z s ∧ Keep sp m z := by
  have sep := separate h.layout
  obtain ⟨head,data⟩ := stored h.header h.space h.data sep ok r
  have layout := h.layout.transfer (w := append stores v r)
    (fun c hc => (safe h.space ok r c hc).stable)
  exact ⟨sequential h.header h.space sep ok r 8 0 rfl,
    ⟨layout,allocated h.space ok r,head,data,intact h.layout h.ledger
      (fun _ => outside h.header h.space ok r)⟩,
    framed h.layout (fun _ => outside h.header h.space ok r)⟩

#print axioms separate
#print axioms Keep.trans
#print axioms framed
#print axioms copyFrame
#print axioms resetFrame
#print axioms copied
#print axioms cleared
#print axioms added
end NiuePay.A64.Deferred.Capture.Projection.Bridge
