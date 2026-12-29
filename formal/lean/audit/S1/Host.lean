import Values
import Soundness
import Effects

/- Chapter 04 §9.12. A host can choose any answer satisfying the record,
including an error with arbitrary writes INSIDE a valid window. Bytes
outside that window are protected even on an error. -/
namespace Makoto.S1.Host

inductive Record where
  | arg | openFile | read | readAt | write | sync | close | temporary | mkdir | link | unlink
  | dirNext | sleep | steadyMs | unixSeconds | wipe | random | connect | tlsVerified | tlsConnect
  | tlsPeerDer | x25519Public | x25519Shared | mlKem768Public | mlKem768Decap | mlDsa65Verify
  | chachaSeal | chachaOpen | argon2id | blsSign | fileSnapshot | envGet | unixMs | sleepUntil
  | listen | localPort | accept | recv | send | shutdown | netClose | tlsClient | tlsAlpn | tlsServer
  | hardenProcess | fileStat | tlsServerNoClientAuth | tcpNodelay | unixConnect | pathStat | signalWait
  | steadyNs
  deriving DecidableEq

inductive Range where
  | any | zero | nonnegative | positive | length | port | alpn | der | count | verify | signal
  | fixed (n : Nat)
  | seal | decrypt
  deriving DecidableEq

inductive Window where
  | absent | all | offset | count | wipe | stat
  | fixed (n : Nat)
  | seal | decrypt
  deriving DecidableEq

structure Shape where
  effect : Option Effect
  status : Range
  window : Window
  deriving DecidableEq

def shape : Record → Shape
  | .arg => ⟨some .env,.length,.all⟩
  | .envGet => ⟨some .env,.nonnegative,.all⟩
  | .hardenProcess => ⟨some .env,.zero,.absent⟩
  | .signalWait => ⟨some .env,.signal,.absent⟩
  | .openFile | .temporary => ⟨some .fs,.positive,.absent⟩
  | .read | .readAt => ⟨some .fs,.count,.offset⟩
  | .write => ⟨some .fs,.count,.absent⟩
  | .sync | .close | .mkdir | .link | .unlink => ⟨some .fs,.zero,.absent⟩
  | .dirNext => ⟨some .fs,.length,.all⟩
  | .fileSnapshot => ⟨some .fs,.fixed 64,.all⟩
  | .fileStat | .pathStat => ⟨some .fs,.fixed 64,.stat⟩
  | .sleep | .sleepUntil => ⟨some .time,.zero,.absent⟩
  | .steadyMs | .steadyNs => ⟨some .time,.nonnegative,.absent⟩
  | .unixMs | .unixSeconds => ⟨some .time,.any,.absent⟩
  | .random => ⟨some .rand,.zero,.count⟩
  | .connect | .listen | .accept | .unixConnect => ⟨some .net,.positive,.absent⟩
  | .localPort => ⟨some .net,.port,.absent⟩
  | .recv => ⟨some .net,.count,.offset⟩
  | .send => ⟨some .net,.count,.absent⟩
  | .shutdown | .netClose | .tlsConnect | .tlsVerified | .tlsClient | .tlsServer
  | .tlsServerNoClientAuth | .tcpNodelay =>
    ⟨some .net,.zero,.absent⟩
  | .tlsPeerDer => ⟨some .net,.der,.all⟩
  | .tlsAlpn => ⟨some .net,.alpn,.all⟩
  | .mlDsa65Verify => ⟨none,.verify,.absent⟩
  | .wipe => ⟨none,.zero,.wipe⟩
  | .x25519Public | .x25519Shared | .mlKem768Decap | .argon2id =>
    ⟨none,.fixed 32,.fixed 32⟩
  | .mlKem768Public => ⟨none,.fixed 1184,.fixed 1184⟩
  | .blsSign => ⟨none,.fixed 96,.fixed 96⟩
  | .chachaSeal => ⟨none,.seal,.seal⟩
  | .chachaOpen => ⟨none,.decrypt,.decrypt⟩

abbrev Bytes := List (Fin 256)

/-- The adapter supplies the H4 argument tuple (used prefixes and
integer arguments). The output buffer is never part of that tuple. -/
structure Call (X : Type) where
  op : Record
  start : Nat
  n : Nat
  inputs : X

abbrev Observe (X : Type) := Record → X → Bytes

structure State where
  status : Int
  buf : Bytes

structure Reply where
  status : Int
  written : Bytes

variable {X : Type}

def success (len n : Nat) (z : Int) : Range → Prop
  | .any => True
  | .zero => z = 0
  | .nonnegative => 0 ≤ z
  | .positive => 1 ≤ z
  | .length => 0 ≤ z ∧ z ≤ len
  | .port => 1 ≤ z ∧ z ≤ 65535
  | .alpn => 0 ≤ z ∧ z ≤ 255 ∧ z ≤ len
  | .der => 1 ≤ z ∧ z ≤ len
  | .count => 0 ≤ z ∧ z ≤ n
  | .verify => z = 0 ∨ z = 1
  | .signal => z = 2 ∨ z = 3 ∨ z = 15
  | .fixed k => z = k
  | .seal => z = (n : Int) + 16
  | .decrypt => z = (n : Int) - 16

def endpoints (len start n : Nat) : Window → Int × Int
  | .absent => (0,0)
  | .all | .wipe => (0,len)
  | .offset => (start,(start : Int) + n)
  | .count => (0,n)
  -- Stat writes exactly the first 64 bytes. Filesystem metadata may
  -- change between calls, so the H4 observation rule does not apply.
  | .stat => (0,64)
  | .fixed k => (0,k)
  | .seal => (0,(n : Int) + 16)
  | .decrypt => (0,(n : Int) - 16)

def deterministic : Window → Bool
  | .fixed _ | .seal | .decrypt => true
  | _ => false

def bounds (c : Call X) (s : State) :=
  endpoints s.buf.length c.start c.n (shape c.op).window

def Inside (w : Int × Int) (len : Nat) := 0 ≤ w.1 ∧ w.1 ≤ w.2 ∧ w.2 ≤ len
instance (w : Int × Int) (len : Nat) : Decidable (Inside w len) := by unfold Inside; infer_instance

def rangeOK (c : Call X) (s : State) (z : Int) :=
  Ty.i64.Fits z ∧ ((-4095 ≤ z ∧ z ≤ -1) ∨ success s.buf.length c.n z (shape c.op).status)

/-- Runtime contract assumptions. Avoid converting an invalid signed
endpoint to Nat before testing it. No premise on the caller's inputs. -/
def Admitted (f : Observe X) (c : Call X) (s : State) (r : Reply) : Prop :=
  let w := bounds c s
  rangeOK c s r.status ∧
  (if Inside w s.buf.length then (r.written.length : Int) = w.2 - w.1 else r.status < 0) ∧
  (deterministic (shape c.op).window = true → 0 ≤ r.status → r.written = f c.op c.inputs) ∧
  ((shape c.op).window = .wipe → r.status = 0 ∧ r.written = List.replicate s.buf.length 0)

def splice (old : Bytes) (w : Int × Int) (data : Bytes) :=
  old.take w.1.toNat ++ data ++ old.drop w.2.toNat

def applyReply (c : Call X) (s : State) (r : Reply) : State :=
  let w := bounds c s
  ⟨r.status,if Inside w s.buf.length then splice s.buf w r.written else s.buf⟩

/-- Facts exported to the caller. A fresh existential represents the
bytes written, and the valid and invalid guards have different meanings. -/
def facts (f : Observe X) (c : Call X) (s t : State) :=
  let w := bounds c s
  rangeOK c s t.status ∧ t.buf.length = s.buf.length ∧
  ((shape c.op).window = .wipe → t.status = 0 ∧ t.buf = List.replicate s.buf.length 0) ∧
  ∃ data : Bytes,
    (Inside w s.buf.length → (data.length : Int) = w.2 - w.1 ∧ t.buf = splice s.buf w data) ∧
    (¬Inside w s.buf.length → t.buf = s.buf ∧ t.status < 0) ∧
    (deterministic (shape c.op).window = true → 0 ≤ t.status → data = f c.op c.inputs)

/-- A concrete admissible reply for the host model. It returns an error
    whenever permitted. Only wipe requires success. -/
def fallback (f : Observe X) (c : Call X) (s : State) : {r : Reply // Admitted f c s r} := by
  by_cases wipe : (shape c.op).window = .wipe
  · have eq : c.op = .wipe := by
      cases h : c.op <;> simp_all [shape]
    exact ⟨⟨0,List.replicate s.buf.length 0⟩,by
      simp [Admitted,rangeOK,bounds,eq,shape,endpoints,success,Inside,deterministic]
      decide⟩
  · let w := bounds c s
    refine ⟨⟨-1,List.replicate (w.2-w.1).toNat 0⟩,⟨show Ty.i64.Fits (-1) by decide,
      .inl (show -4095 ≤ (-1 : Int) ∧ (-1 : Int) ≤ -1 by decide)⟩,?_,?_,?_⟩
    · change if Inside w s.buf.length then _ else _
      split
      · rename_i guard
        simp only [List.length_replicate]
        exact Int.toNat_of_nonneg (Int.sub_nonneg.mpr guard.2.1)
      · exact show (-1 : Int) < 0 by decide
    · intro _ h
      contradiction
    · exact fun h => False.elim (wipe h)

theorem permitted (f : Observe X) (c : Call X) (s : State) : ∃ r, Admitted f c s r := by
  exact ⟨_,(fallback f c s).property⟩

theorem frame {f : Observe X} {c : Call X} {s : State} {r : Reply} (h : Admitted f c s r) :
    let t := applyReply c s r
    let w := bounds c s
    t.buf.length = s.buf.length ∧
      ∀ i : Nat, (i : Int) < w.1 ∨ w.2 ≤ (i : Int) → t.buf[i]? = s.buf[i]? := by
  let w := bounds c s
  by_cases guard : Inside w s.buf.length
  · have len : (r.written.length : Int) = w.2 - w.1 := (if_pos guard).mp h.2.1
    unfold Inside at guard
    have ok := splice_frame (xs := s.buf) (ys := r.written) (lo := w.1.toNat)
      (hi := w.2.toNat) (by omega) (by omega) (by omega)
    have eq : (applyReply c s r).buf = splice s.buf w r.written := if_pos guard
    refine ⟨by rw [eq]; exact ok.1,?_⟩
    intro i out
    change (i : Int) < w.1 ∨ w.2 ≤ i at out
    rw [eq]
    exact ok.2 i (by omega)
  · simp [applyReply,show ¬Inside (bounds c s) s.buf.length from guard]

theorem generates {f : Observe X} {c : Call X} {s : State} {r : Reply} (h : Admitted f c s r) :
    facts f c s (applyReply c s r) := by
  refine ⟨h.1,(frame h).1,?_,r.written,?_,?_,h.2.2.1⟩
  · intro wipe
    obtain ⟨status,zeros⟩ := h.2.2.2 wipe
    refine ⟨status,?_⟩
    simp [applyReply,bounds,wipe,endpoints,Inside,splice,zeros]
  · intro valid
    exact ⟨(if_pos valid).mp h.2.1,if_pos valid⟩
  · intro invalid
    exact ⟨if_neg invalid,(if_neg invalid).mp h.2.1⟩

def operation (f : Observe X) (c : Call X) : Op State where
  domain _ := True
  run s r := ∃ reply, Admitted f c s reply ∧ r = .ok (applyReply c s reply)
  post := facts f c
  valid := by
    intro s _
    obtain ⟨r,h⟩ := permitted f c s
    refine ⟨⟨_,r,h,rfl⟩,?_⟩
    rintro _ ⟨reply,valid,rfl⟩
    exact ⟨_,rfl,generates valid⟩

theorem exact_window (f : Observe X) (c : Call X) (s t : State) :
    facts f c s t ↔ (operation f c).run s (.ok t) := by
  constructor
  · rintro ⟨range,_,wipe,b,yes,no,h4⟩
    refine ⟨⟨t.status,b⟩,⟨range,?_,h4,?_⟩,?_⟩
    · split
      · exact (yes (by assumption)).1
      · exact (no (by assumption)).2
    · intro h
      have inside : Inside (bounds c s) s.buf.length := by simp [Inside,bounds,h,endpoints]
      have eq := (yes inside).2
      simp [bounds,h,endpoints,splice] at eq
      exact ⟨(wipe h).1,eq.symm.trans (wipe h).2⟩
    · suffices t.buf = (applyReply c s ⟨t.status,b⟩).buf by
        exact congrArg Except.ok (congrArg (State.mk t.status) this)
      unfold applyReply
      dsimp only
      split
      · exact (yes (by assumption)).2
      · exact (no (by assumption)).1
  · rintro ⟨r,h,eq⟩
    cases eq
    exact generates h

theorem wp_host {V : Type} (p : Program State V) (caller : Nat × State)
    (f : Observe X) (c : Call X) (q : Post State V) (s : State) :
    wp p caller (.act (operation f c)) q s ↔
      ∀ r, Admitted f c s r → q (applyReply c s r) .next := by
  constructor
  · exact fun h r hr => h.2 _ (generates hr)
  · intro h
    refine ⟨trivial,?_⟩
    intro t ht
    obtain ⟨r,ok,eq⟩ := (exact_window f c s t).mp ht
    cases eq
    exact h r ok

theorem same_inputs {f : Observe X} {a b : Call X} {s t : State} {r u : Reply}
    (one : Admitted f a s r) (two : Admitted f b t u)
    (same : a.op = b.op) (inputs : a.inputs = b.inputs)
    (h4 : deterministic (shape a.op).window = true)
    (ok : 0 ≤ r.status) (ok' : 0 ≤ u.status) : r.written = u.written := by
  rw [one.2.2.1 h4 ok, two.2.2.1 (same ▸ h4) ok',same,inputs]

abbrev Session := State × Effects.World

def view (c : Call X) : Effects.View Session Nat (Option (Fin 256)) where
  world := Prod.snd
  read p i := p.1.buf[i]?
  writable p i :=
    let w := bounds c p.1
    Inside w p.1.buf.length ∧ w.1 ≤ i ∧ (i : Int) < w.2

def charge (op : Record) (w : Effects.World) :=
  match (shape op).effect with
  | some e => w.step (.charge e)
  | none => w

def invoke (f : Observe X) (c : Call X) : Op Session where
  domain _ := True
  run p r := ∃ reply, Admitted f c p.1 reply ∧
    r = .ok (applyReply c p.1 reply,charge c.op p.2)
  post p q := facts f c p.1 q.1 ∧ q.2 = charge c.op p.2
  valid := by
    intro p _
    obtain ⟨r,h⟩ := permitted f c p.1
    refine ⟨⟨_,r,h,rfl⟩,?_⟩
    rintro _ ⟨reply,valid,rfl⟩
    exact ⟨_,rfl,generates valid,rfl⟩

theorem effect_check {V : Type} (f : Observe X) (c : Call X)
    (d : Effects.Policy) (i : Nat)
    (grant : ∀ e, (shape c.op).effect = some e → d.allows i e) :
    Effects.check (view c) d i (.act (invoke f c) : Code Session V) := by
  intro p q h
  obtain ⟨r,ok,eq⟩ := h
  cases eq
  obtain ⟨len,unchanged⟩ := frame ok
  constructor
  · constructor
    · intro j write
      simpa only [view,bounds,len] using write
    · intro j keep
      by_cases valid : Inside (bounds c p.1) p.1.buf.length
      · apply unchanged
        change ¬(Inside (bounds c p.1) p.1.buf.length ∧
          (bounds c p.1).1 ≤ j ∧ (j : Int) < (bounds c p.1).2) at keep
        have outside : ¬ ((bounds c p.1).1 ≤ j ∧ (j : Int) < (bounds c p.1).2) :=
          fun inside => keep ⟨valid,inside⟩
        omega
      · simp [view,applyReply,valid]
  · change Effects.Trace _ p.2 (charge c.op p.2)
    unfold charge
    cases valid : (shape c.op).effect with
    | none => exact .refl _
    | some e => exact .step _ (.charge e) (grant e valid)

private def obs : Observe Unit := fun _ _ => []

-- The stat calls write a fixed prefix but their observations can change.
theorem stat_replies (op : Record) (which : op = .fileStat ∨ op = .pathStat)
    (old data : Bytes) (space : 64 ≤ old.length) (size : data.length = 64) :
    Admitted obs ⟨op,0,0,()⟩ ⟨0,old⟩ ⟨64,data⟩ := by
  rcases which with rfl | rfl <;>
    simp [Admitted,rangeOK,bounds,endpoints,shape,Inside,deterministic,success,size] <;>
    exact ⟨by decide,by omega⟩

theorem signal_status (z : Int) :
    rangeOK (X := Unit) ⟨.signalWait,0,0,()⟩ ⟨0,[]⟩ z ↔
      (-4095 ≤ z ∧ z ≤ -1) ∨ z = 2 ∨ z = 3 ∨ z = 15 := by
  have lo : Ty.i64.min ≤ -4095 := by decide
  have hi : 15 ≤ Ty.i64.max := by decide
  simp only [rangeOK,shape,success,Ty.Fits]
  omega

-- A short buffer instead requires an error and is left untouched.
example (op : Record) (which : op = .fileStat ∨ op = .pathStat) :
    let c : Call Unit := ⟨op,0,0,()⟩
    let short : State := ⟨0,List.replicate 63 0⟩
    ¬Admitted obs c short ⟨64,List.replicate 64 0⟩ ∧
    (applyReply c short ⟨-1,[]⟩).buf = short.buf := by
  rcases which with rfl | rfl <;>
    simp [Admitted,rangeOK,bounds,endpoints,shape,Inside,deterministic,success,applyReply]

-- Equal successful calls with a fresh response may disagree.
example : Admitted obs ⟨.recv,1,1,()⟩ ⟨0,[0,1,2]⟩ ⟨1,[3]⟩ ∧
    Admitted obs ⟨.recv,1,1,()⟩ ⟨0,[0,1,2]⟩ ⟨1,[4]⟩ := by
  simp [Admitted,rangeOK,bounds,endpoints,shape,Inside,deterministic,success]
  decide

-- An error in a valid window does not imply preservation inside it.
example : Admitted obs ⟨.read,1,1,()⟩ ⟨0,[0,1,2]⟩ ⟨-1,[3]⟩ ∧
    (applyReply ⟨.read,1,1,()⟩ ⟨0,[0,1,2]⟩ ⟨-1,[3]⟩).buf = [0,3,2] := by
  simp [Admitted,rangeOK,bounds,endpoints,shape,Inside,deterministic,applyReply,splice]
  decide

example : ¬Admitted obs ⟨.recv,2,2,()⟩ ⟨0,[0,1,2]⟩ ⟨0,[]⟩ := by
  simp [Admitted,bounds,endpoints,shape,Inside]

example : ¬Admitted obs ⟨.chachaOpen,0,15,()⟩ ⟨0,[]⟩ ⟨0,[]⟩ := by
  simp [Admitted,bounds,endpoints,shape,Inside]

example (old : Bytes) : Admitted obs ⟨.wipe,0,0,()⟩ ⟨0,old⟩ ⟨0,List.replicate old.length 0⟩ := by
  simp [Admitted,rangeOK,bounds,endpoints,shape,Inside,deterministic,success]
  decide

end Makoto.S1.Host
