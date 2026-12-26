import HostActual

/-! Commit a host response to an ordinary store. A borrowed byte array or
    slice keeps its length, and the status replaces an owner-free local.
    The ticket check relates both updates to Store.replace. -/
namespace Makoto.S1.HostLive
open Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 2000000

def write (s : Store) (dst : Nat) (slot : Option Nat) (t : Host.State) : Store :=
  let xs := match slot with
    | none => s.locals
    | some j => s.locals.set j (encode t.buf)
  {s with locals := xs.set dst (number t.status .I64)}

def replace (s : Store) (dst : Nat) (slot : Option Nat) (t : Host.State) : Option Store := do
  let u ← match slot with
    | none => some s
    | some j => s.replace j (encode t.buf)
  u.replace dst (number t.status .I64)

variable {s out : Store} {dst j : Nat} {slot : Option Nat} {old : Host.Bytes} {t : Host.State}

private theorem atSlot {xs : List Raw.Full.Value} {v : Raw.Full.Value} (h : xs[j]? = some v) : j < xs.length :=
  (List.getElem?_eq_some_iff.mp h).choose

private theorem replaceExisting {x : Raw.Full.Value} (inside : j < s.locals.length)
    (clear : ∀ a ∈ s.tickets, a.dst ≠ j) :
    s.replace j x = some {s with locals := s.locals.set j x} := by
  have keep : s.tickets.filter (·.dst != j) = s.tickets :=
    List.filter_eq_self.mpr fun a here => bne_iff_ne.mpr (clear a here)
  simp [Store.replace,guard,inside,keep]

/-- The fast update agrees exactly with both ordinary checked store
    updates. Neither slot is the index destination of a live ticket. -/
theorem write_replace (dest : ∃ v, s.locals[dst]? = some v ∧ v.owners = [])
    (source : ∀ j, slot = some j → s.locals[j]? = some (encode old) ∧ j ≠ dst)
    (clear : s.tickets.all (fun x => x.dst != dst && some x.dst != slot) = true) :
    replace s dst slot t = some (write s dst slot t) := by
  obtain ⟨v,present,_⟩ := dest
  simp only [List.all_eq_true,Bool.and_eq_true,bne_iff_ne] at clear
  have last := fun a here => (clear a here).1
  cases slot with
  | none => exact replaceExisting (atSlot present) last
  | some j =>
    have first := replaceExisting (x := encode t.buf) (atSlot (source j rfl).1)
      (fun a here eq => (clear a here).2 (congrArg some eq))
    simp only [replace,first,Option.bind_eq_bind,Option.bind_some]
    exact replaceExisting (by simpa using atSlot present) last

theorem encodeOwners (bs : Host.Bytes) : (encode bs).owners = [] := by
  simp [encode,Raw.Full.Value.owners,Kind.owns,number]

theorem encodeLive (bs : Host.Bytes) : (encode bs).live = true := by
  simp [encode,Raw.Full.Value.live,Raw.Full.Value.every,number,filled]

private theorem byteValues (p : Schema.Program) (bs : Host.Bytes) :
    ∀ v ∈ bs.map (fun b => number b.val .U8), Static.Has p false (.Int .U8) v := by
  intro v h
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
  apply Static.Has.number
  have := b.isLt
  simp [Raw.Data.inRange,Raw.Data.bits,Raw.Data.signed]
  omega

theorem encodeArray (p : Schema.Program) (bs : Host.Bytes) :
    Static.Has p false (.Array (.Int .U8) bs.length) (encode bs) := by
  simpa only [encode,List.length_map] using Static.Has.array (byteValues p bs)

theorem encodeSlice (p : Schema.Program) (bs : Host.Bytes) (bound : bs.length < 2^64) :
    Static.Has p false (.Slice (.Int .U8)) (encode bs) :=
  .slice (by simpa only [List.length_map]) (byteValues p bs)

theorem statusHas (p : Schema.Program) {z : Int} (signed : Ty.i64.Fits z) :
    Static.Has p false (.Int .I64) (number z .I64) := by
  apply Static.Has.number
  change -9223372036854775808 ≤ z ∧ z ≤ 9223372036854775807 at signed
  simp [Raw.Data.inRange,Raw.Data.bits,Raw.Data.signed]
  omega

/-- The write preserves the order of the identities in every local,
    including any owners outside the modified slots. -/
structure Written (s : Store) (dst : Nat) (slot : Option Nat) (old : Host.Bytes)
    (t : Host.State) (out : Store) : Prop where
  status : out.locals[dst]? = some (number t.status .I64)
  buffer : ∀ j, slot = some j → out.locals[j]? = some (encode t.buf)
  prior : ∀ j, slot = some j → s.locals[j]? = some (encode old) ∧ j ≠ dst
  other : ∀ i, i ≠ dst → slot ≠ some i → out.locals[i]? = s.locals[i]?
  length : out.locals.length = s.locals.length
  bufferLength : t.buf.length = old.length
  tickets : out.tickets = s.tickets
  retired : out.retired = s.retired
  perLocal : out.locals.map Raw.Full.Value.owners = s.locals.map Raw.Full.Value.owners
  owners : out.ids = s.ids
  inventory : out.inventory = s.inventory
  statusLive : (number t.status .I64).live = true
  bufferLive : (encode t.buf).live = true
  statusHas : ∀ p, Static.Has p false (.Int .I64) (number t.status .I64)
  arrayHas : ∀ p, Static.Has p false (.Array (.Int .U8) old.length) (encode t.buf)
  sliceHas : ∀ p, old.length < 2^64 → Static.Has p false (.Slice (.Int .U8)) (encode t.buf)

theorem write_ok (dest : ∃ v, s.locals[dst]? = some v ∧ v.owners = [])
    (source : ∀ j, slot = some j → s.locals[j]? = some (encode old) ∧ j ≠ dst)
    (length : t.buf.length = old.length) (signed : Ty.i64.Fits t.status) :
    Written s dst slot old t (write s dst slot t) := by
  obtain ⟨v,present,empty⟩ := dest
  have status : (write s dst slot t).locals[dst]? = some (number t.status .I64) := by
    cases slot <;> simp [write,atSlot present]
  have buffer : ∀ j, slot = some j → (write s dst slot t).locals[j]? = some (encode t.buf) := by
    intro j eq
    obtain ⟨seen,diff⟩ := source j eq
    simp [write,eq,Ne.symm diff,atSlot seen]
  have other : ∀ i, i ≠ dst → slot ≠ some i → (write s dst slot t).locals[i]? = s.locals[i]? := by
    intro i diff far
    cases slot with
    | none => exact List.getElem?_set_ne (Ne.symm diff)
    | some j =>
      have ne : j ≠ i := fun eq => far (congrArg some eq)
      simp [write,ne,Ne.symm diff]
  have perLocal : (write s dst slot t).locals.map Raw.Full.Value.owners = s.locals.map Raw.Full.Value.owners := by
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_map,List.getElem?_map]
    by_cases atDst : i = dst
    · subst i
      rw [status,present,Option.map_some,Option.map_some,empty]
      simp [number,Raw.Full.Value.owners,Kind.owns]
    by_cases atBuf : slot = some i
    · rw [buffer i atBuf,(source i atBuf).1,Option.map_some,Option.map_some,encodeOwners,encodeOwners]
    rw [other i atDst atBuf]
  have owners : (write s dst slot t).ids = s.ids := by
    simp only [Store.ids,List.flatMap_def,perLocal]
  refine ⟨status,buffer,source,other,?_,length,rfl,rfl,perLocal,owners,?_,
    by simp [number,Raw.Full.Value.live,Raw.Full.Value.every,filled],encodeLive _,
    fun p => statusHas p signed,fun p => ?_,fun p bound => ?_⟩
  · cases slot <;> simp [write]
  · rw [Store.inventory,Store.inventory,owners]; rfl
  · rw [← length]; exact encodeArray p _
  · exact encodeSlice p _ (by rwa [length])

/-- In particular, every remaining ticket reads the same index. -/
theorem Written.ticketIndex (h : Written s dst slot old t out)
    (clear : s.tickets.all (fun x => x.dst != dst && some x.dst != slot) = true)
    {ticket : Ticket} (inside : ticket ∈ out.tickets) : out.nat ticket.dst = s.nat ticket.dst := by
  rw [h.tickets] at inside
  have below := List.all_eq_true.mp clear ticket inside
  simp only [Bool.and_eq_true,bne_iff_ne] at below
  rw [Store.nat,Store.nat,h.other _ below.1 (Ne.symm below.2)]

private theorem sliceLength {p : Schema.Program} {bs : Host.Bytes}
    (ok : fits p true 64 (.Slice (.Int .U8)) (encode bs) = true) : bs.length < 2^64 := by
  have shape := Static.fitsHas ok
  cases shape with
  | slice bound _ => simpa only [List.length_map] using bound

/-- Every slot retains its declared type. For a slice, the prior store
    supplies the size bound. A fixed array has its declared length. -/
theorem Written.typed {p : Schema.Program} {f : Schema.Func} (h : Written s dst slot old t out)
    (shape : Raw.Full.typed p f s = true)
    (result : ∀ d, f.locals[dst]? = some d → d.ty = .Int .I64)
    (decl : ∀ j d, slot = some j → f.locals[j]? = some d →
      d.ty = .Slice (.Int .U8) ∨ d.ty = .Array (.Int .U8) old.length) :
    Raw.Full.typed p f out = true := by
  simp only [Raw.Full.typed,Bool.and_eq_true,beq_iff_eq,Static.zipAll] at shape ⊢
  refine ⟨h.length.trans shape.1,fun i v d here loc => ?_⟩
  by_cases atDst : i = dst
  · subst i
    rw [h.status] at here
    cases here
    rw [result _ loc]
    exact Static.hasFits (by rfl) (Static.widen (h.statusHas p))
  by_cases atBuf : slot = some i
  · rw [h.buffer i atBuf] at here
    cases here
    rcases decl i d atBuf loc with slice | array
    · have oldFits := shape.2 i _ _ (h.prior i atBuf).1 loc
      rw [slice] at oldFits ⊢
      exact Static.hasFits (by rfl) (Static.widen (h.sliceHas p (sliceLength oldFits)))
    · rw [array]
      exact Static.hasFits (by rfl) (Static.widen (h.arrayHas p))
  rw [h.other i atDst atBuf] at here
  exact shape.2 i v d here loc

#print axioms write_replace
#print axioms write_ok
#print axioms Written.ticketIndex
#print axioms Written.typed
end Makoto.S1.HostLive
