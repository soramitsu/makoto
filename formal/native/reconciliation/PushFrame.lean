import RefillStream

/-!
The fast path saves four pairs in a private 64-byte callee frame.
Between save and restore only X19..X23 and FP are borrowed from
the caller's nonvolatile bank. Allow arbitrary volatile state. The
caller uses stack offsets in its generator state, so its constant
cache and the temporary callee frame are separate components.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Pusher
open NiuePay.Batch
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option format.width 200

abbrev Bank := Nat → Word

def saves : List (Nat × Nat) := [(24,23),(22,21),(20,19),(29,30)]

private def save (x frame : Bank) (op : Nat × (Nat × Nat)) : Bank :=
  Generator.put (Generator.put frame (16*op.1) (x op.2.1)) (16*op.1+8) (x op.2.2)

private def restore (frame x : Bank) (op : Nat × (Nat × Nat)) : Bank :=
  Generator.put (Generator.put x op.2.1 (frame (16*op.1))) op.2.2 (frame (16*op.1+8))

def entry := 0x10000701c
def link (slide : Word) : Word := slide + 0x100000cb8 + 4*188

def saved (x old : Bank) (slide : Word) :=
  saves.zipIdx.foldl (fun a pair => save (Generator.put x 30 (link slide)) a pair.swap) old

def returned (x old scratch : Bank) (slide : Word) : Bank :=
  let f := saved x old slide
  let mid := fun i => if i ≤ 23 ∨ i = 29 then scratch i else x i
  saves.zipIdx.reverse.foldl (fun a pair => restore f a pair.swap) mid

theorem bank (x old scratch : Bank) (slide : Word) :
    let y := returned x old scratch slide
    (∀ i, 19 ≤ i → i ≤ 29 → y i = x i) ∧ y 30 = link slide ∧ y 31 = x 31 := by
  refine ⟨?_,rfl,rfl⟩
  intro i lo hi
  have h : i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨
      i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem stack (sp : Word) (room : 64 ≤ sp.toNat) (aligned : sp.toNat % 16 = 0) :
    (sp-64).toNat + 64 = sp.toNat ∧ (sp-64).toNat % 16 = 0 ∧ sp-64+64 = sp := by
  have le : (64 : Word) ≤ sp := BitVec.le_def.mpr room
  rw [BitVec.toNat_sub_of_le le, show (64 : Word).toNat = 64 by rfl, BitVec.sub_add_cancel]
  refine ⟨Nat.sub_add_cancel room,?_,rfl⟩
  have eq := congrArg (fun n => n % 16) (Nat.sub_add_cancel room)
  simpa only [Nat.add_mod, show (64 : Nat) % 16 = 0 by decide, Nat.add_zero, Nat.mod_mod, aligned] using eq

structure Clobber where
  slide : Word
  frame : Bank
  temp : Generator.State

def resume (s : Generator.State) (u : Clobber) : Generator.State :=
  {s with x := returned s.x u.frame u.temp.x u.slide, v := u.temp.v, ls := u.temp.ls}

theorem survives {s : Generator.State} (h : Refill.Live s) (u : Clobber) :
    Refill.Live (resume s u) ∧ (resume s u).x 21 = s.x 21 ∧
    (resume s u).x 25 = s.x 25 ∧ (resume s u).x 30 = link u.slide := by
  have k := bank s.x u.frame u.temp.x u.slide
  have kept (i : Nat) (lo : 19 ≤ i) (hi : i ≤ 29) :
      (resume s u).x i = s.x i := k.1 i lo hi
  refine ⟨?_,kept 21 (by decide) (by decide),kept 25 (by decide) (by decide),k.2.1⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_,h.time,h.upper,h.low,h.period,h.identity,h.key⟩
  all_goals rw [kept _ (by decide) (by decide)]
  all_goals first | exact h.times3 | exact h.revision | exact h.scale | exact h.cursor
                  | exact h.times5 | exact h.max5 | exact h.frame

#print axioms bank
#print axioms stack
#print axioms survives
end NiuePay.A64.Deferred.Capture.Projection.Pusher
