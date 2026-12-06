import ShaRegs

namespace Norito.Release.ShaSlot
open Norito.Release.StoreEffects
open Norito.Native.FixedRounds (Concrete CoversRegs concreteStep absStep)

structure PhysicalState where
  pc : Nat
  reg : Nat → W    -- index 31 denotes the stack pointer in this projection
  control : Concrete

inductive PhysicalPath (prog : Array Op) (entryRegs : Nat → W) (ctrl : Concrete) : PhysicalState → Prop where
  | begin : PhysicalPath prog entryRegs ctrl ⟨0,entryRegs,ctrl⟩
  | instruction {s o newer} (before : PhysicalPath prog entryRegs ctrl s)
      (fetch : prog[s.pc]? = some o) (ordinary : o.control ≠ .ret)
      (data : effect o.change s.reg newer) (arbitrary : Nat × Nat) :
      PhysicalPath prog entryRegs ctrl
        ⟨(concreteStep o.control s.pc s.control arbitrary).1,newer,
         (concreteStep o.control s.pc s.control arbitrary).2⟩

theorem abi {stack state : Int} (input : Nat → W)
    (arg : input 0 = BitVec.ofInt 64 state) (sp : input 31 = BitVec.ofInt 64 stack) :
    representsRegs stack state initial input := by
  let zero : Nat → W := fun _ => 0
  let args := fun i => if i = 31 then zero i else input i
  have general : representsRegs stack state (Array.replicate 32 .unknown) args := by
    intro i
    by_cases h : i < 32
    · simp [getElem!_pos,h,represents,Array.getElem_replicate]
    · rw [getElem!_neg (Array.replicate 32 Value.unknown) i (by simpa using h)]; trivial
  have one := setFact (d := 0) (v := .state 0) (new := args) general (by simp [represents,args,arg]) (by simp)
  exact setFact one (by simpa [represents] using sp) (by intro i h; simp [args,Ne.symm h])

theorem simulation {prog len fuel stack state input ctrl now}
    (complete : check prog len fuel entry = true)
    (arg : input 0 = BitVec.ofInt 64 state) (sp : input 31 = BitVec.ofInt 64 stack)
    (path : PhysicalPath prog input ctrl now) :
    ∃ a remaining, a.pc = now.pc ∧ check prog len remaining a = true ∧
      representsRegs stack state a.regs now.reg ∧ CoversRegs a.counters now.control := by
  induction path with
  | begin => exact ⟨entry,fuel,rfl,complete,abi input arg sp,by simp [entry,CoversRegs,Norito.Native.FixedRounds.Covers]⟩
  | @instruction s o newer _ fetched ordinary data arbitrary ih =>
    obtain ⟨a,k,pc,pass,alive,covers⟩ := ih
    have word : prog[a.pc]? = some o := pc ▸ fetched
    have safe := current pass word
    cases k with
    | zero => simp [check] at pass
    | succ k =>
      cases jumped : absStep o.control a.pc a.counters with
      | none => simp [check,word,safe,ordinary,next,jumped] at pass
      | some result =>
        obtain ⟨q,c'⟩ := result
        obtain ⟨target,newControl⟩ := Norito.Native.FixedRounds.sim covers jumped arbitrary
        refine ⟨⟨q,step o.change a.regs,c'⟩,k,?_,?_,stepRegs o.change alive data,?_⟩
        · simpa [←pc] using target.symm
        · simpa [check,word,safe,ordinary,next,jumped] using pass
        · simpa [←pc] using newControl

/-- For an execution beginning at the public ABI, every decoded store preserves the
    caller's live return word for every message/state, vector payload, and initial heap. -/
theorem nativeSaved {prog len fuel input ctrl now o s}
    (complete : check prog len fuel entry = true) (state stack top : Nat)
    (base : input 0 = BitVec.ofNat 64 state) (sp : input 31 = BitVec.ofNat 64 stack)
    (path : PhysicalPath prog input ctrl now) (fetch : prog[now.pc]? = some o)
    (stored : o.store = some s)
    (stackBelow : stack ≤ top-8) (stackMapped : stack ≤ 2^64) (stateMapped : state+len ≤ 2^64)
    (privateMapped : frameBytes len ≤ stack) (separate : state+len ≤ top-8 ∨ top ≤ state)
    (vec : Nat → BitVec 128) (m : Guards.Memory) (p : W) (lo : top-8 ≤ p.toNat) (hi : p.toNat < top) :
    execute s now.reg vec (now.reg 31) m p = m p := by
  obtain ⟨a,k,pc,ok,live,_⟩ := simulation complete (stack := (stack : Int)) (state := (state : Int))
    (by simpa using base) (by simpa using sp) path
  have safe := current ok (pc ▸ fetch)
  rw [stored] at safe
  refine physicalSaved safe state stack top stackBelow stackMapped stateMapped separate privateMapped
      now.reg vec (now.reg 31) m ?_ p lo hi
  intro i
  by_cases eq : i = 31 <;> simpa [eq] using live i

end Norito.Release.ShaSlot
