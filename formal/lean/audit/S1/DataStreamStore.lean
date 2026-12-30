import DataStreamScan

/-! The runtime table for an arbitrary list of read destinations.
    A read replaces one typed slot. No previous value or unfilled
    coordinate of this table can own a resource. -/
namespace Makoto.S1.Raw.Full.Calls.Series
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4100000

def vacant (f : Func) : List Value := List.replicate f.locals.length empty

def fill (xs : List Value) (input : Oracle) : List Nat → List Value
  | [] => xs
  | j::js => fill (xs.set j (byteValue (input 0))) (nextInput input) js

def after (input : Oracle) (n : Nat) : Oracle := fun i => input (i+n)

def state (fid : Nat) (xs : List Value) (input : Oracle) (b : Budget) : State :=
  ⟨⟨fid,⟨xs,[],[]⟩,[],[],none⟩,input,[],b.depth-1⟩

structure Ready (p : Schema.Program) (f : Func) (xs : List Value) : Prop where
  len : xs.length = f.locals.length
  free : ∀ (i : Nat) (x : Value), xs[i]? = some x → x.owners = []
  slot : ∀ (i : Nat) (x : Value) (d : LocalDecl), xs[i]? = some x → f.locals[i]? = some d → fits p true 64 d.ty x = true

variable {p : Schema.Program} {f : Func} {xs : List Value} {input : Oracle}
  {js : List Nat} {j k fid : Nat} {d : LocalDecl} {b : Budget} {v : Option UInt8}

theorem live (v : Option UInt8) : (byteValue v).live = true := by
  cases v <;> simp [Value.live,Value.every,filled,byteValue]

theorem byteFits (v : Option UInt8) (p : Schema.Program) (holes : Bool) :
    fits p holes 64 byteType (byteValue v) = true := by
  cases v with
  | none => rfl
  | some x =>
    have bound := x.toNat_lt
    simp [byteType,byteValue,fits,Data.inRange,Data.bits,Data.signed]
    omega

theorem fresh (p : Schema.Program) (f : Func) : Ready p f (vacant f) := by
  constructor
  · simp [vacant]
  · intro i x pos
    simp only [vacant,List.getElem?_replicate] at pos
    split at pos <;> cases pos
    simp [empty,Value.owners,Kind.owns]
  · intro i x d pos decl
    simp only [vacant,List.getElem?_replicate] at pos
    split at pos <;> cases pos
    rfl

theorem Ready.put (h : Ready p f xs) (decl : f.locals[j]? = some d) (ty : d.ty = byteType)
    (v : Option UInt8) : Ready p f (xs.set j (byteValue v)) := by
  constructor
  · simp [h.len]
  · intro i x pos
    rw [List.getElem?_set] at pos
    split at pos
    · split at pos <;> cases pos
      exact bytePlain v
    · exact h.free i x pos
  · intro i x e pos atSlot
    rw [List.getElem?_set] at pos
    split at pos
    · rename_i eq
      subst i
      cases Option.some.inj (atSlot.symm.trans decl)
      split at pos <;> cases pos
      rw [ty]
      exact byteFits v p true
    · exact h.slot i x e pos atSlot

theorem Ready.shaped (h : Ready p f xs) (idx : p.fns[fid]? = some f) :
    Calls.shape p (state fid xs input b) = true := by
  simp only [Calls.shape,State.acts,state,List.all_cons,List.all_nil,Bool.and_true,idx,
    typed,h.len,beq_self_eq_true,Bool.true_and]
  refine List.all_eq_true.mpr fun ⟨x,d⟩ mem => ?_
  obtain ⟨i,pos⟩ := List.mem_iff_getElem?.mp mem
  simp only [List.zip,List.getElem?_zipWith] at pos
  split at pos <;> try contradiction
  rename_i x' d' a c
  cases pos
  exact h.slot i _ _ a c

theorem Ready.finished (h : Ready p f xs) (idx : p.fns[fid]? = some f)
    (ret : f.ret = byteType) :
    Calls.finish p (state fid xs input b) (byteValue v) = true := by
  have no : xs.flatMap Value.owners = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro x inside
    obtain ⟨i,pos⟩ := List.mem_iff_getElem?.mp inside
    exact h.free i x pos
  simp [Calls.finish,state,seenAll,no,live,idx,ret,byteFits]

theorem afterNext (input : Oracle) (n : Nat) : after (nextInput input) n = after input (n+1) := by
  funext i
  simp [after,nextInput,Nat.add_assoc]

theorem unchanged (away : j ∉ js) : (fill xs input js)[j]? = xs[j]? := by
  induction js generalizing xs input with
  | nil => rfl
  | cons i js ih =>
    simp only [List.mem_cons,not_or] at away
    rw [fill,ih away.2,List.getElem?_set_ne (Ne.symm away.1)]

theorem installed (distinct : js.Nodup) (bounds : ∀ i ∈ js, i < xs.length)
    (mem : k ∈ js) : (fill xs input js)[k]? = some (byteValue (input (js.idxOf k))) := by
  induction js generalizing xs input with
  | nil => contradiction
  | cons j js ih =>
    obtain ⟨away,rest⟩ := List.nodup_cons.mp distinct
    rcases List.mem_cons.mp mem with rfl|inside
    · rw [fill,unchanged away,List.getElem?_set_self (bounds _ (.head _)),List.idxOf_cons_self]
    · have different : j ≠ k := by
        intro eq
        exact away (eq ▸ inside)
      rw [fill,ih rest (by
        intro i pos
        simpa using bounds i (.tail _ pos)) inside]
      simp [List.idxOf_cons,show (j == k) = false from beq_eq_false_iff_ne.mpr different,nextInput]

#print axioms Ready.shaped
#print axioms Ready.finished
#print axioms installed
end Makoto.S1.Raw.Full.Calls.Series
