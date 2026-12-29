import FrameVectorReadStack

/-! A successful parser consumes exactly the encoding of its result.
    It leaves an arbitrary suffix untouched. These properties hold
    for all accepted input rows, including rows supplied by Rust. -/

namespace NativeProof.Frames.Vector.Readback
open RuntimeFrame RuntimeEntry RuntimeTrace TypeErasure
open Storage.Memory Storage.Memory.Events
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def Faithful {α : Type} (item : Reader α) (write : α → List Nat) : Prop :=
  ∀ {raw x tail}, item raw = some (x,tail) →
    raw = write x ++ tail ∧ ∀ more, item (write x ++ more) = some (x,more)

theorem Faithful.many {α : Type} {item : Reader α} {write : α → List Nat}
    (single : Faithful item write) (count : Nat)
    {raw xs tail} (ok : Readback.many item count raw = some (xs,tail)) :
    count = xs.length ∧ raw = xs.flatMap write ++ tail ∧
      ∀ more, Readback.many item count (xs.flatMap write ++ more) = some (xs,more) := by
  induction count generalizing raw xs with
  | zero =>
    simp only [Readback.many,Option.some.injEq,Prod.mk.injEq] at ok
    rcases ok with ⟨rfl,rfl⟩
    exact ⟨rfl,rfl,fun _ => rfl⟩
  | succ n ih =>
    simp only [Readback.many,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨x,rest⟩,one,⟨ys,left⟩,all,done⟩ := ok
    cases done
    obtain ⟨rfl,front⟩ := single one
    obtain ⟨size,rfl,back⟩ := ih all
    refine ⟨by simp [size],by simp,fun more => ?_⟩
    simp [Readback.many,front,back]

theorem faithfulPair : Faithful readPair (fun (k,d) => [k,d]) := by
  intro raw x tail ok
  unfold readPair at ok
  split at ok <;> cases ok
  exact ⟨rfl,fun _ => rfl⟩

theorem faithfulLink : Faithful readLink Trace.link := by
  intro raw x tail ok
  refine ⟨?_,link x⟩
  unfold readLink at ok
  split at ok
  · cases ok; rfl
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨roots,left⟩,all,done⟩ := ok
    cases done
    obtain ⟨rfl,rfl,_⟩ := faithfulPair.many _ all
    simp [Trace.link]
  · contradiction

def writePosition : Position → List Nat
  | .block size pc => [0,size,pc]
  | .loop .top => [1]
  | .loop .head => [2]
  | .loop .body => [3]

theorem faithfulCursor : Faithful readCursor writePosition := by
  intro raw x tail ok
  unfold readCursor at ok
  split at ok <;> cases ok <;> exact ⟨rfl,fun _ => rfl⟩

theorem faithfulValue : Faithful readValue Trace.value := by
  intro raw x tail ok
  unfold readValue at ok
  split at ok <;> try (cases ok; exact ⟨rfl,fun _ => rfl⟩)
  · rename_i n words
    by_cases h : n ≤ words.length
    · simp [guard,h] at ok
      rcases ok with ⟨rfl,rfl⟩
      exact ⟨by simp [Trace.value,Nat.min_eq_left h],array _⟩
    · simp [guard,h] at ok
      contradiction
  · contradiction

def writeCell : Cell → List Nat
  | .empty => [0]
  | .owned v => 1 :: Trace.value v
  | .shared i owners v => 2 :: i :: owners :: Trace.value v

theorem faithfulCell : Faithful readCell writeCell := by
  intro raw x tail ok
  unfold readCell at ok
  split at ok
  · cases ok; exact ⟨rfl,fun _ => rfl⟩
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨v,left⟩,one,done⟩ := ok
    cases done
    obtain ⟨rfl,again⟩ := faithfulValue one
    exact ⟨rfl,by simp [writeCell,readCell,again]⟩
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨v,left⟩,one,done⟩ := ok
    cases v <;> cases done
    obtain ⟨rfl,again⟩ := faithfulValue one
    exact ⟨rfl,by simp [writeCell,readCell,again]⟩
  · contradiction

def writeFrame (f : Activation) : List Nat :=
  Trace.link f.link ++ f.conts.length :: (f.conts.flatMap writePosition ++
    f.slots.length :: f.slots.flatMap writeCell)

theorem faithfulFrame : Faithful readFrame writeFrame := by
  intro raw x tail ok
  simp only [readFrame,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨l,_|⟨count,rest⟩⟩,links,cont⟩ := ok
  · contradiction
  simp only [Option.bind_eq_some_iff] at cont
  obtain ⟨⟨k,_|⟨n,words⟩⟩,cursors,next⟩ := cont
  · contradiction
  simp only [Option.bind_eq_some_iff] at next
  obtain ⟨⟨slots,left⟩,cells,done⟩ := next
  cases done
  obtain ⟨rfl,_⟩ := faithfulLink links
  obtain ⟨rfl,rfl,curs⟩ := faithfulCursor.many _ cursors
  obtain ⟨rfl,rfl,body⟩ := faithfulCell.many _ cells
  exact ⟨by simp [writeFrame],by simp [writeFrame,readFrame,link,curs,body]⟩

def encode (v : View) : List Nat :=
  v.ticks :: v.frames.length :: v.frames.flatMap writeFrame

variable {raw extra : List Nat} {view : View}

theorem canonical (ok : decode raw = some view) :
    raw = encode view ∧ ∀ more, more ≠ [] → decode (raw ++ more) = none := by
  unfold decode at ok
  split at ok
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨frames,_|⟨n,rest⟩⟩,all,done⟩ := ok
    · cases done
      obtain ⟨rfl,same,again⟩ := faithfulFrame.many _ all
      simp only [List.append_nil] at same
      subst_vars
      refine ⟨rfl,?_⟩
      rintro (_|⟨x,xs⟩) more
      · contradiction
      · simp [decode,again]
    · contradiction
  · contradiction

theorem truncation (ok : decode (raw ++ extra) = some view) (more : extra ≠ []) :
    decode raw = none := by
  cases parsed : decode raw with
  | none => rfl
  | some => rw [(canonical parsed).2 _ more] at ok; contradiction

theorem sameView {other : List Nat} {v : View}
    (a : decode raw = some view) (b : decode other = some v) :
    raw = other ↔ view = v := by
  constructor
  · rintro rfl
    exact Option.some.inj (a.symm.trans b)
  · rintro rfl
    exact (canonical a).1.trans (canonical b).1.symm

theorem modelRow {ticks : Nat} {h : Heap} {frames : List Frame}
    (typed : TypedStack h frames) (origin : Origin.StackOK h frames) :
    raw = Trace.snapshot ticks h frames ↔ decode raw = some (observe ticks h frames) := by
  have model := stack (ticks := ticks) typed origin
  constructor
  · rintro rfl; exact model
  · intro read
    exact (sameView read model).mpr rfl

run_cmd do
  checkNativeProofAxioms ``Faithful.many
  checkNativeProofAxioms ``faithfulFrame
  checkNativeProofAxioms ``canonical
  checkNativeProofAxioms ``truncation
  checkNativeProofAxioms ``sameView
  checkNativeProofAxioms ``modelRow

end NativeProof.Frames.Vector.Readback
