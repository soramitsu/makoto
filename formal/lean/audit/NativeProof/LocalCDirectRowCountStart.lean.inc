import LocalCReady

/-!
The scanner result initializes the local count once. Follow the
same memory through the flag writes and both input calls. The input
frame for this word uses the actual reserved ranges, including each
live Block, allocation event, input ID and descriptor destination.
The subsequent lookup leaves all eight bytes unchanged.
-/
namespace NativeProof.LocalCSnapshot
open LocalCFrame (Visible Memory Byte inside)
open LocalCEvaluation (Policy Files Event Eval matchesFiles)
open LocalCPrepare (Run Row Initial Valid Same Target boot pair tableBuilt zeroWord
  rowStarted flagsSet booted paired used valueRun fixed Fixed Spared Far Untouched event heap block)
open LocalCTest (word)
open LocalCEnter (Order plain)
open LocalCAppend (sameResult suffix)

attribute [local irreducible] LocalCImages.scalar LocalCHash.selected LocalCDecision.data

variable {v : Visible} {m t : Memory} {key val : List Byte} {rows r : Nat}
  {f g h : Files} {order : List (Fin 4)} {es : List Event}

theorem bootCount (p : Policy) (init : Initial v m) (perm : order.Perm [0,1,2,3])
    (good : Valid ⟨rows,1,r,key,val⟩) (run : Run v p (boot v order rows 1 r) m t) :
    word v t 6968 8 = some rows := by
  obtain ⟨s,built,before,_⟩ := tableBuilt p init perm
  have live := zeroWord (before.s.pub (a := 864) (n := 8) (by decide))
    (fun j hj => before.zero _ (by omega) (by omega))
  obtain ⟨u,started,state,_,total,_⟩ := rowStarted p before.s live good.start good.limit false
  obtain ⟨z,set,_,_,_,_,frame⟩ := flagsSet p state good.flag good.attempt
  have eq := sameResult run (built.thenDo (started.thenDo set))
  subst z
  have stay : Same u t 6968 8 := by
    intro j hj
    apply frame <;> simp only [inside] <;> omega
  exact stay.wordAt total

theorem pairCount (p : Policy) (env : Row v m 1) (keyLimit : key.length ≤ 8)
    (valLimit : val.length ≤ 8) (run : Run v p (pair v key val) m t) :
    Same m t 6968 8 := by
  have target : Target 6992 24 := ⟨by decide,by decide⟩
  obtain ⟨u,first,left⟩ := LocalCPrepare.read p env.pool (by decide) env.outside keyLimit target
  have untouched (a n : Nat) (h : ∀ j, j < n → Fixed (a+j)) : Same m u a n :=
    fun j hj => fixed left (h j hj)
  have test := (untouched 216 8 (by intro j hj; unfold Fixed; omega)).wordAt env.flagRead
  have outside := (untouched 880 4 (by intro j hj; unfold Fixed; omega)).wordAt env.outside
  have idx : used 0 key < 2 := by unfold used; split <;> decide
  obtain ⟨z,last,right⟩ := valueRun p left.pool idx test outside valLimit (by simp)
  have eq := sameResult run (first.thenDo last)
  subst z
  intro j hj
  rw [right.frame,left.frame]
  all_goals simp only [Spared,Far,Untouched,event,heap,block,inside] <;> omega

theorem lookupCount (p : Policy) (o : Order) (io : matchesFiles f g)
    (init : Initial v m) (perm : order.Perm [0,1,2,3]) (good : Valid ⟨rows,1,r,key,val⟩)
    (raw : Eval p (plain v (LocalCPrepare.start v order ⟨rows,1,r,key,val⟩) o) m f () t h es) :
    word v t 6968 8 = some rows := by
  obtain ⟨s,begin,zero⟩ := booted p init perm good.start good.limit good.flag good.attempt
  obtain ⟨u,read,inputs⟩ := paired p zero.rowState good.keyLimit good.valLimit good.skip
  have total := bootCount p init perm good begin
  have through := pairCount p zero.rowState good.keyLimit good.valLimit read
  obtain ⟨_,before⟩ := (begin.thenDo read).exec
  obtain ⟨_,_,_,_,record,_⟩ := LocalCRecord.checked p o.record io inputs.inputs
  obtain ⟨_,rest⟩ := suffix (before f) raw
  obtain ⟨_,lookup⟩ := suffix record rest
  obtain ⟨entry,tail,_,info⟩ := inputs.empty zero
  have room : LocalCLookup.Room u LocalCEntry.x 1 := by
    intro _ _ _
    rw [info]
    decide
  obtain ⟨frame,_⟩ := LocalCExit.preserved entry tail room lookup
  have kept : Same u t 6968 8 := fun _ _ => frame _ (by omega)
  exact (through.trans kept).wordAt total

run_cmd do
  checkNativeProofAxioms ``bootCount
  checkNativeProofAxioms ``pairCount
  checkNativeProofAxioms ``lookupCount

end NativeProof.LocalCSnapshot
