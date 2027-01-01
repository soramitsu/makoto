import FrameFlatExact
import FrameVectorReadEvents

/-! What the slots of a running kernel hold. Every array with elements is a
    counted block, an array without elements has no block, and no slot is
    borrowed or poisoned. The invariant needs no premise on the program. The
    types of the values come from the typed driver, which the machine
    follows. -/

namespace NativeProof.Frames.Flat
open CoreExec RuntimeFrame RuntimeTrace RuntimeEntry TypeErasure
open Storage.Memory (Heap Slot File Roots Keeps)
open Storage.Memory.Origin (WordArray Preserves)
open Vector (Allocator)
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

local notation "vals" => Storage.Memory.values

def Proper (h : Heap) : Slot → Prop
  | .val (.words xs) => xs = []
  | .val _ | .uninit => True
  | .shared i => WordArray (h.shared i)
  | _ => False

def FileProper (h : Heap) (s : File) : Prop := ∀ x ∈ s, Proper h x

def Sound : Stored → Prop
  | ⟨h,.active _ frames⟩ => ∀ u ∈ frames, FileProper h u.slots
  | ⟨h,.returned _ x s⟩ => Proper h x ∧ FileProper h s

variable {a : Allocator} {r : Roots} {h h' : Heap} {s t : File} {files : List File}
    {host : List Nat} {x y : Slot} {v : Value} {o : TOp} {d i k n : Nat} {p : Program}
    {fs : Signatures} {f : TypedFn} {w w' : Stored} {u u' : Plain}

theorem Proper.later (ok : Proper h x) (grow : Preserves h h') : Proper h' x := by
  cases x with
  | shared => exact grow _ ok
  | val v => cases v <;> exact ok
  | _ => exact ok

theorem FileProper.later (ok : FileProper h s) (grow : Preserves h h') : FileProper h' s :=
  fun x mem => (ok x mem).later grow

theorem FileProper.set (ok : FileProper h s) (new : Proper h x) (d : Nat) :
    FileProper h (s.setIfInBounds d x) := by
  intro y mem
  rcases Array.mem_or_eq_of_mem_setIfInBounds mem with old | rfl
  · exact ok y old
  · exact new

theorem FileProper.keep (ok : FileProper h s) (new : Proper h x) (go : keep s d x = some t) :
    FileProper h t := by
  unfold Flat.keep at go
  split at go
  · cases go; exact ok.set new d
  · contradiction

theorem FileProper.fetch (ok : FileProper h s) (go : fetch s o = some x) : Proper h x := by
  cases o with
  | copy i =>
    simp only [Flat.fetch,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at go
    obtain ⟨y,hit,_,_,rfl⟩ := go
    exact ok _ (Array.mem_of_getElem? hit)
  | bool | number => cases go; exact True.intro

theorem properPlace (a : Allocator) (r : Roots) (h : Heap) (s : File) (v : Value) :
    Preserves h (place a r h s v).1 ∧ Proper (place a r h s v).1 (place a r h s v).2 := by
  cases v with
  | flag | number => exact ⟨Storage.Memory.Origin.unchanged,True.intro⟩
  | words xs =>
    cases xs with
    | nil => exact ⟨Storage.Memory.Origin.unchanged,rfl⟩
    | cons x xs =>
      exact ⟨Storage.Memory.Origin.written,x::xs,by simp [place,Heap.put]⟩

theorem properCompute (ok : FileProper h s) {e : TExpr} {q : Heap × Slot}
    (go : compute a r h s e = some q) : Preserves h q.1 ∧ Proper q.1 q.2 := by
  have direct {o : TOp} (go : ((fetch s o).map fun x => (h,x)) = some q) :
      Preserves h q.1 ∧ Proper q.1 q.2 := by
    obtain ⟨x,hit,rfl⟩ := Option.map_eq_some_iff.mp go
    exact ⟨Storage.Memory.Origin.unchanged,ok.fetch hit⟩
  have general {v : Option Value} (go : v.map (place a r h s) = some q) :
      Preserves h q.1 ∧ Proper q.1 q.2 := by
    obtain ⟨v,_,rfl⟩ := Option.map_eq_some_iff.mp go
    exact properPlace a r h s v
  cases e with
  | use o => exact direct go
  | load pl =>
    rcases pl with ⟨i,_|j⟩
    · exact direct go
    · exact general go
  | _ => exact general go

theorem properModify {xs : List Nat} (ok : Proper h x) (empty : ∀ v, x = .val v → xs = [])
    (go : Vector.modify a r h s (.words xs) x = some (h',y)) : Preserves h h' ∧ Proper h' y := by
  cases x with
  | val v =>
    cases Option.some.inj go
    exact ⟨Storage.Memory.Origin.unchanged,empty v rfl⟩
  | shared i =>
    cases Option.some.inj go
    exact ⟨Storage.Memory.Origin.written,xs,by simp [Heap.put]⟩
  | borrowed => exact absurd ok id
  | _ => cases go

theorem properExec (ok : FileProper h s) {stmt : TStmt} {q : Heap × File}
    (go : exec a host h files s stmt = some q) : Preserves h q.1 ∧ FileProper q.1 q.2 := by
  cases stmt with
  | letv d e =>
    simp only [exec,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at go
    obtain ⟨⟨h',x⟩,made,t,stored,rfl⟩ := go
    obtain ⟨grow,new⟩ := properCompute ok made
    exact ⟨grow,(ok.later grow).keep new stored⟩
  | assign pl o =>
    rcases pl with ⟨d,_|j⟩
    · simp only [exec,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq] at go
      obtain ⟨x,hit,t,stored,rfl⟩ := go
      exact ⟨Storage.Memory.Origin.unchanged,ok.keep (ok.fetch hit) stored⟩
    · simp only [exec,Option.bind_eq_bind,Option.bind_eq_some_iff] at go
      obtain ⟨v,_,go⟩ := go
      split at go
      · rename_i n _
        simp only [Option.bind_eq_some_iff] at go
        obtain ⟨w,_,go⟩ := go
        split at go
        · rename_i i _
          simp only [Option.bind_eq_some_iff] at go
          obtain ⟨x,hit,c,seen,go⟩ := go
          split at go
          · rename_i xs
            simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at go
            obtain ⟨_,inside,⟨h',y⟩,made,rfl⟩ := go
            have have_ := ok x (Array.mem_of_getElem? hit)
            have fit : i < xs.length := by
              by_cases fit : i < xs.length
              · exact fit
              · simp [guard,fit] at inside
            have empty : ∀ v, x = .val v → xs.set i n = [] := by
              rintro v rfl
              cases seen
              have none : xs = [] := have_
              subst none
              rfl
            obtain ⟨grow,new⟩ := properModify have_ empty made
            exact ⟨grow,(ok.later grow).set new d⟩
          · contradiction
        · contradiction
      · contradiction
  | bounds d o pl =>
    simp only [exec,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at go
    obtain ⟨_,_,_,_,v,made,t,stored,rfl⟩ := go
    refine ⟨Storage.Memory.Origin.unchanged,ok.keep ?_ stored⟩
    unfold boundsValue at made
    split at made <;> cases made
    exact True.intro
  | _ => contradiction

theorem properLend (ok : FileProper h s) {args : List TArg} {q : File × List Slot × Cursor.Roots}
    (go : lend s k args = some q) : FileProper h q.1 ∧ ∀ x ∈ q.2.1, Proper h x := by
  induction args generalizing s k q with
  | nil => cases go; exact ⟨ok,by simp⟩
  | cons arg args ih =>
    have later : ∀ {got : Option Slot} {t : File}, (∀ x, got = some x → Proper h x) →
        FileProper h t →
        (got.bind fun x => (lend t (k+1) args).bind fun q =>
          some (q.1,x::q.2.1,Cursor.record k arg q.2.2)) = some q →
        FileProper h q.1 ∧ ∀ x ∈ q.2.1, Proper h x := by
      intro got t one left go
      simp only [Option.bind_eq_some_iff,Option.some.injEq] at go
      obtain ⟨x,hit,q,rest,rfl⟩ := go
      obtain ⟨after,others⟩ := ih left rest
      refine ⟨after,fun y mem => ?_⟩
      rcases List.mem_cons.mp mem with rfl | mem
      · exact one _ hit
      · exact others y mem
    cases arg with
    | value o => exact later (fun _ hit => ok.fetch hit) ok go
    | shared i => exact later (fun _ hit => ok.fetch (o := .copy i) hit) ok go
    | mutable i =>
      exact later (fun _ hit => ok.fetch (o := .copy i) hit)
        (ok.set (x := .uninit) True.intro i) go

theorem properFresh {xs : List Slot} (ok : ∀ x ∈ xs, Proper h x) (n : Nat) :
    FileProper h (fresh n xs) := by
  intro x mem
  simp only [fresh,List.mem_toArray,List.mem_append,List.mem_replicate] at mem
  rcases mem with old | ⟨_,rfl⟩
  · exact ok x old
  · exact True.intro

theorem properBack {finals caller : File} {roots : Cursor.Roots} (one : FileProper h finals)
    (two : FileProper h caller) (go : giveBack finals caller roots = some t) : FileProper h t := by
  induction roots generalizing finals caller with
  | nil => cases go; exact two
  | cons pair tail ih =>
    rcases pair with ⟨k,d⟩
    simp only [giveBack,Option.bind_eq_bind,Option.bind_eq_some_iff] at go
    obtain ⟨x,hit,c,stored,go⟩ := go
    exact ih (one.set (x := .uninit) True.intro k) (two.keep (one.fetch hit) stored) go

variable {m id pc : Nat} {l : Cursor.Link} {rest : List (Point File)}

theorem properResume (one : Proper h x) (file : FileProper h s)
    (others : ∀ u ∈ rest, FileProper h u.slots)
    (go : resume (blocks a host) h m s l rest x = some w) : Sound w := by
  rcases l with ⟨size,_|r⟩
  · cases rest <;> cases go <;> exact ⟨one,file⟩
  · cases rest with
    | nil => cases go
    | cons caller rest =>
      simp only [resume,blocks,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq] at go
      obtain ⟨t,⟨c,back,stored⟩,rfl⟩ := go
      intro u mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact (properBack file (others _ List.mem_cons_self) back).keep one stored
      · exact others u (List.mem_cons_of_mem _ mem)

theorem properStep (ok : Sound w) (go : step (blocks a host) p w = some w') : Sound w' := by
  rcases w with ⟨h,st⟩
  cases st with
  | returned => cases go
  | active n frames =>
    cases frames with
    | nil => cases go
    | cons top rest =>
      rcases top with ⟨id,pc,s,l⟩
      have file : FileProper h s := ok _ List.mem_cons_self
      have others : ∀ u ∈ rest, FileProper h u.slots := fun u mem => ok u (List.mem_cons_of_mem _ mem)
      have same (m id pc : Nat) (l : Cursor.Link) :
          Sound ⟨h,.active m (⟨id,pc,s,l⟩ :: rest)⟩ := by
        intro u mem
        rcases List.mem_cons.mp mem with rfl | mem
        · exact file
        · exact others u mem
      simp only [step,Option.bind_eq_bind,Option.bind_eq_some_iff] at go
      obtain ⟨f,_,go⟩ := go
      unfold pass at go
      split at go
      · cases go; exact same _ _ _ _
      · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
          Option.some.injEq] at go
        obtain ⟨_,_,rfl⟩ := go
        exact same _ _ _ _
      · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at go
        obtain ⟨_,_,_,_,go⟩ := go
        split at go <;> cases go
        exact same _ _ _ _
      · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at go
        obtain ⟨m,_,go⟩ := go
        unfold statement at go
        split at go
        · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at go
          obtain ⟨_,_,go⟩ := go
          split at go
          · simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at go
            obtain ⟨_,_,rfl⟩ := go
            exact same _ _ _ _
          · contradiction
        · cases go; exact same _ _ _ _
        · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
            Option.some.injEq,blocks] at go
          obtain ⟨g,_,_,_,⟨t,xs,roots⟩,given,_,_,_,_,rfl⟩ := go
          obtain ⟨left,passed⟩ := properLend file given
          intro u mem
          rcases List.mem_cons.mp mem with rfl | mem
          · exact properFresh passed _
          rcases List.mem_cons.mp mem with rfl | mem
          · exact left
          · exact others u mem
        · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at go
          obtain ⟨x,hit,go⟩ := go
          exact properResume (file.fetch hit) file others go
        · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
            Option.some.injEq] at go
          obtain ⟨⟨h',t⟩,done,rfl⟩ := go
          obtain ⟨grow,new⟩ := properExec file done
          intro u mem
          rcases List.mem_cons.mp mem with rfl | mem
          · exact new
          · exact (others u mem).later grow
      · contradiction

theorem properStart {c ws : List Nat} {b d : Nat} (holds : Holds h b d c ws) (id : Nat)
    (f : TypedFn) (n : Nat) : Sound (begin id f h b d n) := by
  intro u mem
  cases List.mem_singleton.mp mem
  refine properFresh (fun x mem => ?_) _
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact ⟨_,holds.1⟩
  · exact ⟨_,holds.2⟩
  · exact True.intro

/-! The typed driver stands beside every state of the machine. -/

def Tracks (fs : Signatures) (p : Program) (size : Nat) (u : Plain) : Prop :=
  ∃ x st, Raw.Safe fs x ∧ Rel p size x u ∧ Cursor.Matches x st

theorem Tracks.step {size : Nat} (checked : Raw.Checked p fs) (beside : Tracks fs p size u)
    (go : Flat.step values p u = some u') : Tracks fs p size u' := by
  obtain ⟨x,st,safe,rel,before⟩ := beside
  generalize enough : Cursor.clock st = fuel
  induction fuel using Nat.strongRecOn generalizing x st with
  | ind fuel ih =>
    have next := follow safe rel
    cases hit : Cursor.next p x with
    | none =>
      rw [hit] at next
      cases next.symm.trans go
    | some y =>
      rw [hit] at next
      obtain ⟨st',after,strict⟩ := Cursor.advance before hit
      have paid := Cursor.charged strict
      have safely := Raw.preserved checked safe hit
      rcases next with silent | ⟨v,moved,related⟩
      · exact ih _ (enough ▸ paid) y st' safely silent after rfl
      · cases moved.symm.trans go
        exact ⟨y,st',safely,related,after⟩

/-- The types of all frames, the running one and those that wait. -/
theorem Tracks.typed {size : Nat} {n : Nat} {points : List (Point Slots)}
    (beside : Tracks fs p size ⟨(),.active n points⟩) :
    ∀ u ∈ points, ∃ ts, Typed ts u.slots := by
  obtain ⟨x,_,safe,rel,before⟩ := beside
  cases rel with
  | @live _ a u rest points top same root =>
    have all := Vector.Readback.active safe
    intro v mem
    rcases List.mem_cons.mp mem with rfl | below
    · obtain ⟨ts,ok⟩ := all a List.mem_cons_self
      exact ⟨ts,top.1 ▸ ok⟩
    · have : ∃ b ∈ rest, b.slots = v.slots := by
        clear all safe root top before mem
        induction same with
        | nil => cases below
        | cons top _ ih =>
          rcases List.mem_cons.mp below with rfl | mem
          · exact ⟨_,List.mem_cons_self,top.1⟩
          · obtain ⟨b,inside,eq⟩ := ih mem
            exact ⟨b,List.mem_cons_of_mem _ inside,eq⟩
      obtain ⟨b,inside,eq⟩ := this
      obtain ⟨ts,ok⟩ := all b (List.mem_cons_of_mem _ inside)
      exact ⟨ts,eq ▸ ok⟩

/-- A state that a kernel run can reach. -/
structure Ready (fs : Signatures) (p : Program) (w : Stored) : Prop where
  sound : Sound w
  typed : ∃ u, Reads w u ∧ Tracks fs p 3 u

theorem Ready.step (checked : Raw.Checked p fs) (ok : Ready fs p w)
    (go : Flat.step (blocks a host) p w = some w') : Ready fs p w' := by
  obtain ⟨u,reads,beside⟩ := ok.typed
  have both := stepped a host p reads
  rw [go] at both
  cases move : Flat.step values p u with
  | none => rw [move] at both; cases both
  | some u' =>
    rw [move] at both
    cases both with
    | some next => exact ⟨properStep ok.sound go,u',next,beside.step checked move⟩

theorem Ready.start {c ws : List Nat} {b d : Nat} (checked : Raw.Checked p fs)
    (target : p id = some f) (sig : f.signature.params = Admission.signature)
    (words : Raw.Events.Words c ws n) (holds : Holds h b d c ws) :
    Ready fs p (begin id f h b d n) := by
  have safe := Raw.Events.ready (checked _ _ target).2 sig words
  rw [Storage.initial] at safe
  exact ⟨properStart holds id f n,_,begun holds,_,_,safe,started (args := params c ws n) target,.live .base⟩

run_cmd do
  checkNativeProofAxioms ``properStep
  checkNativeProofAxioms ``Tracks.step
  checkNativeProofAxioms ``Tracks.typed
  checkNativeProofAxioms ``Ready.step
  checkNativeProofAxioms ``Ready.start

end NativeProof.Frames.Flat
