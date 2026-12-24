import LoanTraceCertified
import LoanControlNestedVC

/-! The second release has an initial dispatch, an inner break and a
labelled continue to the outer loop. The trace distinguishes both paths
and includes the unconditional dispatch after the outer loop. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Traced
open Fixture (Row)
open Sequence.Demo (atIndex)
open CoreVC.Native.Example.CheckedMixed
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 12000000

open Structured.Nested (body inner program bytes)

theorem service_model {p : Schema.Program} (link : Structured.Interface p) :
    model p = model merged := by
  have run (o : Sequence.Orders) : perform p o = perform merged o := by
    funext s k
    cases k <;> try rfl
    · simp only [perform,stepCall,link.1,link.2,Structured.original.1,Structured.original.2]
    · simp only [perform,exitCall,link.1,link.2,Structured.original.1,Structured.original.2]
  simp only [model,block,run,Structured.model]

def marks (n : Nat) : Nat → List Tag
  | 0 => [none]
  | i+1 =>
    let more := some (some (.num .u8 (n-i : Nat)),liveResult i (n-i),
      some (.num .u8 (n-i-1 : Nat))) :: marks n i
    if i+1 < n then none :: more else more

theorem length_marks (n i : Nat) :
    (marks n i).length = 1 + i + min i (n-1) := by
  induction i with
  | zero => simp [marks]
  | succ i ih =>
    rw [marks]
    split <;> simp [ih] <;> omega

def Loaded (n i k : Nat) (s : Frame) :=
  s 0 = some (.num .u8 n) ∧ s 5 = liveResult i k ∧
  ∃ x y u v, Loop.Live s k i (rows x y u v)

def Ready (n i k : Nat) (s : State) :=
  Loaded n i k s.frame ∧ s.history.map tag = marks n i

variable {n i k : Nat} {s : Frame} {log : List Record}

theorem refresh (h : Loaded n i k s) (c : Structured.Choice) (history : List Record) :
    ∃ t r, block merged c.val [.dispatch] ⟨s,history⟩ = some ⟨t,r::history⟩ ∧
      Loaded n i k t ∧ tag r = none := by
  obtain ⟨arg,old,x,y,u,v,live⟩ := h
  obtain ⟨r,_,empty,resume,exec⟩ := exited Structured.original live.1
  refine ⟨bindArray s (written x y u v),r,?_,⟨arg,old,x,y,
    Joint.Dispatch.postLeft y u,Joint.Dispatch.postRight y v,rfl,live.2⟩,by simp [tag,empty]⟩
  simp [block,List.foldlM,perform,(exec _ c.property).1,save,resume]

def flagged (s : Frame) (j : Nat) (b : Bool) := setSlot s j (some (.scalar (.flag b)))

theorem positive {j v : Nat} (value : s j = some (.num .u8 v)) (dst : Nat)
    (history : List Record) (c : Structured.Choice) :
    block merged c.val [.positive dst j] ⟨s,history⟩ =
      some ⟨flagged s dst (decide (0 < v)),history⟩ := by
  simp [block,List.foldlM,perform,Loop.applyOp,value,flagged,Value.num]

theorem inner_path {q : Control.Post State Value} (pos : 0 < n) (size : k+(i+1) = n)
    (loaded : Loaded n (i+1) k s)
    (pending : log.map tag =
      some (some (.num .u8 (k+1 : Nat)),liveResult i (k+1),some (.num .u8 k)) :: marks n i)
    (leave : ∀ t, Ready n (i+1) k t → q .normal t)
    (resume : ∀ t, Ready n (i+1) k t → q (.jump false 0) t) :
    Control.pre (model merged) inner q ⟨s,log⟩ := by
  refine ⟨fun _ t => t = ⟨s,log⟩,⟨0,rfl⟩,?_⟩
  rintro _ _ rfl c
  have head := positive loaded.1 7 log c
  rw [show decide (0 < n) = true by simp [pos]] at head
  refine ⟨_,true,head,rfl,?_⟩
  intro guardOrder
  obtain ⟨arg,old,x,y,u,v,live⟩ := loaded
  let h := flagged s 7 true
  have test := positive (s := h) (j := 2) (v := k) live.2.1 8 log guardOrder
  let t := flagged h 8 (decide (0 < k))
  have live' : Loaded n (i+1) k t := ⟨arg,old,x,y,u,v,live⟩
  refine ⟨⟨t,log⟩,test,decide (0 < k),?_,?_⟩
  · cases k <;> rfl
  have eq : n-i = k+1 := by omega
  cases k with
  | zero =>
    refine resume _ ⟨live',?_⟩
    simp [marks,eq,pending,show ¬i+1 < n by omega]
  | succ k =>
    intro order
    obtain ⟨ret,r,exec,good,direct⟩ := refresh live' order log
    refine ⟨⟨ret,r::log⟩,exec,leave _ ⟨good,?_⟩⟩
    simp [marks,eq,direct,pending,show i+1 < n by omega]

end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Traced
