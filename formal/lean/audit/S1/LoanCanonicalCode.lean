import LoanNestedUsed

/-! The Core reader coalesces adjacent instructions into a single
block. Compile a fragment with a continuation, assigning fresh Boolean
temporaries in source order. Prove equality of typed conditions for the
actual grouping and the tree with explicit sequence nodes. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical
open Control Steps
open Sequence.Certificates.NestedReceipt
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

def width : Fragment → Nat
  | .skip | .dispatch | .resume => 0
  | .innerLoop => 2
  | .seq a b => width a + width b
  | .choose a b => 1 + width a + width b

def loopAt (i : Nat) : Code :=
  .loop [.positive i 0] i
    (.seq (.run [.positive (i+1) 2])
      (.seq (.branch (i+1)
        (.seq (.run [.dispatch]) (.seq (.jump true 0) .skip))
        (.seq (.jump false 1) .skip)) .skip))

def treeAt : Fragment → Nat → Code
  | .skip,_ => .skip
  | .dispatch,_ => .run [.dispatch]
  | .innerLoop,i => loopAt i
  | .resume,_ => .jump false 0
  | .seq a b,i => .seq (treeAt a i) (treeAt b (i + width a))
  | .choose a b,i => .seq (.run [.positive i 2])
      (.branch i (treeAt a (i+1)) (treeAt b (i+1 + width a)))

def lower : Fragment → Nat → Code → Code
  | .skip,_,t => t
  | .dispatch,_,t => prepend .dispatch t
  | .innerLoop,i,t => .seq (loopAt i) t
  | .resume,_,t => .seq (.jump false 0) t
  | .seq a b,i,t => lower a i (lower b (i + width a) t)
  | .choose a b,i,t => prepend (.positive i 2)
      (.seq (.branch i (lower a (i+1) .skip) (lower b (i+1 + width a) .skip)) t)

def context (body : Code) : Code :=
  .seq (.run (.dispatch :: Loop.code.setup))
    (.seq (.loop Loop.code.head 4 body)
      (.seq (.run Loop.code.tail) (.seq (.stop (some 3)) .skip)))

def updated (tail : Code) :=
  prepend .step (prepend (.copy 2 5) (prepend (.increment 6 3) (prepend (.copy 3 6) tail)))

def counter (f : Fragment) := context (updated (lower f 7 .skip))

variable {l : Layout} {q : Goal}

theorem single (a : Loop.Op) (t : Code) : vc l (prepend a t) q = atom l a (vc l t q) := by
  unfold prepend
  split <;> rfl

theorem combine (a b : Code) : vc l (.seq a b) q = vc l a (chain q (vc l b q)) := rfl

theorem same (q : Goal) : chain q (q .normal) = q := by
  funext label
  cases label <;> rfl

theorem compose (q : Goal) (k u : Frame → Prop) : chain (chain q k) u = chain q u := by
  funext label
  cases label <;> rfl

theorem branch {a b c d : Code} (i : Nat) (h : vc l a q = vc l b q)
    (k : vc l c q = vc l d q) : vc l (.branch i a c) q = vc l (.branch i b d) q := by
  funext s
  simp only [vc,h,k]

theorem rearrange (l : Layout) (f : Fragment) (i : Nat) (t : Code) (q : Goal) :
    vc l (lower f i t) q = vc l (treeAt f i) (chain q (vc l t q)) := by
  induction f generalizing i t q with
  | skip | innerLoop | resume => rfl
  | dispatch => exact single _ _
  | seq a b ha hb =>
    simp only [lower,treeAt,combine,ha,hb,compose]
  | choose a b ha hb =>
    have done (g : Goal) : chain g (vc l .skip g) = g := same g
    simp only [lower,treeAt,single,combine]
    apply congrArg (atom l (.positive i 2))
    apply branch
    · rw [ha,done]
    · rw [hb,done]

theorem group (l : Layout) (tail : Code) (q : Goal) :
    vc l (updated tail) q = vc l (.seq (.run Loop.code.body) tail) q := by
  simp only [updated,single]
  rfl

theorem inside (l : Layout) {a b : Code} (h : vc l a = vc l b) :
    vc l (context a) = vc l (context b) := by
  funext q s
  simp only [context,vc,h]

theorem normalized (l : Layout) (f : Fragment) :
    vc l (counter f) = vc l (sequence (treeAt f 7)) := by
  apply inside
  funext q
  rw [group,combine,combine,rearrange,combine]

#print axioms rearrange
#print axioms normalized
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical
