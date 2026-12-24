import OpenCoreObserve

namespace Makoto.S1.CoreVC.Native.OpenCore
open Bridge
open Machine (Config Label step Prefix Finishes Safe)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
open Entry (Event Answered)
open Machine (Task)
open FullTrace (Work Eval)

inductive Steps (p : Schema.Program) : Config → List Label → Config → Prop where
  | nil {c} : Steps p c [] c
  | cons {c e d es t} : step p c = some (e,d) → Steps p d es t → Steps p c (e :: es) t

/-- Every push is matched to the corresponding return, with the
entire nested call interval between the two. Events are in preorder. -/
inductive Balanced : List Label → List Event → Prop where
  | nil : Balanced [] []
  | skip {ls es} : Balanced ls es → Balanced (.silent :: ls) es
  | pair {ls es ks fs} : Balanced ls es → Balanced ks fs → Balanced (ls ++ ks) (es ++ fs)
  | call {ls es} (e : Event) : Balanced ls es →
      Balanced (.push e.target e.args :: (ls ++ [.pop e])) (e :: es)

def Spans (p : Schema.Program) (c d : Config) (es : List Event) :=
  ∃ ls, Steps p c ls d ∧ Balanced ls es

variable {p : Schema.Program} {c d t : Config} {ls ks : List Label} {es fs : List Event}
  {s u : State} {w : Work}

theorem chain (first : Steps p c ls d) (second : Steps p d ks t) :
    Steps p c (ls ++ ks) t := by
  induction first with
  | nil => exact second
  | cons edge _ ih => exact .cons edge (ih second)

theorem onestep (first : step p c = some (.silent,d)) (second : Spans p d t es) :
    Spans p c t es := by
  obtain ⟨_,path,b⟩ := second
  exact ⟨_,.cons first path,.skip b⟩

theorem thenSpan (first : Spans p c d es) (second : Spans p d t fs) :
    Spans p c t (es ++ fs) := by
  obtain ⟨_,a,b⟩ := first
  obtain ⟨_,u,v⟩ := second
  exact ⟨_,chain a u,.pair b v⟩

theorem single (edge : step p c = some (.silent,d)) : Spans p c d [] :=
  ⟨_,.cons edge .nil,.skip .nil⟩

/-- Lift a big-step derivation under any continuation. The proof never
tests preconditions or contracts or consults the evidence verifier. -/
theorem nested (ev : Eval p w u es) (l : List Task) :
    Spans p (Machine.start w l) ⟨l,u⟩ es := by
  induction ev generalizing l with
  | empty => exact single rfl
  | @next f s a t op tail _ _ i dec _ _ head later =>
    have first := head (.block f tail :: l)
    exact onestep (by simp [Machine.start,step,dec]) (thenSpan first (later l))
  | store got fit =>
    exact single (by simp [Machine.start,step,got,fit,guard])
  | test got =>
    exact single (by simp [Machine.start,step,got,guard])
  | take got bit _ path =>
    exact onestep (by simp [Machine.start,step,got,bit,guard]) (path l)
  | @invoke f g s a args x events c b k arg pos read _ ret dst fit call =>
    obtain ⟨ls,inside,pair⟩ := call (.restore f c s args b :: l)
    have pop : step p ⟨.restore f c s args b :: l,a⟩ =
        some (.pop ⟨c.target,args,a,x⟩,⟨l,Bridge.set s c.dst x⟩) := by
      simp [step,ret,dst,fit,guard]
    refine ⟨_,?_,.call ⟨c.target,args,a,x⟩ pair⟩
    exact .cons (by simp [Machine.start,step,arg,pos,read]) (chain inside (.cons pop .nil))
  | @stop f s a events w _ zero head =>
    have last : Spans p ⟨.decideLoop f w :: l,a⟩ ⟨l,a⟩ [] :=
      single (by simp [step,zero])
    have all := thenSpan (head (.decideLoop f w :: l)) last
    rw [List.append_nil] at all
    exact onestep rfl all
  | @again f s t a v front mid after w _ one _ _ head inside more =>
    have test : Spans p ⟨.decideLoop f w :: l,a⟩ ⟨.instr f (.cycle w) :: l,v⟩ mid :=
      onestep (by simp [Machine.start,step,one,guard]) (inside (.instr f (.cycle w) :: l))
    exact onestep rfl (thenSpan (thenSpan (head (.decideLoop f w :: l)) test) (more l))

#print axioms chain
#print axioms nested
end Makoto.S1.CoreVC.Native.OpenCore
