import DataCallOriginStatements

/-! A control invariant independent of typing and dynamic advice.
    Each window and loop still belongs to the body of its enclosing frame. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Origin
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192

variable {p : Program} {root code : Block} {x : Stmt} {w next : Window}
  {b : Budget} {c : Config Window} {k : Spine Window} {fid : Nat} {a : Advice}

def Visible (root code : Block) : Prop := statements code ⊆ statements root

theorem subtree (mem : x ∈ code) :
    x ∈ statements code ∧ nested x.kind ⊆ statements code := by
  induction code with
  | nil => contradiction
  | cons y rest ih =>
    cases y
    rw [statements]
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨.head _,fun z seen => .tail _ (List.mem_append_left _ seen)⟩
    · obtain ⟨here,below⟩ := ih tail
      exact ⟨.tail _ (List.mem_append_right _ here),
        fun z seen => .tail _ (List.mem_append_right _ (below seen))⟩

theorem fetched (seen : Visible root w.body) (found : machine.fetch w = some (x,next)) :
    x ∈ statements root ∧ nested x.kind ⊆ statements root ∧ Visible root next.body := by
  simp only [machine,Raw.advance,Option.map_eq_some_iff,Prod.mk.injEq] at found
  obtain ⟨_,atPC,rfl,rfl⟩ := found
  obtain ⟨here,below⟩ := subtree (List.mem_of_getElem? atPC)
  exact ⟨seen here,fun _ mem => seen (below mem),seen⟩

theorem selected {arms : List SwitchArm} {arm : SwitchArm} (mem : arm ∈ arms) :
    statements arm.body ⊆ alternatives arms := by
  induction arms with
  | nil => contradiction
  | cons y rest ih =>
    cases y
    rw [alternatives]
    rcases List.mem_cons.mp mem with rfl | tail
    · exact fun _ seen => List.mem_append_left _ seen
    · exact fun _ seen => List.mem_append_right _ (ih tail seen)

def Owner (p : Program) (fid : Nat) (code : Block) : Prop :=
  ∃ f, p.fns[fid]? = some f ∧ f.body = some code

def Allowed (p : Program) (root : Block) : Op → Prop
  | .enter block => Visible root block
  | .loop l => Visible root l.head ∧ Visible root l.body
  | .call i _ _ block => Owner p i block
  | _ => True

theorem invoking {lock : Bool} : Allowed p root (invoke p a fid lock) := by
  unfold invoke
  split
  · trivial
  · split
    · trivial
    · rename_i f here
      split
      · exact ⟨f,here,by assumption⟩
      · split <;> trivial

theorem planned (seen : nested x.kind ⊆ statements root) : Allowed p root (plan p a x) := by
  have both {l r : Block} (inside : statements l ++ statements r ⊆ statements root) :
      Visible root l ∧ Visible root r :=
    ⟨fun _ mem => inside (List.mem_append_left _ mem),fun _ mem => inside (List.mem_append_right _ mem)⟩
  have atoms : Allowed p root (atom a) := by unfold atom; split <;> trivial
  obtain ⟨kind,site,span⟩ := x
  cases kind <;> simp only [plan] <;> try (first | exact atoms | trivial)
  case Call dst callee args ghosts => cases callee; exact invoking
  case WithLock => exact invoking
  case If =>
    simp only [nested] at seen
    split
    · trivial
    · split
      · exact (both seen).1
      · exact (both seen).2
  case Switch =>
    simp only [nested] at seen
    split
    · trivial
    · split
      · rename_i arm here
        exact fun _ mem => seen (selected (List.mem_of_getElem? here) mem)
      · trivial
  case While => simp only [nested] at seen; exact both seen
  all_goals split <;> (try split) <;> first | exact atoms | trivial

def SourceOf (root : Block) : Cont Window → Prop
  | .block w => Visible root w.body
  | .loop l _ _ => Visible root l.head ∧ Visible root l.body

def Well (root : Block) (k : Spine Window) := ∀ y ∈ k, SourceOf root y

theorem cons {y : Cont Window} : Well root (y::k) ↔ SourceOf root y ∧ Well root k := by
  simp [Well]

theorem jump {out : Spine Window} {leave : Bool} {d : Nat}
    (prior : Well root k) (move : unwind leave d k = .ok out) : Well root out := by
  obtain ⟨before,l,q,first,after,rfl,_,_,rfl⟩ := target move
  have tail : Well root (.loop l q first :: after) := fun _ mem => prior _ (List.mem_append_right _ mem)
  obtain ⟨seen,rest⟩ := cons.mp tail
  split
  · exact rest
  · exact cons.mpr ⟨seen,rest⟩

def Belongs (p : Program) (fr : Raw.Frame Window) : Prop :=
  ∃ root, Owner p fr.fid root ∧ Well root fr.stack

def Form (p : Program) (c : Config Window) : Prop :=
  Belongs p c.live ∧ ∀ fr ∈ c.saved, Belongs p fr

theorem opened {lock : Bool} (owner : Owner p fid code) :
    Belongs p (start machine fid code lock) := by
  exact ⟨code,owner,cons.mpr ⟨fun _ mem => mem,by simp [Well]⟩⟩

theorem acting {op : Op} (owner : Owner p c.live.fid root) (stack : Well root c.live.stack)
    (other : ∀ fr ∈ c.saved, Belongs p fr) (can : Allowed p root op) :
    Form p (act machine b c op).state := by
  have prior : Form p c := ⟨⟨root,owner,stack⟩,other⟩
  cases op <;> simp only [act] <;> try exact prior
  case enter => exact ⟨⟨root,owner,cons.mpr ⟨can,stack⟩⟩,other⟩
  case loop => exact ⟨⟨root,owner,cons.mpr ⟨can,stack⟩⟩,other⟩
  case jump =>
    split
    · exact ⟨⟨root,owner,jump stack (by assumption)⟩,other⟩
    · exact prior
  case call =>
    split
    · exact prior
    · exact ⟨opened can,List.forall_mem_cons.mpr ⟨prior.1,other⟩⟩
  case ret =>
    split
    · exact prior
    · rename_i caller more frames
      rw [frames] at other
      exact List.forall_mem_cons.mp other

theorem stepForm (prior : Form p c) : Form p (step machine p b a c).state := by
  obtain ⟨⟨root,owner,stack⟩,other⟩ := prior
  have same : Form p c := ⟨⟨root,owner,stack⟩,other⟩
  match top : c.live.stack with
  | [] => simp only [step,top,dispatch]; exact same
  | .block w::k =>
    rw [top] at stack
    obtain ⟨seen,rest⟩ := cons.mp stack
    simp only [step,top,dispatch]
    cases found : machine.fetch w with
    | none => exact ⟨⟨root,owner,rest⟩,other⟩
    | some pair =>
      obtain ⟨x,next⟩ := pair
      obtain ⟨_,below,tail⟩ := fetched seen found
      simp only [fetch]
      split
      · exact same
      · split
        · exact ⟨⟨root,owner,cons.mpr ⟨tail,rest⟩⟩,other⟩
        · exact acting owner (cons.mpr ⟨tail,rest⟩) other (planned below)
  | .loop l q first::k =>
    rw [top] at stack
    obtain ⟨seen,rest⟩ := cons.mp stack
    simp only [SourceOf] at seen
    simp only [step,top,dispatch]
    cases q <;> simp only [phaseStep]
    case top =>
      split
      · exact same
      · exact ⟨⟨root,owner,cons.mpr ⟨seen.1,cons.mpr ⟨seen,rest⟩⟩⟩,other⟩
    case head =>
      split
      · exact same
      · split
        · exact ⟨⟨root,owner,cons.mpr ⟨seen.2,cons.mpr ⟨seen,rest⟩⟩⟩,other⟩
        · exact ⟨⟨root,owner,rest⟩,other⟩
    case body => exact ⟨⟨root,owner,cons.mpr ⟨seen,rest⟩⟩,other⟩

#print axioms stepForm

end Makoto.S1.Raw.Full.Calls.Separation.Origin
