import HostLoanPartitionStep

/-! Check every body, including all arms of conditionals, switches and loops.
    Entry, joins and return continuations start with fresh slot identities.
    Running out of traversal fuel cannot certify a nonempty block. -/
namespace Makoto.S1.Raw.Full.Calls.Partition
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

def children : StmtKind → List Block
  | .If _ a b => [a,b]
  | .While a _ _ _ b _ => [a,b]
  | .Switch _ arms => arms.map (·.body)
  | _ => []

def ready (src : Sources) : StmtKind → Bool
  | .Call _ _ args _ => (duties args).all (apart src)
  | _ => true

def scan : Nat → Sources → Block → Bool
  | _,_,[] => true
  | 0,_,_::_ => false
  | n+1,src,x::xs => ready src x.kind &&
      (children x.kind).all (scan n startAt) &&
      scan n ((carry src x.kind).getD startAt) xs

def scanAll (p : Program) (n : Nat) :=
  p.fns.all fun f => f.body.all (scan n startAt)

def Code (src : Sources) (code : Block) : Prop := ∃ n, scan n src code = true

def All (p : Program) : Prop :=
  ∀ (fid : Nat) (f : Func) body, p.fns[fid]? = some f → f.body = some body → Code startAt body

def Plain : Cont Window → Prop
  | .block w => Code startAt (machine.rest w)
  | .loop l _ _ => Code startAt l.head ∧ Code startAt l.body

def Stack (k : Spine Window) : Prop := ∀ y ∈ k, Plain y

def Current (m : Store) : Spine Window → Prop
  | .block w::k => ∃ src v, Code src (machine.rest w) ∧ Tracks src v m ∧ Stack k
  | k => Stack k

def Saved (c : Config Window) := ∀ fr ∈ c.saved, Stack fr.stack

def InvAt (c : Config Window) (s : State) : Prop := Current s.live.store c.live.stack ∧ Saved c

variable {p : Program} {src : Sources} {n fid : Nat} {x : Stmt} {xs : Block}
  {m : Store} {a : Advice} {k : Spine Window} {w next : Window}
  {c : Config Window} {b : Budget}

theorem scanned (ok : scanAll p n = true) : All p := by
  intro i f body here code
  exact ⟨n,(Option.all_eq_true ..).mp (List.all_eq_true.mp ok f (List.mem_of_getElem? here)) _ code⟩

theorem head (code : Code src (x::xs)) :
    ready src x.kind = true ∧ (∀ y ∈ children x.kind, Code startAt y) ∧
    Code ((carry src x.kind).getD startAt) xs := by
  obtain ⟨n,ok⟩ := code
  cases n with
  | zero => contradiction
  | succ n =>
    simp only [scan,Bool.and_eq_true,List.all_eq_true] at ok
    exact ⟨ok.1.1,fun y hit => ⟨n,ok.1.2 y hit⟩,n,ok.2⟩

theorem cons {y : Cont Window} : Stack (y::k) ↔ Plain y ∧ Stack k := by simp [Stack]

theorem fresh (ok : Stack k) : Current m k := by
  match k with
  | .block w::rest => exact ⟨_,_,(cons.mp ok).1,initial m,(cons.mp ok).2⟩
  | [] | .loop ..::_ => exact ok

theorem opened {code : Block} {lock : Bool} (ok : Code startAt code) :
    Stack (start machine fid code lock).stack := by
  refine cons.mpr ⟨?_,by simp [Stack]⟩
  change Code startAt (machine.rest (machine.start code))
  rw [machine.init]
  exact ok

theorem jump {out : Spine Window} {leave : Bool} {d : Nat}
    (prior : Stack k) (move : unwind leave d k = .ok out) : Stack out := by
  obtain ⟨before,l,q,first,after,rfl,_,_,rfl⟩ := target move
  have tail : Stack (.loop l q first :: after) := fun _ mem => prior _ (List.mem_append_right _ mem)
  obtain ⟨seen,rest⟩ := cons.mp tail
  split
  · exact rest
  · exact cons.mpr ⟨seen,rest⟩

theorem fetched (found : machine.fetch w = some (x,next)) :
    machine.rest w = x :: machine.rest next := by
  have view := machine.current w
  rw [found] at view
  cases hh : machine.rest w <;> simp_all [uncons]

def Allowed : Op → Prop
  | .enter block => Code startAt block
  | .loop l => Code startAt l.head ∧ Code startAt l.body
  | .call _ _ _ block => Code startAt block
  | _ => True

theorem invoking {i : Nat} {lock : Bool} (all : All p) : Allowed (invoke p a i lock) := by
  unfold invoke
  split
  · trivial
  · split
    · trivial
    · rename_i f here
      split
      · exact all _ _ _ here (by assumption)
      · split <;> trivial

theorem planned (all : All p) (seen : ∀ code ∈ children x.kind, Code startAt code) :
    Allowed (plan p a x) := by
  have atoms : Allowed (atom a) := by unfold atom; split <;> trivial
  obtain ⟨kind,site,span⟩ := x
  cases kind <;> simp only [plan] <;> try (first | exact atoms | trivial)
  case Call dst callee args ghosts => cases callee; exact invoking all
  case WithLock => exact invoking all
  case If =>
    simp only [children,List.forall_mem_cons] at seen
    split
    · trivial
    · split
      · exact seen.1
      · exact seen.2.1
  case Switch =>
    simp only [children] at seen
    split
    · trivial
    · split
      · rename_i arm here
        exact seen _ (List.mem_map_of_mem (List.mem_of_getElem? here))
      · trivial
  case While =>
    simp only [children,List.forall_mem_cons] at seen
    exact ⟨seen.1,seen.2.1⟩
  all_goals split <;> (try split) <;> first | exact atoms | trivial

theorem acting {op : Op} {s : State} (stack : Stack c.live.stack) (other : Saved c)
    (can : Allowed op) : InvAt (act machine b c op).state s := by
  have prior : InvAt c s := ⟨fresh stack,other⟩
  cases op <;> simp only [act] <;> try exact prior
  case enter => exact ⟨fresh (cons.mpr ⟨can,stack⟩),other⟩
  case loop => exact ⟨fresh (cons.mpr ⟨can,stack⟩),other⟩
  case jump =>
    split
    · exact ⟨fresh (jump stack (by assumption)),other⟩
    · exact prior
  case call =>
    split
    · exact prior
    · exact ⟨fresh (opened can),List.forall_mem_cons.mpr ⟨stack,other⟩⟩
  case ret =>
    split
    · exact prior
    · rename_i caller more frames
      unfold Saved at other
      rw [frames] at other
      exact ⟨fresh (List.forall_mem_cons.mp other).1,(List.forall_mem_cons.mp other).2⟩

#print axioms scanned
#print axioms head
#print axioms planned
#print axioms acting
end Makoto.S1.Raw.Full.Calls.Partition
