import HostLoopAction
import HostLoopTiming
import HostLoopRank
import HostFlowSequence

/-! Loop phases on the actual control stack. Each running block carries
    its normal postcondition and a proof for the saved stack under that
    postcondition. An early return abandons the saved work. -/
namespace Makoto.S1.HostLive.StaticFlow.Repeat
open Schema Raw Full Goal Machine.VC Sequence
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

def supported (p : Schema.Program) (f : Func) : Block → Bool
  | [] => true
  | [⟨.Return _,_,_⟩] => true
  | ⟨.While head c _ dec body _,_,_⟩::rest =>
    Wrapper.diffMeasure f dec && stays c && supported p f head && supported p f body && supported p f rest
  | ⟨.If c yes no,_,_⟩::rest =>
    stays c && supported p f yes && supported p f no && supported p f rest
  | ⟨.Call (some d) (.Fn j) xs [],_,_⟩::rest =>
    Machine.marked p (.Call (some d) (.Fn j) xs []) && supported p f rest
  | ⟨k,_,_⟩::rest => localOp k && supported p f rest

variable [Meaning]

structure Cycle (p : Schema.Program) (f : Func) (args : List Full.Value) (l : Raw.Loop)
    (Top : Nat → Store → Prop) (R : Store → Prop) : Prop where
  header : supported p f l.head = true
  body : supported p f l.body = true
  quiet : stays l.cond = true
  start : ∀ m s, Top m s → Wrapper.Pending p f args l.head s (fun t =>
    Goal.stays l.cond = true ∧ ∀ v : Bool, Full.readOperand t l.cond = some (Full.bit v,t) →
    if v then Wrapper.Pending p f args l.body t (fun u => ∃ k, k < m ∧ Top k u) else R t)

inductive Active (p : Schema.Program) (f : Func) (args : List Full.Value) :
    Raw.Spine Window → Store → Nat → Prop
  | block {x : Window} {spine : Raw.Spine Window} {s : Store} {R : Store → Prop} {r : Nat}
      (ok : supported p f (machine.rest x) = true)
      (left : Wrapper.Pending p f args (machine.rest x) s R)
      (after : ∀ t, R t → Active p f args spine t r) :
      Active p f args (.block x :: spine) s (duration (machine.rest x) + r)
  | top {l : Raw.Loop} {first : Bool} {spine : Raw.Spine Window} {s : Store}
      {Top : Nat → Store → Prop} {R : Store → Prop} {m r : Nat}
      (rules : Cycle p f args l Top R) (holds : Top m s)
      (after : ∀ t, R t → Active p f args spine t r) :
      Active p f args (.loop l .top first :: spine) s (topCost l m + r)
  | guard {l : Raw.Loop} {spine : Raw.Spine Window} {s : Store}
      {Top : Nat → Store → Prop} {R : Store → Prop} {m r : Nat}
      (rules : Cycle p f args l Top R)
      (test : ∀ v : Bool, Full.readOperand s l.cond = some (Full.bit v,s) →
        if v then Wrapper.Pending p f args l.body s (fun u => ∃ k, k < m ∧ Top k u) else R s)
      (after : ∀ t, R t → Active p f args spine t r) :
      Active p f args (.loop l .head false :: spine) s (guardCost l m + r)
  | back {l : Raw.Loop} {spine : Raw.Spine Window} {s : Store} {k m r : Nat}
      (less : k < m) (again : Active p f args (.loop l .top false :: spine) s (topCost l k + r)) :
      Active p f args (.loop l .body false :: spine) s (m * roundCost l + r)

def running (p : Schema.Program) (f : Func) (i : Nat) (args : List Full.Value)
    (b : Raw.Budget) (input : Calls.Oracle) (high : Nat) : Continue Window :=
  fun c m _ => ∃ spine n s cost, c = ⟨⟨i,spine,false,false⟩,[],n⟩ ∧
    m = Calls.boot f i s b input ∧ n + cost < high ∧ Active p f args spine s cost

def source (args : List Full.Value) : Contract :=
  fun p f _ m _ v => Goal.Promises p f args m.live.store v

variable {p : Schema.Program} {f : Func} {args : List Full.Value} {spine : Raw.Spine Window}
  {i n high r : Nat} {x : Window} {s : Store} {b : Raw.Budget}
  {w : Effects.World} {obs : Machine.Obs} {input : Calls.Oracle}
  {site : Nat} {sp : Schema.Span} {slots : List Nat} {code : Block} {R : Store → Prop}

theorem enter {w : Effects.World}
    (ok : supported p f code = true)
    (left : Wrapper.Pending p f args code s R)
    (after : ∀ t, R t → Active p f args spine t r)
    (time : n + (duration code + r) < high) :
    running p f i args b input high (pos i (machine.start code) n spine) (Calls.boot f i s b input) w := by
  refine ⟨_,n,s,_,rfl,rfl,?_,Active.block (x := machine.start code) ?_ ?_ after⟩ <;>
    rw [machine.init] <;> assumption

private theorem call (selected : selection p slots = true) (idx : p.fns[i]? = some f)
    (agree : HostQuestions.Fixed.Agrees p obs)
    (inv : Inv slots.contains ⟨f,args⟩ p b (pos i x n spine) (Calls.boot f i s b input))
    {d j : Nat} {xs : List Arg}
    (rest : machine.rest x = ⟨.Call (some d) (.Fn j) xs [],site,sp⟩::code)
    (tag : Machine.marked p (.Call (some d) (.Fn j) xs []) = true)
    (length : n + (duration (machine.rest x) + r) < high) (tail : supported p f code = true)
    (stack : ∀ t, R t → Active p f args spine t r)
    (left : Wrapper.Pending p f args (machine.rest x) s R)
    (fresh : spent machine b (pos i x n spine) = false) (rs : Machine.Tape obs) :
    localGoal p b (source args p f) (running p f i args b input high) (pos i x n spine)
      (effectAt machine (Machine.engine obs) p f ⟨Calls.boot f i s b input,w,rs⟩
        (pos i x n spine).live.stack) := by
  obtain ⟨next,found,after⟩ := unroll rest
  obtain ⟨g,a,pass⟩ := Sequence.checked selected inv found tag fresh w rs
  obtain ⟨slot,prepared,_⟩ := Machine.checked pass
  change p.fns[i]? = some g at slot
  rw [idx] at slot
  cases slot
  obtain ⟨out,u,done⟩ := Machine.admitted pass rs w
  have complete := (exactStep prepared).mp ⟨_,done⟩
  rw [rest] at length left
  have model := hostTail left prepared (fun _ => agree) complete
  have ctrl : Raw.step machine p b {} (pos i x n spine) =
      ⟨.next,.running,pos i next (n+1) spine⟩ :=
    Machine.hostControl (stack := spine) rfl found pass (time found fresh)
  simp only [show (pos i x n spine).live.stack = .block x :: spine from rfl,effectAt,found]
  change localGoal _ _ _ _ _ (Machine.perform p ⟨Calls.boot f i s b input,w,rs⟩ (.Call (some d) (.Fn j) xs []))
  rw [Machine.host pass done]
  simp only [localGoal,ctrl]
  refine ⟨_,n+1,out,_,rfl,rfl,?_,Active.block (x := next) ?_ ?_ stack⟩
  · rw [after]
    have bound := durationTail (a := ⟨.Call (some d) (.Fn j) xs [],site,sp⟩) (xs := code)
    omega
  · rw [after]; exact tail
  · rw [after]; exact model

private theorem ret (selected : selection p slots = true) (idx : p.fns[i]? = some f)
    (inv : Inv slots.contains ⟨f,args⟩ p b (pos i x n spine) (Calls.boot f i s b input))
    {arg : Option Schema.Operand} (rest : machine.rest x = [⟨.Return arg,site,sp⟩])
    (left : Wrapper.Pending p f args (machine.rest x) s R)
    (fresh : spent machine b (pos i x n spine) = false) (rs : Machine.Tape obs) :
    localGoal p b (source args p f) (running p f i args b input high) (pos i x n spine)
      (effectAt machine (Machine.engine obs) p f ⟨Calls.boot f i s b input,w,rs⟩
        (pos i x n spine).live.stack) := by
  obtain ⟨next,found,_⟩ := unroll rest
  rw [rest] at left
  simp only [show (pos i x n spine).live.stack = .block x :: spine from rfl,effectAt,found]
  change localGoal _ _ _ _ _ (Machine.ordinary _ (Calls.perform _ _ _))
  rcases returnAction (s := s) (b := b) (input := input) (o := arg) idx with bad | ⟨v,t,read,run⟩
  · rw [bad]
    exact fun named => named.1 rfl
  have valid := Wrapper.finishAny left.suffix (keptOnReturn selected idx inv found run fresh) read
  rw [run]
  exact valid

private theorem arm (idx : p.fns[i]? = some f)
    {cond : Schema.Operand} {yes no : Block}
    (rest : machine.rest x = ⟨.If cond yes no,site,sp⟩::code) (quiet : Goal.stays cond = true)
    (one : supported p f yes = true) (two : supported p f no = true)
    (tail : supported p f code = true) (stack : ∀ t, R t → Active p f args spine t r)
    (length : n + (duration (machine.rest x) + r) < high)
    (left : Wrapper.Pending p f args (machine.rest x) s R)
    (fresh : spent machine b (pos i x n spine) = false) (rs : Machine.Tape obs) :
    localGoal p b (source args p f) (running p f i args b input high) (pos i x n spine)
      (effectAt machine (Machine.engine obs) p f ⟨Calls.boot f i s b input,w,rs⟩
        (pos i x n spine).live.stack) := by
  obtain ⟨next,found,after⟩ := unroll rest
  rw [rest] at length left
  simp only [show (pos i x n spine).live.stack = .block x :: spine from rfl,effectAt,found,
    Machine.engine]
  rcases branchAction (yes := yes) (no := no) idx quiet s b input w rs with bad | ⟨v,read,run⟩
  · rw [bad]
    exact fun named => named.1 rfl
  rw [run]
  let taken := if v then yes else no
  have enough : ¬ n+1 > b.steps := by have := time found fresh; omega
  have ctrl : (Raw.step machine p b {condition := v} (pos i x n spine)).state =
      pos i (machine.start taken) (n+1) (.block next :: spine) := by
    simp [pos,Raw.step,Raw.dispatch,found,Raw.fetch,Raw.locking,enough,Raw.plan,
      Raw.act,Raw.moving,Raw.Config.set,taken]
  simp only [localGoal,ctrl]
  have elapsed := durationIf (c := cond) (yes := yes) (no := no) (xs := code)
    (site := site) (sp := sp) v
  apply enter (r := duration code + r) _ (Wrapper.armJoin left read)
  · intro t resume
    have live := Active.block (x := next) (by rw [after]; exact tail)
      (by rw [after]; exact resume) stack
    rw [after] at live
    exact live
  · omega
  · split <;> assumption

private theorem beginLoop {head body : Block} {cond : Schema.Operand} {invs : List Clause}
    {dec : List Spec} {hint : Bool}
    (idx : p.fns[i]? = some f) (finite : f.mayDiverge = false)
    (rest : machine.rest x = ⟨.While head cond invs dec body hint,site,sp⟩::code)
    (bounded : Wrapper.diffMeasure f dec = true) (quiet : Goal.stays cond = true)
    (one : supported p f head = true) (two : supported p f body = true)
    (tail : supported p f code = true) (stack : ∀ t, R t → Active p f args spine t r)
    (length : n + (duration (machine.rest x) + r) < high)
    (left : Wrapper.Pending p f args (machine.rest x) s R)
    (fresh : spent machine b (pos i x n spine) = false) (rs : Machine.Tape obs) :
    localGoal p b (source args p f) (running p f i args b input high) (pos i x n spine)
      (effectAt machine (Machine.engine obs) p f ⟨Calls.boot f i s b input,w,rs⟩
        (pos i x n spine).live.stack) := by
  obtain ⟨next,found,after⟩ := unroll rest
  rw [rest] at left length
  obtain ⟨Top,holds,step⟩ := Wrapper.loopRank left finite bounded
  let l : Raw.Loop := ⟨site,head,cond,invs,dec,body⟩
  have rules : Cycle p f args l Top (fun t => Wrapper.Pending p f args code t R) :=
    ⟨one,two,quiet,step⟩
  apply loopEnter idx found fresh rs
  refine ⟨_,n+1,s,_,rfl,rfl,?_,Active.top (r := duration code + r) rules holds ?_⟩
  · rw [← durationLoop] at length
    omega
  · intro t sub
    have ok := Active.block (x := next) (by rw [after]; exact tail)
      (by rw [after]; exact sub) stack
    rw [after] at ok
    exact ok

theorem atBlock (selected : selection p slots = true) (idx : p.fns[i]? = some f)
    (finite : f.mayDiverge = false) (agree : HostQuestions.Fixed.Agrees p obs)
    (inv : Inv slots.contains ⟨f,args⟩ p b (pos i x n spine) (Calls.boot f i s b input))
    (test : supported p f (machine.rest x) = true)
    (left : Wrapper.Pending p f args (machine.rest x) s R)
    (stack : ∀ t, R t → Active p f args spine t r)
    (length : n + (duration (machine.rest x) + r) < high)
    (fresh : spent machine b (pos i x n spine) = false) (rs : Machine.Tape obs) :
    localGoal p b (source args p f) (running p f i args b input high) (pos i x n spine)
      (effectAt machine (Machine.engine obs) p f ⟨Calls.boot f i s b input,w,rs⟩
        (pos i x n spine).live.stack) := by
  generalize rest : machine.rest x = pending at test
  unfold supported at test
  split at test
  · rw [rest] at left length
    rw [duration] at length
    apply popWindow rest rs
    exact ⟨_,n,s,r,rfl,rfl,by omega,stack s left.leave⟩
  · exact ret selected idx inv rest left fresh rs
  · simp only [Bool.and_eq_true] at test
    exact beginLoop idx finite rest test.1.1.1.1 test.1.1.1.2 test.1.1.2 test.1.2 test.2
      stack length left fresh rs
  · simp only [Bool.and_eq_true] at test
    exact arm idx rest test.1.1.1 test.1.1.2 test.1.2 test.2 stack length left fresh rs
  · obtain ⟨tag,tail⟩ := Bool.and_eq_true_iff.mp test
    exact call selected idx agree inv rest tag length tail stack left fresh rs
  · obtain ⟨kind,tail⟩ := Bool.and_eq_true_iff.mp test
    apply ordinaryStep selected idx inv rest kind left fresh rs
    intro y t after next
    refine ⟨_,n+1,t,_,rfl,rfl,?_,Active.block (x := y) ?_ ?_ stack⟩
    · rw [after]
      rw [rest] at length
      exact Nat.lt_of_le_of_lt (by
        rw [Nat.add_assoc,← Nat.add_assoc 1]
        exact Nat.add_le_add_left (Nat.add_le_add_right durationTail _) _) length
    · rw [after]; exact tail
    · rw [after]; exact next

theorem checks (selected : selection p slots = true) (idx : p.fns[i]? = some f)
    (finite : f.mayDiverge = false) (agree : HostQuestions.Fixed.Agrees p obs)
    (ok : supported p f code = true)
    (initial : ∀ s, Calls.prepare p f args = some s → Wrapper.Pending p f args code s (fun _ => False))
    (limit : Bool) :
    Checks slots p i f code args input obs w b limit (duration code + 1) (source args) := by
  refine ⟨running p f i args b input (duration code + 1),?_,?_,?_⟩
  · intro s prep
    exact enter (r := 0) ok (initial s prep) (by simp) (by omega)
  · rintro _ _ _ _ _ ⟨spine,n,s,cost,rfl,_,time,_⟩
    exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) time
  · rintro c m world inv ⟨spine,n,s,cost,rfl,rfl,time,live⟩ fresh rs
    cases live with
    | block test left stack =>
      exact atBlock selected idx finite agree inv test left stack time fresh rs
    | @top l first spine s Top Test rank r rules holds stack =>
      apply loopTop fresh rs
      apply enter (w := world) (r := guardCost l rank + r) rules.header (rules.start rank s holds)
      · exact fun t checked => Active.guard rules checked.2 stack
      · rw [← topCost_eq] at time
        omega
    | @guard l spine s Top R rank r rules test stack =>
      apply loopGuard rules.quiet rs
      intro v read
      specialize test v read
      cases v
      · exact ⟨_,n,s,r,rfl,rfl,by omega,stack s test⟩
      · apply enter (w := world) (r := rank * roundCost l + r) rules.body test
        · rintro u ⟨k,less,prepared⟩
          exact Active.back less (Active.top rules prepared stack)
        · rw [← guardCost_eq] at time
          omega
    | @back l spine s k rank r less next =>
      have bound := backCost (l := l) less
      exact loopBack rs ⟨_,n,s,_,rfl,rfl,by omega,next⟩

#print axioms checks
end Makoto.S1.HostLive.StaticFlow.Repeat
