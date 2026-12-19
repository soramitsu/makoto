import DynamicFootprint

/-! Trace successful observations of the S1 control semantics with a fresh
loan list at every reached call. Nested traces are local to the activation
in which their addresses make sense. Only the write-backs and result of
a call affect the caller's footprint. -/
namespace Makoto.S1.Loans.Dynamic

abbrev State := Option Frame
abbrev Block := Code State Value
abbrev Table := Program State Value

structure Dispatch (id : Nat) where
  choose : Frame → Loans.Site
  target : ∀ s, (choose s).id = id

variable {id : Nat} {s t u entry out : Frame} {x y : Flow Value} {v : Value}
  {g h : Prop} {c b : Block} {p : Table}

def Dispatch.enter (d : Dispatch id) : State → State
  | none => none
  | some f => (d.choose f).enter (some f)

def Dispatch.resume (d : Dispatch id) : State → State → Value → State
  | none,_,_ => none
  | some f,w,z => (d.choose f).resume (some f) w z

def Dispatch.call (d : Dispatch id) : Block := .call id d.enter d.resume

/-- A primitive may fault or fail, but cannot turn a failed entry or
write-back into a present frame. Call sites may inspect the actual caller. -/
def Sited : Block → Prop
  | .act op => ∀ t, ¬ op.run none (.ok (some t))
  | .seq a b | .branch _ a b => Sited a ∧ Sited b
  | .loop _ _ round => Sited round
  | .call i start finish => ∃ d : Dispatch i, start = d.enter ∧ finish = d.resume
  | _ => True

theorem sited_site (site : Loans.Site) : Sited site.code := by
  let d : Dispatch site.id := ⟨fun _ => site,fun _ => rfl⟩
  refine ⟨?_,⟨⟨d,?_,?_⟩,?_⟩⟩
  · intro f ok
    contradiction
  · funext state
    cases state <;> rfl
  · funext state final value
    cases state <;> cases final <;> rfl
  · intro f ok
    contradiction

inductive Event where
  | localStep (before after : Frame)
  | call (before : Frame) (site : Loans.Site) (nested : List Event)

def Event.free (a : Address) : Event → Prop
  | .localStep before after => after a.root = before a.root
  | .call before site _ => site.dst ≠ some a.root ∧ a.free before site.loans

def Free (a : Address) (events : List Event) := ∀ e ∈ events, Event.free a e

/-- Retain the actual branch tests, jumps, assertions and loop invariant
observations. A recursive call carries the whole child derivation. -/
inductive Trail (p : Table) : Block → Frame → Frame → Flow Value → Prop → List Event → Prop where
  | skip {s : Frame} : Trail p .skip s s .next True []
  | act {s t : Frame} {op : Op State} (ok : op.run (some s) (.ok (some t))) :
      Trail p (.act op) s t .next True [.localStep s t]
  | check {s : Frame} {a : State → Prop} : Trail p (.check a) s s .next (a (some s)) []
  | ret {s : Frame} {z : State → Value} : Trail p (.ret z) s s (.ret (z (some s))) True []
  | brk {s : Frame} {k : Nat} : Trail p (.brk k) s s (.brk k) True []
  | cont {s : Frame} {k : Nat} : Trail p (.cont k) s s (.cont k) True []
  | seq {s t u : Frame} {c b : Block} {x : Flow Value} {g h : Prop}
      {es fs : List Event} (first : Trail p c s t .next g es) (rest : Trail p b t u x h fs) :
      Trail p (.seq c b) s u x (g ∧ h) (es ++ fs)
  | stop {s t : Frame} {c b : Block} {x : Flow Value} {g : Prop}
      {es : List Event} (first : Trail p c s t x g es) (stop : x ≠ .next) :
      Trail p (.seq c b) s t x g es
  | yes {s t : Frame} {c b : Block} {x : Flow Value} {g : Prop}
      {es : List Event} {test : State → Bool} (cond : test (some s) = true)
      (arm : Trail p c s t x g es) : Trail p (.branch test c b) s t x g es
  | no {s t : Frame} {c b : Block} {x : Flow Value} {g : Prop}
      {es : List Event} {test : State → Bool} (cond : test (some s) = false)
      (arm : Trail p b s t x g es) : Trail p (.branch test c b) s t x g es
  | again {s t u : Frame} {c : Block} {x y : Flow Value} {g h : Prop}
      {es fs : List Event} {inv : State → Prop} {ord : Order State}
      (round : Trail p c s t x g es) (nextRound : back x = true)
      (rest : Trail p (.loop inv ord c) t u y h fs) :
      Trail p (.loop inv ord c) s u y (inv (some s) ∧ g ∧ h) (es ++ fs)
  | leave {s t : Frame} {c : Block} {x : Flow Value} {g : Prop}
      {es : List Event} {inv : State → Prop} {ord : Order State}
      (round : Trail p c s t x g es) (stop : back x = false) :
      Trail p (.loop inv ord c) s t (unwind x) (inv (some s) ∧ g) es
  | call {s t entry out : Frame} {id : Nat} {v : Value} {g : Prop}
      {es : List Event} {d : Dispatch id}
      (start : (d.choose s).enter (some s) = some entry)
      (child : Trail p (p.lookup id).body entry out (.ret v) g es)
      (finish : (d.choose s).resume (some s) (some out) v = some t) :
      Trail p d.call s t .next g [.call s (d.choose s) es]

variable {es fs : List Event} {a : Address}

theorem Trail.run (walk : Trail p c s t x g es) : Run p c (some s) (some t) x g := by
  induction walk with
  | skip => exact .skip
  | act ok => exact .act ok
  | check => exact .check
  | ret => exact .ret
  | brk => exact .brk
  | cont => exact .cont
  | seq _ _ first rest => exact .seq first rest
  | stop _ endNow first => exact .stop first endNow
  | yes cond _ r => exact .yes cond r
  | no cond _ r => exact .no cond r
  | again _ backEdge _ one more => exact .repeatRound one backEdge more
  | leave _ exit one => exact .leave one exit
  | @call _ _ _ _ _ _ _ _ d start _ finish run =>
    rw [← finish]
    apply Run.call (enter := d.enter) (resume := d.resume)
    rw [Dispatch.enter,start]
    exact run

theorem Free.split (h : Free a (es ++ fs)) : Free a es ∧ Free a fs :=
  ⟨fun e m => h e (List.mem_append_left _ m),fun e m => h e (List.mem_append_right _ m)⟩

theorem Trail.preserves (walk : Trail p c s t x g es) (off : Free a es) : a.get t = a.get s := by
  induction walk with
  | skip | check | ret | brk | cont => rfl
  | act =>
    rw [Address.get,Address.get,show _ = _ from off _ List.mem_cons_self]
  | seq _ _ one more | again _ _ _ one more =>
    exact (more off.split.2).trans (one off.split.1)
  | stop _ _ one | yes _ _ one | no _ _ one | leave _ _ one => exact one off
  | call start _ finish _ =>
    have free := off _ List.mem_cons_self
    exact resume_preserves start finish free.1 free.2

def Normal : Flow Value → Prop
  | .fault _ | .cut => False
  | _ => True

private theorem traced {before after : State} (all : ∀ i, Sited (p.lookup i).body)
    (run : Run p c before after x g) (sites : Sited c) (good : Normal x) (final : after = some t) :
    ∃ f events, before = some f ∧ Trail p c f t x g events := by
  induction run generalizing t with
  | cut | error | abort => contradiction
  | skip => cases final; exact ⟨_,_,rfl,.skip⟩
  | check => cases final; exact ⟨_,_,rfl,.check⟩
  | ret => cases final; exact ⟨_,_,rfl,.ret⟩
  | brk => cases final; exact ⟨_,_,rfl,.brk⟩
  | cont => cases final; exact ⟨_,_,rfl,.cont⟩
  | @act state _ op step =>
    cases final
    cases state with
    | none => exact False.elim (sites _ step)
    | some => exact ⟨_,_,rfl,.act step⟩
  | seq _ _ left right =>
    obtain ⟨mid,_,eq,second⟩ := right sites.2 good final
    obtain ⟨f,_,eq',first⟩ := left sites.1 trivial eq
    exact ⟨f,_,eq',.seq first second⟩
  | stop _ cut first =>
    obtain ⟨f,_,eq,walk⟩ := first sites.1 good final
    exact ⟨f,_,eq,.stop walk cut⟩
  | yes cond _ arm =>
    obtain ⟨f,_,eq,walk⟩ := arm sites.1 good final
    exact ⟨f,_,eq,.yes (eq ▸ cond) walk⟩
  | no cond _ arm =>
    obtain ⟨f,_,eq,walk⟩ := arm sites.2 good final
    exact ⟨f,_,eq,.no (eq ▸ cond) walk⟩
  | @repeatRound _ _ _ _ f _ _ _ _ _ _ again _ round rest =>
    obtain ⟨mid,_,eq,more⟩ := rest sites good final
    have ok : Normal f := by cases f <;> first | trivial | contradiction
    obtain ⟨before,_,eq',first⟩ := round sites ok eq
    cases eq'
    exact ⟨before,_,rfl,.again first again more⟩
  | @leave _ _ _ f _ _ _ _ stop one =>
    have ok : Normal f := by cases f <;> first | trivial | exact good
    obtain ⟨before,_,eq,first⟩ := one sites ok final
    cases eq
    exact ⟨before,_,rfl,.leave first stop⟩
  | @call before after _ i enter resume val _ child =>
    obtain ⟨d,rfl,rfl⟩ := sites
    cases before with
    | none => contradiction
    | some f =>
      cases after with
      | none => contradiction
      | some output =>
        obtain ⟨input,_,start,nested⟩ := child (all i) trivial rfl
        exact ⟨f,_,rfl,.call (d := d) start nested final⟩
  | @propagate _ _ f _ _ _ _ _ _ _ => cases f <;> contradiction

theorem run_iff (all : ∀ i, Sited (p.lookup i).body) (sites : Sited c) (good : Normal x) :
    Run p c (some s) (some t) x g ↔ ∃ events, Trail p c s t x g events := by
  constructor
  · intro run
    obtain ⟨_,events,eq,walk⟩ := traced all run sites good rfl
    cases eq
    exact ⟨events,walk⟩
  · rintro ⟨events,walk⟩
    exact walk.run

theorem run_frame (all : ∀ i, Sited (p.lookup i).body) (sites : Sited c) (good : Normal x)
    (run : Run p c (some s) (some t) x g) :
    ∃ events, Trail p c s t x g events ∧ ∀ addr, Free addr events → addr.get t = addr.get s := by
  obtain ⟨events,walk⟩ := (run_iff all sites good).mp run
  exact ⟨events,walk,fun _ free => walk.preserves free⟩

namespace Example

/-! The same call site selects two sibling fields on the first round,
then a different pair on the second. The callee recursively lends the
two boxed contents to itself. A continue and a break close the rounds. -/

private def zero : Frame := fun _ => none
private def word (n : Nat) := Value.num .u32 n
private def record (a b c : Nat) : Value :=
  .box (.record 2 [.box (word a),.box (word b),.box (word c),.box (word 4)])
private def start := setSlot zero 0 (some (record 1 2 3))
private def done (f : State) := (f.bind fun m => m 1).isSome

private def leaf (i : Nat) : Address := ⟨0,[0,i,0]⟩
private def two (k : Nat) := [field 0 0 k [.deref],field 0 1 (k+1) [.deref]]
private def pick : Dispatch 0 :=
  ⟨fun s => ⟨0,fun _ => zero,two (if done (some s) then 1 else 0),
    if done (some s) then none else some 1,⟨1,2,"loan",1⟩⟩,fun _ => rfl⟩

private def recur : Dispatch 0 :=
  ⟨fun _ => ⟨0,fun _ => zero,[projected 0 0 [.deref],projected 1 1 [.deref]],none,
    ⟨0,0,"loan",1⟩⟩,fun _ => rfl⟩

private def boxed (f : State) :=
  match f.bind (fun m => m 0) with | some (.box _) => true | _ => false
private def writeBoth (s : Frame) :=
  setSlot (setSlot s 0 (some (word 8))) 1 (some (word 9))

private def body : Block :=
  .seq (.branch boxed recur.call (.act (.checked fun s => .ok (s.map writeBoth))))
    (.ret fun _ => .unit)

private def table : Table :=
  ⟨fun _ => ⟨body,fun _ => True,fun _ _ _ => True,false⟩,measureOrder fun _ => 0⟩

private def loop : Block :=
  .loop (fun _ => True) (measureOrder fun _ => 0)
    (.branch done (.seq pick.call (.brk 0)) (.seq pick.call (.cont 0)))

private def enter (d : Dispatch 0) (s : Frame) := (d.enter (some s)).getD zero
private def resume (d : Dispatch 0) (s o : Frame) :=
  (d.resume (some s) (some o) .unit).getD zero

private def inner (s : Frame) :=
  resume recur (enter pick s) (writeBoth (enter recur (enter pick s)))

private def round (s : Frame) := resume pick s (inner s)

private def event (s : Frame) : Event :=
  let f := enter pick s
  let child := enter recur f
  .call s (pick.choose s) [.call f (recur.choose f) [.localStep child (writeBoth child)]]

private def pass (s : Frame) :=
  Trail table pick.call s (round s) .next ((True ∧ True) ∧ True) [event s]

private theorem first : pass start := by
  exact .call (d := pick) (entry := enter pick start) (out := inner start) (v := .unit)
    rfl (.seq (.yes rfl (.call (d := recur) (entry := enter recur (enter pick start))
      (out := writeBoth (enter recur (enter pick start))) (v := .unit)
      rfl (.seq (.no rfl (.act rfl)) .ret) rfl)) .ret) rfl

private theorem second : pass (round start) := by
  exact .call (d := pick) (entry := enter pick (round start)) (out := inner (round start))
    (v := .unit) rfl (.seq (.yes rfl (.call (d := recur)
      (entry := enter recur (enter pick (round start)))
      (out := writeBoth (enter recur (enter pick (round start)))) (v := .unit)
      rfl (.seq (.no rfl (.act rfl)) .ret) rfl)) .ret) rfl

private def whole := [event start,event (round start)]

theorem growing :
    Sited loop ∧ (∀ i, Sited (table.lookup i).body) ∧
    (∃ g, Trail table loop start (round (round start)) .next g whole ∧
      Run table loop (some start) (some (round (round start))) .next g ∧ g) ∧
    Free (leaf 2) [event start] ∧ ¬Free (leaf 2) whole ∧
    Free (leaf 3) whole ∧
    (leaf 3).get (round (round start)) = (leaf 3).get start ∧
    round (round start) 0 = some (record 8 8 9) := by
  have walk : Trail table loop start (round (round start)) .next
      (True ∧ (((True ∧ True) ∧ True) ∧ True) ∧
        True ∧ (((True ∧ True) ∧ True) ∧ True)) whole :=
    .again (.no rfl (.seq first .cont)) rfl (.leave (x := .brk 0) (.yes rfl (.seq second .brk)) rfl)
  have keep : Free (leaf 3) whole := by
    simp [whole,Free,event,Event.free,leaf,pick,two,field,projected,Address.free,Address.clear,
      Outside,show done (some start) = false by rfl,show done (some (round start)) = true by rfl]
  have picker : Sited pick.call := ⟨pick,rfl,rfl⟩
  have valid : Sited loop := ⟨⟨picker,trivial⟩,⟨picker,trivial⟩⟩
  have all : ∀ i, Sited (table.lookup i).body := by
    intro i
    refine ⟨⟨⟨recur,rfl,rfl⟩,?_⟩,trivial⟩
    intro f h
    change (Except.ok none : Except Fault State) = .ok (some f) at h
    cases h
  refine ⟨valid,all,⟨_,walk,walk.run,by simp⟩,?_,?_,keep,walk.preserves keep,rfl⟩
  all_goals simp [whole,Free,event,Event.free,leaf,pick,two,field,projected,Address.free,
    Address.clear,Outside,show done (some start) = false by rfl,
    show done (some (round start)) = true by rfl]

end Example

end Makoto.S1.Loans.Dynamic
