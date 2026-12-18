import Generator
import Tasks

/- A scheduler dispatch executes one control transition, never a whole
recursive call or loop. Only the primitive adapter can issue requests.
Its obligations cover the entire range of admissible replies. -/
namespace Makoto.S1.Stacks

open Tasks
variable {S V : Type}

inductive Kont (S V : Type) where
  | root
  | rest (tail : Code S V) (parent : Kont S V)
  | loop (inv : S → Prop) (order : Order S) (body : Code S V) (parent : Kont S V)
  | call (caller : S) (resume : S → S → V → S) (parent : Kont S V)

inductive Stack (S V : Type) where
  | go (s : S) (c : Code S V) (k : Kont S V)
  | pop (s : S) (flow : Flow V) (k : Kont S V)

def start (p : Program S V) (id : Nat) (s : S) : Stack S V :=
  .go s (p.lookup id).body .root

def workerResult (p : Program S V) (id : Nat) (v : V) :=
  ∃ s t, (p.lookup id).pre s ∧ (p.lookup id).post s t v

def inputResult (p : Program S V) (id : Nat) (s : S) (v : V) :=
  ∃ t, (p.lookup id).post s t v

/-- Reserve tag zero for the entry task. Even a worker calling that same
function has its own input and cannot weaken the entry postcondition. -/
def result (p : Program S V) (root : V → Prop) : Tag → V → Prop
  | 0 => root
  | j+1 => workerResult p j

structure Driver (S V : Type) where
  issue : Op S → S → Action S V Fault
  cell : Tag → V → Prop
  wrap : Tag → V → V → V
  -- The declared result type and its refinement are all a join may use.
  worker : Tag → V → Prop

abbrev Request (S V : Type) := Action (Stack S V) V Fault

def resume (k : Kont S V) (s : S) : Stack S V := .pop s .next k

def under (k : Kont S V) (l : Lock S V Fault) : Lock (Stack S V) V Fault :=
  ⟨l.body,l.requires,l.ensures,resume k ∘ l.resume⟩

def atomic (k : Kont S V) : Atomic S V → Atomic (Stack S V) V
  | .load f => .load (resume k ∘ f)
  | .store v s => .store v (resume k s)
  | .swap v f => .swap v (resume k ∘ f)
  | .compareExchange e v f => .compareExchange e v (resume k ∘ f)
  | .fetchAddWrap v f => .fetchAddWrap v (resume k ∘ f)

def request (p : Program S V) (k : Kont S V) : Action S V Fault → Request S V
  | .next s => .next (resume k s)
  | .host reply f => .host reply (resume k ∘ f)
  | .fault id => .fault id
  | .ret _ => .fault ⟨0,0,"primitive-return",1⟩
  | .spawn id s f => .spawn (id+1) (start p id s) (resume k ∘ f)
  | .join j tag f => .join j (tag+1) (resume k ∘ f)
  | .newCell c f => .newCell c (resume k ∘ f)
  | .intoInner j kind tag f => .intoInner j kind tag (resume k ∘ f)
  | .withLock j tag l => .withLock j tag (under k l)
  | .atomic j tag a => .atomic j tag (atomic k a)

def dispatch (p : Program S V) (d : Driver S V) : Stack S V → Request S V
  | .go s .skip k | .go s (.check _) k => .next (.pop s .next k)
  | .go s (.act op) k => request p k (d.issue op s)
  | .go _ (.abort f) _ => .fault f
  | .go s (.ret v) k => .next (.pop s (.ret (v s)) k)
  | .go s (.brk n) k => .next (.pop s (.brk n) k)
  | .go s (.cont n) k => .next (.pop s (.cont n) k)
  | .go s (.seq a b) k => .next (.go s a (.rest b k))
  | .go s (.branch test a b) k => .next (.go s (if test s then a else b) k)
  | .go s (.loop inv ord a) k => .next (.go s a (.loop inv ord a k))
  | .go s (.call id enter write) k =>
    .next (.go (enter s) (p.lookup id).body (.call s write k))
  | .pop _ (.ret v) .root => .ret v
  | .pop s x (.rest b k) =>
    match x with
    | .next => .next (.go s b k)
    | other => .next (.pop s other k)
  | .pop s x (.loop inv ord a k) =>
    if back x then .next (.go s (.loop inv ord a) k)
    else .next (.pop s (unwind x) k)
  | .pop t (.ret v) (.call s write k) => .next (.pop (write s t v) .next k)
  | .pop _ _ _ => .fault ⟨0,0,"missing-return",0⟩

def machine (p : Program S V) (d : Driver S V) : Machine (Stack S V) V Fault :=
  ⟨dispatch p d,d.wrap⟩

/-- A suspended continuation has to work for every state a valid child
can return. Saved caller inputs used by postconditions remain immutable. -/
def ready (p : Program S V) (target : V → Prop) : Kont S V → Post S V
  | .root, _, .ret v => target v
  | .rest b k, t, x =>
    match x with
    | .next => ∃ caller q, wp p caller b q t ∧ ∀ u y, q u y → ready p target k u y
    | other => ready p target k t other
  | .loop inv ord a k, t, x =>
    if back x then
      ∃ caller q, wp p caller (.loop inv ord a) q t ∧ ∀ u y, q u y → ready p target k u y
    else ready p target k t (unwind x)
  | .call s write k, t, .ret v => ready p target k (write s t v) .next
  | _, _, _ => False

def frame (p : Program S V) (target : V → Prop) : Stack S V → Prop
  | .go s c k => ∃ caller q, wp p caller c q s ∧ ∀ t x, q t x → ready p target k t x
  | .pop s x k => ready p target k s x

def spec (p : Program S V) (d : Driver S V) (root : V → Prop) : Spec (Stack S V) V :=
  ⟨fun t => frame p (result p root t),result p root,d.cell⟩

/-- A primitive's adapter must refine its operational relation on all
allowed inputs. In particular, a spawn must start at an admitted input,
and refusing to allocate is a real outcome of the parent instruction. -/
def allowed (p : Program S V) (d : Driver S V) (op : Op S) (s : S) :
    Action S V Fault → Prop :=
  let ok := fun t => op.run s (.ok t)
  let localSpec : Spec S V := ⟨fun _ => ok,workerResult p,d.cell⟩
  fun a => match a with
  | .next t => ok t
  | .host reply f => (∃ v, reply v) ∧ ∀ v, reply v → ok (f v)
  | .fault _ | .ret _ => False
  | .spawn id t f => (p.lookup id).pre t ∧ ok (f none) ∧ ∀ i, ok (f (some i))
  | .join _ tag f => ∀ v, d.worker tag v → ok (f v)
  | .newCell c f => d.cell c.tag c.value ∧ ∀ j, ok (f j)
  | .intoInner _ _ tag f => ∀ v, d.cell tag v → ok (f v)
  | .withLock _ tag l => Lock.Goals localSpec 0 tag l
  | .atomic _ tag a => a.goals localSpec 0 tag (d.wrap tag)

structure Compatible (p : Program S V) (d : Driver S V) : Prop where
  results : ∀ id v, workerResult p id v → d.worker id v
  issue : ∀ op s, op.domain s → allowed p d op s (d.issue op s)

variable {p : Program S V} {d : Driver S V} {id : Nat} {s : S}

theorem start_ready (all : S1.AllGoals p) (pre : (p.lookup id).pre s)
    {target : V → Prop} (close : ∀ t v, (p.lookup id).post s t v → target v) :
    frame p target (start p id s) := by
  refine ⟨_,_,all id s pre,?_⟩
  intro t x post
  cases x <;> try contradiction
  exact close _ _ post

private theorem request_ready {root : V → Prop} (all : S1.AllGoals p) (adapter : Compatible p d)
    (op : Op S) (a : Action S V Fault)
    (tag : Tag) (k : Kont S V) (h : allowed p d op s a)
    (after : ∀ t, op.run s (.ok t) → ready p (result p root tag) k t .next) :
    (request p k a).goals (machine p d) (spec p d root) tag := by
  cases a with
  | next => exact after _ h
  | fault | ret => contradiction
  | host => exact fun v hv => after _ (h.2 v hv)
  | join => exact fun v hv => after _ (h v (adapter.results _ v hv))
  | intoInner => exact fun v hv => after _ (h v hv)
  | spawn => exact ⟨start_ready all h.1 (fun t _ post => ⟨_,t,h.1,post⟩),after _ h.2.1,fun j => after _ (h.2.2 j)⟩
  | newCell => exact ⟨h.1,fun j => after _ (h.2 j)⟩
  | withLock =>
    exact ⟨h.pre,h.progress,h.callee,fun x hx pre y v hy post =>
      after _ (h.post x hx pre y v hy post)⟩
  | atomic _ _ a =>
    cases a with
    | load => exact fun old inv => after _ (h old inv)
    | store => exact ⟨h.1,after _ h.2⟩
    | swap => exact ⟨h.1,fun old inv => after _ (h.2 old inv)⟩
    | compareExchange | fetchAddWrap =>
      exact ⟨h.1,h.2.1,fun old inv => after _ (h.2.2 old inv)⟩

theorem scheduler_goals (root : V → Prop) (goals : Forward.AllGoals p) (adapter : Compatible p d) :
    Tasks.AllGoals (machine p d) (spec p d root) := by
  have all := (Forward.exact p).mp goals
  intro tag q valid
  change (dispatch p d q).goals (machine p d) (spec p d root) tag
  cases q with
  | pop t x k =>
    change ready p (result p root tag) k t x at valid
    cases k with
    | root | rest | call => cases x <;> first | contradiction | exact valid
    | loop inv ord a k =>
      rw [dispatch]
      rw [ready] at valid
      split
      · rename_i h
        rw [if_pos h] at valid
        exact valid
      · rename_i h
        rw [if_neg h] at valid
        exact valid
  | go s c k =>
    obtain ⟨caller,q,w,after⟩ := valid
    cases c with
    | skip | ret | brk | cont => exact after _ _ w
    | abort => contradiction
    | check => exact after _ _ w.2
    | act op =>
      apply request_ready all adapter op _ _ _ (adapter.issue op s w.1)
      intro t step
      obtain ⟨u,eq,h⟩ := (op.valid s w.1).2 _ step
      cases eq
      exact after _ _ (w.2 _ h)
    | seq a b =>
      rw [wp] at w
      refine ⟨caller,_,w,?_⟩
      intro t x post
      cases x <;> first | exact after _ _ post | exact ⟨caller,q,post,after⟩
    | branch test a b =>
      rw [dispatch]
      split
      · exact ⟨caller,q,w.1 (by assumption),after⟩
      · exact ⟨caller,q,w.2 (by simp_all),after⟩
    | loop inv ord a =>
      refine ⟨caller,_,w.2 s w.1,?_⟩
      intro t x post
      rw [ready]
      rw [loopPost] at post
      split
      · rename_i h
        rw [if_pos h] at post
        exact ⟨caller,q,⟨post.1,w.2⟩,after⟩
      · rename_i h
        rw [if_neg h] at post
        exact after _ _ post
    | call id enter write =>
      refine ⟨_,_,all id (enter s) w.1,?_⟩
      intro t x post
      cases x <;> try contradiction
      exact after _ _ (w.2.2 _ _ post)

theorem sound [DecidableEq V] (goals : Forward.AllGoals p) (adapter : Compatible p d)
    (pre : (p.lookup id).pre s) :
    Tasks.Correct (machine p d) (spec p d (inputResult p id s)) 0 (start p id s) :=
  Tasks.sound (scheduler_goals _ goals adapter)
    (start_ready ((Forward.exact p).mp goals) pre (fun t _ post => ⟨t,post⟩))

theorem exit [DecidableEq V] (goals : Forward.AllGoals p) (adapter : Compatible p d)
    (pre : (p.lookup id).pre s) {v : V}
    (reach : Reachable (machine p d) (initial 0 (start p id s)) (.exit v)) :
    ∃ t, (p.lookup id).post s t v :=
  (sound goals adapter pre).exit reach

end Makoto.S1.Stacks
