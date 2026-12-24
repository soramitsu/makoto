import BranchWire

/-! Reconcile the visible branch samples when a new process is initialized at
each segment. The only inputs to the splice are the recorded samples. Each
local run must still be justified in the projected semantics and adjacent
chunks must agree on the whole flat state. -/
namespace NiuePay.BranchSegments
open Trajectory hiding step
open Trajectory.Dispatch (Origin)
open BranchHelper
open BranchWire (Sample pack readAll observe accepts)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

variable {m : Model} {a : Origin} {l d : Flat.State → Bool}
  {s t u : Flat.State} {h g z : State} {n k : Nat} {e : Option Nat}
  {es fs : List (Option Nat)} {hs zs : List State}

def Base (s : Flat.State) (h : State) : Prop :=
  h.pc = s.pc ∧ h.previousValid = false ∧ h.lastValid = false

def boot (pc : Nat) := opened pc .reset false

theorem initial (s : Flat.State) : Base s (boot s.pc) := ⟨rfl,rfl,rfl⟩

/-- Taken samples retain the local observation. A fallthrough keeps the
kind carried over from the preceding cut, consuming RESET if required. -/
def adjust (m : Model) (h v : State) : State :=
  if v.taken then v else { v with kind := enter m h.kind }

private theorem action {q : Request} {v : Result}
    (hint : m.hint = true) (bg : Base s g) (bh : Base s h)
    (ok : step m profile64 g q = some v) :
    let w := adjust m h v.state
    step m profile64 h q = some ⟨w,v.announced⟩ ∧ w.pc = v.state.pc ∧
      v.state.previousValid = false ∧ v.state.lastValid = false ∧
      w.previousValid = false ∧ w.lastValid = false := by
  obtain ⟨pg,vg,wg⟩ := bg
  obtain ⟨ph,vh,wh⟩ := bh
  cases q with
  | fall =>
    rw [step] at ok
    cases ok
    simp [step,adjust,pg,ph,vg,vh,wg,wh]
  | branch x k =>
    simp only [step,bind,Option.bind_eq_some_iff,Option.pure_def] at ok
    obtain ⟨addr,live,eq⟩ := ok
    cases eq
    simp [step,adjust,hint,live,wg,wh]

private def front (a : Origin) (l d : Flat.State → Bool) (s : Flat.State) :
    Option (Flat.State × Request) := do
  let w ← Flat.fetch s.bytes s.pc
  if SailControl.isBranch w then
    let xs ← BranchOperands.live a s w
    let effect ← BranchCalls.retire s.pc xs
    let q ← request xs.getLast?
    return (Flat.commit s effect,q)
  else
    let t ← MemoryCalls.step a l d s
    let q ← select a s w
    return (t,q)

private theorem separate (m : Model) (a : Origin) (l d : Flat.State → Bool)
    (s : Flat.State) (h : State) :
    BranchOperands.issue m a l d s h = (do
      let (t,q) ← front a l d s
      let v ← step m profile64 h q
      return ({ t with pc := v.state.pc },v.state,v.announced)) := by
  unfold BranchOperands.issue front
  cases read : Flat.fetch s.bytes s.pc with
  | none => rfl
  | some w =>
    simp only [bind,Option.bind_some]
    split
    · simp only [Option.bind_assoc,Option.pure_def,Option.bind_some]
    · simp only [issue,read,bind,Option.bind_assoc,Option.pure_def,Option.bind_some]

theorem single (hint : m.hint = true) (bg : Base s g) (bh : Base s h)
    (ok : BranchOperands.issue m a l d s g = some (t,z,e)) :
    BranchOperands.issue m a l d s h = some (t,adjust m h z,e) ∧
      Base t z ∧ Base t (adjust m h z) := by
  rw [separate] at ok ⊢
  simp only [bind,Option.bind_eq_some_iff,Option.pure_def] at ok
  obtain ⟨⟨x,q⟩,next,v,act,eq⟩ := ok
  cases eq
  obtain ⟨fire,pc,p1,r1,p2,r2⟩ := action hint bg bh act
  refine ⟨?_,⟨rfl,p1,r1⟩,⟨pc,p2,r2⟩⟩
  simp only [next,bind,Option.bind_some,fire,pc,Option.pure_def]

#print axioms single

def resume (m : Model) : State → List State → List State
  | _, [] => []
  | h, v::vs => let w := adjust m h v; w::resume m w vs

def carry (m : Model) : State → List State → State
  | h, [] => h
  | h, v::vs => carry m (adjust m h v) vs

def Run (m : Model) (a : Origin) (l d : Flat.State → Bool) (n : Nat)
    (s : Flat.State) (h : State) (t : Flat.State) (z : State)
    (es : List (Option Nat)) (hs : List State) : Prop :=
  BranchOperands.drive m a l d n s h = some (t,z,es) ∧
  observe m a l d n s h = some (h::hs)

theorem resumed (hint : m.hint = true) (bg : Base s g) (bh : Base s h)
    (ok : BranchOperands.drive m a l d n s g = some (t,z,es)) :
    ∃ hs, Run m a l d n s g t z es hs ∧
      Run m a l d n s h t (carry m h hs) es (resume m h hs) ∧
      Base t (carry m h hs) ∧ Base t z := by
  induction n generalizing s g h es with
  | zero =>
    rw [BranchOperands.drive] at ok
    cases ok
    exact ⟨[],⟨rfl,rfl⟩,⟨rfl,rfl⟩,bh,bg⟩
  | succ n ih =>
    rw [BranchOperands.drive] at ok
    simp only [bind,Option.bind_eq_some_iff,Option.pure_def] at ok
    obtain ⟨⟨t',v,e⟩,edge,⟨_,_,fs⟩,tail,eq⟩ := ok
    cases eq
    obtain ⟨edge',bv,bw⟩ := single hint bg bh edge
    obtain ⟨ys,⟨run,seen⟩,⟨run',seen'⟩,ready⟩ := ih bv bw tail
    refine ⟨v::ys,?_,?_,ready⟩ <;>
      simp only [Run,BranchOperands.drive,observe,carry,resume,edge,edge',bind,
        Option.bind_some,run,run',seen,seen',Option.pure_def,and_self]

theorem combine {v : State}
    (left : Run m a l d n s h t z es hs)
    (right : Run m a l d k t z u v fs zs) :
    Run m a l d (n+k) s h u v (es++fs) (hs++zs) := by
  induction n generalizing s h es hs with
  | zero =>
    obtain ⟨first,seen⟩ := left
    rw [BranchOperands.drive] at first
    cases first
    rw [observe] at seen
    cases seen
    simpa only [Nat.zero_add,List.nil_append] using right
  | succ n ih =>
    obtain ⟨first,seen⟩ := left
    rw [BranchOperands.drive] at first
    simp only [bind,Option.bind_eq_some_iff,Option.pure_def] at first
    obtain ⟨⟨t',w,e⟩,edge,⟨_,_,gs⟩,tail,eq⟩ := first
    cases eq
    obtain ⟨us,obs,_,hd,_⟩ := BranchWire.faithful tail
    simp only [observe,edge,bind,Option.bind_some,obs,Option.pure_def] at seen
    cases seen
    cases hs with
    | nil => contradiction
    | cons x xs =>
      cases hd
      obtain ⟨both,record⟩ := ih (hs:=xs) ⟨tail,obs⟩
      simp only [Run,Nat.succ_add,BranchOperands.drive,observe,edge,bind,Option.bind_some,
        both,record,Option.pure_def,List.cons_append,and_self]

#print axioms resumed
#print axioms combine

/-- The relation does not prescribe the segmentation or require a local
run to contain a branch. Each chunk starts with the very same flat state
left by the previous chunk, but the branch state is freshly initialized. -/
inductive Chunks (m : Model) (a : Origin) (l d : Flat.State → Bool) :
    List Nat → Flat.State → Flat.State → List (Option Nat) → List (List Sample) → Prop
  | nil (s : Flat.State) : Chunks m a l d [] s s [] []
  | cons {n : Nat} {ns : List Nat} {s t u : Flat.State} {z : State}
      {es fs : List (Option Nat)} {rows : List Sample} {rest : List (List Sample)} :
      BranchOperands.drive m a l d n s (boot s.pc) = some (t,z,es) →
      accepts m a l d n s (boot s.pc) rows = true →
      Chunks m a l d ns t u fs rest →
      Chunks m a l d (n::ns) s u (es++fs) (rows::rest)

def rebuild (m : Model) : State → List (List Sample) → Option (List State)
  | _, [] => some []
  | h, rows::rest => do
    let g::xs ← readAll rows | none
    if g ≠ boot h.pc then none else
      let ys ← rebuild m (carry m h xs) rest
      return resume m h xs ++ ys

def stitch (m : Model) (pc : Nat) (rows : List (List Sample)) : Option (List Sample) :=
  let h := boot pc
  (rebuild m h rows).map fun xs => (h::xs).map pack

variable {ns : List Nat} {rows : List (List Sample)}

theorem reconstruct (hint : m.hint = true) (base : Base s h)
    (record : Chunks m a l d ns s t es rows) :
    ∃ v xs, Run m a l d ns.sum s h t v es xs ∧ rebuild m h rows = some xs ∧ Base t v := by
  induction record generalizing h with
  | nil => exact ⟨h,[],⟨rfl,rfl⟩,rfl,base⟩
  | @cons n ns s t u z es fs localRows rest ran accepted _ ih =>
    obtain ⟨xs,⟨_,seen⟩,joint,ready,_⟩ := resumed hint (initial s) base ran
    have localEq := (BranchWire.unique seen localRows).mp accepted
    have parsed := (BranchWire.exactStream _ _).mpr localEq
    obtain ⟨v,ys,next,recov,final⟩ := ih ready
    refine ⟨v,resume m h xs ++ ys,?_,?_,final⟩
    · rw [List.sum_cons]
      exact combine joint next
    · simp only [rebuild,parsed,base.1,bind,Option.bind_some,ne_eq,not_true_eq_false,
        if_false,recov,Option.pure_def]

/-- Both the final flat state and the complete ordered announcements
are preserved. The native samples include one extra reset per process.
The corrected stream has precisely one opening sample. -/
theorem exactJoin (hint : m.hint = true) (record : Chunks m a l d ns s t es rows) :
    ∃ v wire, BranchOperands.drive m a l d ns.sum s (boot s.pc) = some (t,v,es) ∧
      stitch m s.pc rows = some wire ∧ wire.length = ns.sum + 1 ∧
      wire.getLast? = some (pack v) ∧
      ∀ raw, accepts m a l d ns.sum s (boot s.pc) raw = true ↔ raw = wire := by
  obtain ⟨v,xs,⟨ran,seen⟩,parsed,_⟩ := reconstruct hint (initial s) record
  obtain ⟨ys,live,len,_,last⟩ := BranchWire.faithful ran
  have eq : ys = boot s.pc::xs := Option.some.inj (live.symm.trans seen)
  subst ys
  refine ⟨v,_,ran,?_,?_,?_,fun raw => BranchWire.unique seen raw⟩
  · simp only [stitch,parsed,Option.map_some]
  · rw [List.length_map,len]
  · rw [List.getLast?_map,last,Option.map_some]

#print axioms reconstruct
#print axioms exactJoin

private theorem cut (ok : BranchOperands.drive m a l d (n+k) s h = some (t,z,es)) :
    ∃ u v ps qs, es = ps++qs ∧
      BranchOperands.drive m a l d n s h = some (u,v,ps) ∧
      BranchOperands.drive m a l d k u v = some (t,z,qs) := by
  induction n generalizing s h es with
  | zero =>
    rw [Nat.zero_add] at ok
    exact ⟨s,h,[],es,rfl,rfl,ok⟩
  | succ n ih =>
    rw [Nat.succ_add,BranchOperands.drive] at ok
    simp only [bind,Option.bind_eq_some_iff,Option.pure_def] at ok
    obtain ⟨⟨_,_,e⟩,edge,⟨_,_,fs⟩,tail,eq⟩ := ok
    cases eq
    obtain ⟨u,v,ps,qs,eq,pre,post⟩ := ih tail
    refine ⟨u,v,e::ps,qs,by simp only [eq,List.cons_append],?_,post⟩
    simp only [BranchOperands.drive,edge,bind,Option.bind_some,pre,Option.pure_def]

/-- Predict the complete local streams from a *single* global stream
and the lengths alone. Each fresh entry at PC p is encoded as (p,11). -/
def divide (m : Model) : List Nat → State → List State → List (List Sample)
  | [], _, _ => []
  | n::ns, h, xs =>
    let pre := xs.take n
    let reset := boot h.pc
    ((reset :: resume m reset pre).map pack)::
      divide m ns ((h::pre).getLast?.getD h) (xs.drop n)

private theorem ends (run : Run m a l d n s h t z es hs) :
    hs.length = n ∧ (h::hs).getLast? = some z := by
  obtain ⟨xs,seen,len,_,last⟩ := BranchWire.faithful run.1
  have eq : xs = h::hs := Option.some.inj (seen.symm.trans run.2)
  subst xs
  exact ⟨Nat.succ.inj len,last⟩

/-- Any completed projected execution can be split at arbitrary lengths.
This includes a cut before the first taken branch and empty segments. -/
theorem partition (hint : m.hint = true) (base : Base s h)
    (ran : Run m a l d ns.sum s h t z es hs) :
    Chunks m a l d ns s t es (divide m ns h hs) := by
  induction ns generalizing s h es hs with
  | nil =>
    have first := ran.1
    rw [List.sum_nil,BranchOperands.drive] at first
    cases first
    exact .nil _
  | cons n ns ih =>
    rw [List.sum_cons] at ran
    obtain ⟨u,v,ps,qs,eq,pre,post⟩ := cut ran.1
    obtain ⟨xs,left,⟨localRun,localObs⟩,_,ready⟩ := resumed hint base (initial s) pre
    obtain ⟨ys,right,_⟩ := resumed hint ready ready post
    have same := Option.some.inj (ran.2.symm.trans (combine left right).2)
    have count := (ends left).1
    have first : (xs++ys).take n = xs := by rw [← count,List.take_left]
    have tail : (xs++ys).drop n = ys := by rw [← count,List.drop_left]
    rw [List.cons.inj same |>.2,divide,first,tail,(ends left).2,Option.getD_some,eq]
    have localRows := (BranchWire.unique localObs _).mpr rfl
    exact .cons localRun (by rw [base.1]; exact localRows) (ih ready right)

#print axioms partition

theorem determined {other : List (List Sample)}
    (one : Chunks m a l d ns s t es rows) (two : Chunks m a l d ns s u fs other) :
    t = u ∧ es = fs ∧ rows = other := by
  induction one generalizing u fs other with
  | nil =>
    cases two
    exact ⟨rfl,rfl,rfl⟩
  | cons ran ok _ ih =>
    cases two with
    | cons same ok' nxt =>
      cases Option.some.inj (ran.symm.trans same)
      obtain ⟨v,seen,_⟩ := BranchWire.faithful ran
      have x := (BranchWire.unique seen _).mp ok
      have y := (BranchWire.unique seen _).mp ok'
      obtain ⟨rfl,rfl,rfl⟩ := ih nxt
      exact ⟨rfl,rfl,by rw [x,y]⟩

private theorem driveOfObserve {xs : List State} (seen : observe m a l d n s h = some xs) :
    ∃ t v es, BranchOperands.drive m a l d n s h = some (t,v,es) := by
  induction n generalizing s h xs with
  | zero => exact ⟨s,h,[],rfl⟩
  | succ n ih =>
    rw [observe] at seen
    simp only [bind,Option.bind_eq_some_iff,Option.pure_def] at seen
    obtain ⟨⟨_,_,e⟩,edge,ys,tail,_⟩ := seen
    obtain ⟨t,v,es,rest⟩ := ih tail
    refine ⟨t,v,e::es,?_⟩
    simp only [BranchOperands.drive,edge,bind,Option.bind_some,rest,Option.pure_def]

private theorem splitAccepted {wire : List Sample}
    (hint : m.hint = true) (yes : accepts m a l d ns.sum s (boot s.pc) wire = true) :
    ∃ hs t es, wire = (boot s.pc::hs).map pack ∧
      Chunks m a l d ns s t es (divide m ns (boot s.pc) hs) := by
  cases seen : observe m a l d ns.sum s (boot s.pc) with
  | none =>
    unfold accepts at yes
    rw [seen] at yes
    cases readAll wire <;> contradiction
  | some xs =>
    obtain ⟨t,v,es,ran⟩ := driveOfObserve seen
    obtain ⟨ys,obs,_,first,_⟩ := BranchWire.faithful ran
    cases ys with
    | nil => contradiction
    | cons h hs =>
      cases first
      exact ⟨hs,t,es,(BranchWire.unique obs _).mp yes,
        partition hint (initial s) ⟨ran,obs⟩⟩

#print axioms determined

def ExactChunks (m : Model) (a : Origin) (l d : Flat.State → Bool) (ns : List Nat)
    (s : Flat.State) (rows : List (List Sample)) : Prop :=
  ∃ t es, Chunks m a l d ns s t es rows ∧ ∀ u fs other,
    Chunks m a l d ns s u fs other → t = u ∧ es = fs ∧ rows = other

private theorem ofWire {wire : List Sample}
    (hint : m.hint = true) (yes : accepts m a l d ns.sum s (boot s.pc) wire = true)
    (common : wire = (boot s.pc::hs).map pack) :
    ExactChunks m a l d ns s (divide m ns (boot s.pc) hs) := by
  obtain ⟨ys,t,es,eq,proof⟩ := splitAccepted hint yes
  have x := (BranchWire.exactStream _ _).mpr common
  have y := (BranchWire.exactStream _ _).mpr eq
  cases (List.cons.inj (Option.some.inj (x.symm.trans y))).2
  exact ⟨t,es,proof,fun _ _ _ other => determined proof other⟩

def Retail (m m' : Model) (ns : List Nat) : Prop :=
  ∃ rows wire, stitch m Trajectory.start.1.pc rows = some wire ∧
    wire.length = 20069980 ∧ wire.head? = some (Trajectory.start.1.pc,11) ∧
    wire.getLast? = some (0x340000000,10) ∧
    ∀ extra l d, let s := Flat.boot extra
      ExactChunks m .sail l d ns s rows ∧ ExactChunks m' .generated l d ns s rows ∧
      ∀ raw,
        (accepts m .sail l d ns.sum s (boot s.pc) raw = true ↔ raw = wire) ∧
        (accepts m' .generated l d ns.sum s (boot s.pc) raw = true ↔ raw = wire)

/-- For every partition of the retail trajectory, both matched projections
produce the very same list of raw chunk records. Splicing those records
recovers the unique uninterrupted branch wire ending in RET. -/
theorem retail {m' : Model} (pair : BranchTransfer.Matches m m') (size : ns.sum = 20069979) :
    Retail m m' ns := by
  obtain ⟨wire,len,head,last,all⟩ := BranchWire.retail pair
  obtain ⟨_,hint,_,rfl⟩ := pair
  rw [← size] at all
  let off : Flat.State → Bool := fun _ => false
  let empty : RetailDecode.Memory := fun _ => none
  let start := boot Trajectory.start.1.pc
  have yes : accepts m .sail off off ns.sum (Flat.boot empty) start wire = true :=
    (all empty off off wire).1.mpr rfl
  obtain ⟨xs,t,es,eq,pieces⟩ := splitAccepted hint yes
  obtain ⟨v,actual,_,joined,_,_,unique⟩ := exactJoin hint pieces
  have same := (unique wire).mp yes
  refine ⟨divide m ns start xs,wire,?_,len,head,last,?_⟩
  · rw [same]
    exact joined
  · intro extra l d
    have both := all extra l d wire
    exact ⟨ofWire hint (both.1.mpr rfl) eq,ofWire hint (both.2.mpr rfl) eq,all extra l d⟩

#print axioms retail

def cuts : List Nat :=
  [96, 1315236, 88, 1315212, 88, 1315140, 89, 1315156, 89, 1315140, 90,
   1315220, 90, 1315148, 89, 1315212, 89, 1315148, 90, 1315172, 90, 1315084,
   90, 1315044, 90, 1315124, 90, 1315188, 90, 1315228, 90, 341055, 34]

theorem fixed {m' : Model} (pair : BranchTransfer.Matches m m') : Retail m m' cuts :=
  retail pair (by decide)

#print axioms fixed
end NiuePay.BranchSegments
