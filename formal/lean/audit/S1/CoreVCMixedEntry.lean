import CoreVCMixedReceipt
import CoreVCEntryTable

/-! Nonempty scalar entry blocks using the combined call and loop machine.
The entry proof executes the actual Core statements preceding Return.
A separate observation of the same calls records their returned frames. -/
namespace Makoto.S1.CoreVC.Native.MixedEntry
open Bridge
open Entry (Command Event Answered Live scan program shape)
open Calls (Runner Extends)
open Calls.Mixed (dispatch direct)
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {p : Schema.Program} {i : Nat} {f : Schema.Func} {s t : State}

theorem dispatch_eq (pos : p.fns[i]? = some f) (unit : body f = none)
    (m d : Nat) : dispatch (Entry.table p i f) m d = dispatch p m d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    funext j args
    rw [dispatch,dispatch,ih]
    change ((p.fns.set i (Entry.blank f))[j]?.bind _) = _
    by_cases eq : i = j
    · subst j
      have bound := List.getElem?_eq_some_iff.mp pos
      rw [List.getElem?_set_self bound.choose,pos]
      simp only [Option.bind_eq_bind,Option.bind_some,unit,show body (Entry.blank f) = none by rfl,
        Option.bind_none]
    · rw [List.getElem?_set_ne eq]
      rfl

def Procedures (p : Schema.Program) : Prop :=
  ∀ j g, 5 ≤ j → p.entry ≠ some j → p.fns[j]? = some g →
    ∃ b, body g = some b ∧ ∀ args, Admitted g b args →
      ∃ u v d, Calls.Answer g b args u v ∧ dispatch p 32 d j args = some (u,v) ∧
        ∀ out, Calls.Mixed.Runs p j args out ↔ out = (u,v)

theorem transfer (entry : p.entry = some i) (pos : p.fns[i]? = some f)
    (ok : shape p i f = true) (good : Calls.Mixed.Checked (Entry.table p i f) 32) :
    Procedures p := by
  simp only [Entry.shape,Bool.and_eq_true,Option.isNone_iff_eq_none] at ok
  have unit := ok.1.1.1.2
  intro j g idx nonentry atFn
  have ne : i ≠ j := by rintro rfl; exact nonentry entry
  have atFn' : (Entry.table p i f).fns[j]? = some g := by
    simp only [Entry.table,List.getElem?_set_ne ne,atFn]
  have h := good.2 j g atFn'
  rw [if_neg (Nat.not_lt.mpr idx),if_neg (show ¬ ((Entry.table p i f).entry == some j) = true from fun e => nonentry (beq_iff_eq.mp e))] at h
  obtain ⟨_,b,read,correct⟩ := h
  refine ⟨b,read,?_⟩
  intro args adm
  obtain ⟨u,v,d,ans,run⟩ := correct args adm
  have done := (run 32 d (Nat.le_refl _) (Nat.le_refl _)).1
  rw [dispatch_eq pos unit] at done
  have seen : Calls.Mixed.Runs p j args (u,v) := ⟨32,d,.inl done⟩
  exact ⟨u,v,d,ans,done,fun _ =>
    ⟨fun other => Calls.Mixed.deterministic other seen,fun eq => eq.symm ▸ seen⟩⟩

def events (run : Runner) (f : Schema.Func) : List Command → State → Option (List Event)
  | [.finish], _ => some []
  | .copy a j :: cs, s => do events run f cs (Bridge.set s a (← s j))
  | .call a j args :: cs, s => do
    let vs ← Calls.readArgs f s args
    let (u,v) ← run j vs
    return ⟨j,vs,u,v⟩ :: (← events run f cs (Bridge.set s a v))
  | _, _ => none

variable {old new : Runner} {cs : List Command} {es : List Event} {ids : List Nat}

theorem events_extend (sup : Extends old new)
    (done : events old f cs s = some es) : events new f cs s = some es := by
  induction cs generalizing es s with
  | nil => contradiction
  | cons c cs ih =>
    cases c with
    | finish => cases cs <;> exact done
    | copy a j =>
      rw [events] at done ⊢
      obtain ⟨x,read,next⟩ := Option.bind_eq_some_iff.mp done
      exact Option.bind_eq_some_iff.mpr ⟨x,read,ih next⟩
    | call a j args =>
      rw [events] at done ⊢
      obtain ⟨vs,read,done⟩ := Option.bind_eq_some_iff.mp done
      obtain ⟨⟨u,v⟩,call,done⟩ := Option.bind_eq_some_iff.mp done
      obtain ⟨xs,next,done⟩ := Option.bind_eq_some_iff.mp done
      exact Option.bind_eq_some_iff.mpr ⟨vs,read,Option.bind_eq_some_iff.mpr
        ⟨(u,v),sup call,Option.bind_eq_some_iff.mpr ⟨xs,ih next,done⟩⟩⟩

private theorem live_set {v : Int} (live : Live ids s) :
    Live (i :: ids) (Bridge.set s i v) := by
  intro j h
  by_cases e : j = i
  · subst j
    exact ⟨v,by simp [Bridge.set]⟩
  · obtain ⟨x,r⟩ := live j ((List.mem_cons.mp h).resolve_left e)
    exact ⟨x,by simp [Bridge.set,e,r]⟩

private theorem copy_op {stmt : Schema.Stmt} {a j : Nat} {k : Scalar}
    (read : Entry.command stmt = some (.copy a j)) (arity : f.params.length = 0)
    (src : slot f j = some k) (dst : slot f a = some k) :
    Calls.Mixed.decode f stmt = some (.basic (.inl (.write a k (.localVar j) false true))) := by
  unfold Entry.command at read
  split at read <;> cases read
  rename_i h
  simp [Calls.Mixed.decode,Loop.parse,h,Calls.instruction,action,rhs,expect,operand,arity,src,dst,guard]

private theorem call_op {stmt : Schema.Stmt} {a j : Nat} {args : List Schema.Arg}
    (read : Entry.command stmt = some (.call a j args)) :
    Calls.Mixed.decode f stmt = some (.basic (.inr ⟨a,j,args⟩)) := by
  unfold Entry.command at read
  split at read <;> cases read
  rename_i h
  simp [Calls.Mixed.decode,Loop.parse,h,Calls.instruction]

def Result (run : Runner) (f : Schema.Func) (m d : Nat) (raw : List Schema.Stmt)
    (cs : List Command) (s t : State) (es : List Event) : Prop :=
  Calls.Mixed.execute run f d m raw.dropLast s = some t ∧ events run f cs s = some es

variable {raw : List Schema.Stmt}

private theorem suffix {a : Nat} (tail : raw.mapM Entry.command = some cs)
    (ok : scan p f cs (a :: ids) = some ()) : raw ≠ [] := by
  rintro rfl
  cases tail
  contradiction

private theorem uncons {stmt : Schema.Stmt} {c : Command}
    (read : (stmt :: raw).mapM Entry.command = some (c :: cs)) :
    Entry.command stmt = some c ∧ raw.mapM Entry.command = some cs := by
  simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,List.cons.injEq] at read
  obtain ⟨_,hd,_,tl,rfl,rfl⟩ := read
  exact ⟨hd,tl⟩

theorem complete (checked : Procedures p) (arity : f.params.length = 0)
    (frame : Frame f s) (live : Live ids s) (read : raw.mapM Entry.command = some cs)
    (ok : scan p f cs ids = some ()) :
    ∃ t es depth, Frame f t ∧ (∀ c ∈ es, Answered p c) ∧
      ∀ run, Extends (dispatch p 32 depth) run → ∀ m d, cs.length ≤ m →
        Result run f m d raw cs s t es := by
  induction cs generalizing raw ids s with
  | nil => contradiction
  | cons c cs ih =>
    cases raw with
    | nil => simp at read
    | cons stmt raw =>
      obtain ⟨head,tail⟩ := uncons read
      cases c with
      | finish =>
        cases cs with
        | cons => contradiction
        | nil =>
          cases raw with
          | cons => simp [List.mapM_cons,Option.bind_eq_some_iff] at tail
          | nil =>
            refine ⟨s,[],0,frame,by simp,?_⟩
            intro run sup m d enough
            cases m with
            | zero => simp at enough
            | succ => exact ⟨rfl,rfl⟩
      | copy a i =>
        rw [scan] at ok
        obtain ⟨k,src,ok⟩ := Option.bind_eq_some_iff.mp ok
        obtain ⟨⟨known,_,dst⟩,rest⟩ := guard_ok ok
        obtain ⟨x,val⟩ := live i known
        obtain ⟨ty,src',fit⟩ := frame i x val
        cases Option.some.inj (src.symm.trans src')
        obtain ⟨t,tr,depth,typed,results,later⟩ :=
          ih (frame_set frame dst fit) (live_set live) tail rest
        refine ⟨t,tr,depth,typed,results,?_⟩
        intro run sup m d enough
        cases m with
        | zero => simp at enough
        | succ m =>
          have next := later run sup m d (Nat.le_of_succ_le_succ enough)
          constructor
          · rw [List.dropLast_cons_of_ne_nil (suffix tail rest)]
            simp [Calls.Mixed.execute,copy_op head arity src dst,Calls.Mixed.performOp,
              Calls.step,perform,eval,val,fit,guard,next.1]
          · simp [events,val,next.2]
      | call a i args =>
        rw [scan] at ok
        obtain ⟨_,ok⟩ := guard_ok ok
        obtain ⟨_,call,rest⟩ := Option.bind_eq_some_iff.mp ok
        rw [Entry.target] at call
        obtain ⟨g,pos,call⟩ := Option.bind_eq_some_iff.mp call
        obtain ⟨b,decoded,call⟩ := Option.bind_eq_some_iff.mp call
        obtain ⟨⟨idx,nonentry,arity',pre,dst⟩,ins⟩ := guard_ok call
        obtain ⟨vs,actuals,len,typed⟩ := Entry.arguments frame live ins
        have adm : Admitted g b vs := by
          refine ⟨len.trans arity',?_,?_⟩
          · simpa [Frame,initial] using typed
          · simp [TrueAt,List.isEmpty_iff.mp pre]
        obtain ⟨b',read',correct⟩ := checked i g idx nonentry pos
        cases Option.some.inj (decoded.symm.trans read')
        obtain ⟨u,x,n,ans,ran,_⟩ := correct vs adm
        obtain ⟨t,tr,e,fit,results,later⟩ :=
          ih (frame_set frame dst ans.2.1) (live_set live) tail rest
        refine ⟨t,⟨i,vs,u,x⟩ :: tr,max n e,fit,?_,?_⟩
        · exact List.forall_mem_cons.mpr ⟨⟨g,b,pos,decoded,adm,ans⟩,results⟩
        intro run sup m d enough
        cases m with
        | zero => simp at enough
        | succ m =>
          have called := sup ((Calls.Mixed.stable p (Nat.le_refl _) (Nat.le_max_left n e)).1 ran)
          have more : Extends (dispatch p 32 e) run := by
            intro j ys out h
            exact sup ((Calls.Mixed.stable p (Nat.le_refl _) (Nat.le_max_right n e)).1 h)
          have next := later run more m d (Nat.le_of_succ_le_succ enough)
          constructor
          · rw [List.dropLast_cons_of_ne_nil (suffix tail rest)]
            simp [Calls.Mixed.execute,call_op head,Calls.Mixed.performOp,Calls.step,Calls.call,
              actuals,called,dst,ans.2.1,guard,next.1]
          · simp [events,actuals,called,next.2]

private theorem end_stmt {stmt : Schema.Stmt} (read : Entry.command stmt = some .finish) :
    stmt.kind = .Return none := by
  unfold Entry.command at read
  split at read <;> cases read
  assumption

def UnitReturn (raw : List Schema.Stmt) : Prop :=
  ∃ stmt, raw = raw.dropLast ++ [stmt] ∧ stmt.kind = .Return none

theorem terminal (read : raw.mapM Entry.command = some cs)
    (ok : scan p f cs ids = some ()) : UnitReturn raw := by
  induction cs generalizing raw ids with
  | nil => contradiction
  | cons c cs ih =>
    cases raw with
    | nil => simp at read
    | cons stmt raw =>
      obtain ⟨head,tail⟩ := uncons read
      have longer : ∀ a, scan p f cs (a :: ids) = some () → UnitReturn (stmt :: raw) := by
        intro a more
        obtain ⟨last,eq,kind⟩ := ih tail more
        exact ⟨last,by rw [List.dropLast_cons_of_ne_nil (suffix tail more)]
                       exact congrArg (stmt :: ·) eq,kind⟩
      cases c with
      | finish =>
        cases cs with
        | cons => contradiction
        | nil =>
          cases raw with
          | cons => simp [List.mapM_cons,Option.bind_eq_some_iff] at tail
          | nil => exact ⟨stmt,rfl,end_stmt head⟩
      | copy a i =>
        rw [scan] at ok
        obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
        exact longer a (guard_ok ok).2
      | call a i args =>
        rw [scan] at ok
        obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp (guard_ok ok).2
        exact longer a more

/-- A successful execution of the raw entry block. Return is the unique
last statement. Its presence and shape are checked by program and scan.
A run need not check preconditions, produce a trace or satisfy a contract. -/
def Finishes (p : Schema.Program) (f : Schema.Func) (raw : List Schema.Stmt) (t : State) : Prop :=
  ∃ m d, Calls.Mixed.execute (dispatch p m d) f d m raw.dropLast (initial []) = some t ∨
    Calls.Mixed.execute (direct p m d) f d m raw.dropLast (initial []) = some t

def Trace (p : Schema.Program) (f : Schema.Func) (cs : List Command) (es : List Event) : Prop :=
  ∃ m d, events (dispatch p m d) f cs (initial []) = some es ∨
    events (direct p m d) f cs (initial []) = some es

def Stable (p : Schema.Program) (f : Schema.Func) (raw : List Schema.Stmt) (cs : List Command)
    (depth : Nat) (t : State) (es : List Event) : Prop :=
  ∀ m d, 32 ≤ m → cs.length ≤ m → depth ≤ d →
    Result (dispatch p m d) f m d raw cs (initial []) t es ∧
    Result (direct p m d) f m d raw cs (initial []) t es

variable {depth : Nat}

theorem unique (all : Stable p f raw cs depth t es) :
    (∀ u, Finishes p f raw u ↔ u = t) ∧ (∀ ys, Trace p f cs ys ↔ ys = es) := by
  have runs := (all (max 32 cs.length) depth (Nat.le_max_left _ _)
    (Nat.le_max_right _ _) (Nat.le_refl _)).2
  constructor
  · intro u
    refine ⟨?_,fun eq => eq.symm ▸ (show Finishes p f raw t from ⟨_,_,.inr runs.1⟩)⟩
    rintro ⟨m,d,h⟩
    let n := max (max 32 cs.length) m
    let e := max depth d
    have extra : m ≤ n := Nat.le_max_right _ _
    have ticks : d ≤ e := Nat.le_max_right _ _
    have seen := (all n e (by unfold n; omega) (by unfold n; omega) (Nat.le_max_left _ _)).2.1
    have same : Calls.Mixed.execute (direct p n e) f e n raw.dropLast (initial []) = some u :=
      h.elim (Calls.Mixed.execute_extends (Calls.Mixed.stable p extra ticks).2 ticks extra)
        (Calls.Mixed.execute_extends (Calls.Mixed.extends_direct p extra ticks) ticks extra)
    exact Option.some.inj (same.symm.trans seen)
  · intro ys
    refine ⟨?_,fun eq => eq.symm ▸ (show Trace p f cs es from ⟨_,_,.inr runs.2⟩)⟩
    rintro ⟨m,d,h⟩
    let n := max (max 32 cs.length) m
    let e := max depth d
    have extra : m ≤ n := Nat.le_max_right _ _
    have ticks : d ≤ e := Nat.le_max_right _ _
    have seen := (all n e (by unfold n; omega) (by unfold n; omega) (Nat.le_max_left _ _)).2.2
    have same : events (direct p n e) f cs (initial []) = some ys :=
      h.elim (events_extend (Calls.Mixed.stable p extra ticks).2)
        (events_extend (Calls.Mixed.extends_direct p extra ticks))
    exact Option.some.inj (same.symm.trans seen)

def Correct (p : Schema.Program) : Prop :=
  Procedures p ∧ ∃ i f raw cs depth t es, p.entry = some i ∧ p.fns[i]? = some f ∧
    shape p i f = true ∧ f.body = some raw ∧ UnitReturn raw ∧
    program f = some cs ∧ scan p f cs [] = some () ∧
    Frame f t ∧ (∀ c ∈ es, Answered p c) ∧ Stable p f raw cs depth t es ∧
    (∀ u, Finishes p f raw u ↔ u = t) ∧ (∀ ys, Trace p f cs ys ↔ ys = es)

theorem main (entry : p.entry = some i) (pos : p.fns[i]? = some f) (ok : shape p i f = true)
    (seen : program f = some cs) (safe : scan p f cs [] = some ())
    (good : Calls.Mixed.Checked (Entry.table p i f) 32) : Correct p := by
  have checked := transfer entry pos ok good
  have arity : f.params.length = 0 := by
    simp only [Entry.shape,unitEntry,Bool.and_eq_true,List.isEmpty_iff] at ok
    exact List.length_eq_zero_iff.mpr ok.1.1.1.1.2.1.1.1.1.2
  have code := seen
  rw [Entry.program] at code
  obtain ⟨raw,read,cmds⟩ := Option.bind_eq_some_iff.mp code
  obtain ⟨_,parsed⟩ := guard_ok cmds
  obtain ⟨t,es,d,typed,answers,run⟩ := complete checked arity
    (show Frame f (initial []) by simp [Frame,initial]) (by simp [Live]) parsed safe
  have all : Stable p f raw cs d t es := by
    intro n e enough length ticks
    obtain ⟨left,right⟩ := Calls.Mixed.stable p enough ticks
    exact ⟨run _ left n e length,run _ right n e length⟩
  exact ⟨checked,i,f,raw,cs,d,t,es,entry,pos,ok,read,terminal parsed safe,seen,safe,typed,answers,all,unique all⟩

#print axioms transfer
#print axioms terminal
#print axioms complete
#print axioms unique
#print axioms main
end Makoto.S1.CoreVC.Native.MixedEntry
