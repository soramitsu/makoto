import CoreVCStructuredTrace

/-! Lift successful uninstrumented execution to a complete ordered call
trace. The instrumentation proof is polymorphic in the runner. It covers
both branches, every loop visit including the exit test, and arbitrary
nesting inside the calling procedure. -/
namespace Makoto.S1.CoreVC.Native.Structured
open Bridge
open Calls (Runner)
open Entry (Event Answered)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def Answers (p : Schema.Program) (es : List Event) := ∀ e ∈ es, Answered p e

def Replies (p : Schema.Program) (run : Runner) :=
  ∀ {j vs t v}, run j vs = some (t,v) → Answered p ⟨j,vs,t,v⟩

def Recorded (p : Schema.Program) (t : State) (out : Option (State × List Event)) : Prop :=
  ∃ es, out = some (t,es) ∧ Answers p es

def Tracks (p : Schema.Program) (exec : Calls.Mixed.Block) (log : LogBlock) :=
  ∀ {raw s t}, exec raw s = some t → Recorded p t (log raw s)

variable {p : Schema.Program} {d n : Nat} {f : Schema.Func} {s t : State}
  {run : Runner} {exec : Calls.Mixed.Block} {log : LogBlock}

theorem Answers.append {xs ys : List Event} (first : Answers p xs) (second : Answers p ys) :
    Answers p (xs ++ ys) := by
  intro e mem
  exact (List.mem_append.mp mem).elim (first e) (second e)

private theorem loop {w : Loop.Cycle} (sub : Tracks p exec log)
    (done : Calls.Mixed.iterate exec w d s = some t) : Recorded p t (repeatLoop log w d s) := by
  induction d generalizing s with
  | zero => contradiction
  | succ d ih =>
    rw [Calls.Mixed.iterate] at done
    obtain ⟨u,head,done⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨x,test,done⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨xs,seen,answers⟩ := sub head
    by_cases zero : x = 0
    · rw [if_pos zero] at done
      cases done
      exact ⟨xs,by simp [repeatLoop,seen,test,zero],answers⟩
    · rw [if_neg zero] at done
      obtain ⟨one,done⟩ := guard_ok done
      obtain ⟨v,body,later⟩ := Option.bind_eq_some_iff.mp done
      obtain ⟨ys,again,more⟩ := sub body
      obtain ⟨zs,rest,last⟩ := ih later
      exact ⟨xs ++ (ys ++ zs),by simp [repeatLoop,seen,test,one,guard,again,rest],
        answers.append (more.append last)⟩

private theorem one {op : Calls.Mixed.Op} (good : Replies p run) (sub : Tracks p exec log)
    (done : Calls.Mixed.performOp run f d exec op s = some t) :
    Recorded p t (recordOp run f d log op s) := by
  cases op with
  | cycle => exact loop sub done
  | basic op =>
    rw [Calls.Mixed.performOp] at done
    cases op with
    | inr c =>
      rw [Calls.step,Calls.call] at done
      obtain ⟨vs,args,done⟩ := Option.bind_eq_some_iff.mp done
      obtain ⟨⟨u,v⟩,ran,done⟩ := Option.bind_eq_some_iff.mp done
      obtain ⟨k,dest,done⟩ := Option.bind_eq_some_iff.mp done
      obtain ⟨fit,done⟩ := guard_ok done
      cases done
      refine ⟨[⟨c.target,vs,u,v⟩],by simp [recordOp,args,ran,dest,fit,guard],?_⟩
      intro e mem
      cases List.mem_singleton.mp mem
      exact good ran
    | inl op =>
      rw [Calls.step] at done
      cases op with
      | write j k v checked fresh =>
        have same : perform (fun _ _ => none) (.write j k v checked fresh) s = some t := done
        exact ⟨[],by simp [recordOp,same],by simp [Answers]⟩
      | check v =>
        have same : perform (fun _ _ => none) (.check v) s = some t := done
        exact ⟨[],by simp [recordOp,same],by simp [Answers]⟩
      | branch test yes no =>
        rw [perform] at done
        obtain ⟨x,seen,done⟩ := Option.bind_eq_some_iff.mp done
        obtain ⟨bit,done⟩ := guard_ok done
        simp only [recordOp,seen,guard,bit,if_true,Option.bind_eq_bind,Option.pure_def,Option.bind_some]
        exact sub done

theorem track (good : Replies p run) (f : Schema.Func) (d n : Nat) :
    Tracks p (Calls.Mixed.execute run f d n) (record run f d n) := by
  induction n with
  | zero => intro raw s t done; contradiction
  | succ n ih =>
    intro raw s t done
    cases raw with
    | nil =>
      cases done
      exact ⟨[],rfl,by simp [Answers]⟩
    | cons stmt raw =>
      rw [Calls.Mixed.execute] at done
      obtain ⟨op,read,done⟩ := Option.bind_eq_some_iff.mp done
      obtain ⟨u,first,later⟩ := Option.bind_eq_some_iff.mp done
      obtain ⟨xs,head,answers⟩ := one good ih first
      obtain ⟨ys,tail,more⟩ := ih later
      exact ⟨xs ++ ys,by simp only [record,read,Option.bind_eq_bind,Option.bind_some,head,tail,
        Option.pure_def],answers.append more⟩


/-- The ordinary monitored dispatcher checks admission at the actual
argument vector. All private postconditions are consequences of the
original table proof, including for calls in unreachable procedures. -/
theorem replies (good : MixedEntry.Procedures p) (n d : Nat) :
    Replies p (Calls.Mixed.dispatch p n d) := by
  intro j vs t v returned
  have observed : Calls.Mixed.Runs p j vs (t,v) := ⟨n,d,.inl returned⟩
  cases d with
  | zero => contradiction
  | succ d =>
    rw [Calls.Mixed.dispatch] at returned
    obtain ⟨f,pos,returned⟩ := Option.bind_eq_some_iff.mp returned
    obtain ⟨b,read,returned⟩ := Option.bind_eq_some_iff.mp returned
    obtain ⟨idx,other,adm⟩ := Calls.Mixed.eligible_iff.mp (guard_ok returned).1
    obtain ⟨b',read',correct⟩ := good j f idx other pos
    cases Option.some.inj (read.symm.trans read')
    obtain ⟨u,x,_,answer,_,unique⟩ := correct vs adm
    cases (unique _).mp observed
    exact ⟨f,b,pos,read,adm,answer⟩

def History (p : Schema.Program) (f : Schema.Func) (raw : List Schema.Stmt) : Prop :=
  ∃ d t es, Frame f t ∧ Answers p es ∧ Stable p f raw d t ∧
    (∀ n e, 32 ≤ n → d ≤ e →
      record (Calls.Mixed.dispatch p n e) f e n raw.dropLast (initial []) = some (t,es) ∧
      record (Calls.Mixed.direct p n e) f e n raw.dropLast (initial []) = some (t,es)) ∧
    (∀ u, MixedEntry.Finishes p f raw u ↔ u = t) ∧
    (∀ u ys, Trace p f raw u ys ↔ u = t ∧ ys = es)

def Verified (p : Schema.Program) : Prop :=
  Correct p ∧ ∀ i f raw, p.entry = some i → p.fns[i]? = some f → f.body = some raw →
    History p f raw

theorem history (ok : Correct p) : Verified p := by
  refine ⟨ok,?_⟩
  intro i f raw index pos read
  obtain ⟨good,_,_,_,_,_,t,_,d,start,_,atFn,_,body,_,_,_,_,_,frame,runs,unique⟩ := ok
  cases Option.some.inj (index.symm.trans start)
  cases Option.some.inj (pos.symm.trans atFn)
  cases Option.some.inj (read.symm.trans body)
  obtain ⟨es,seen,answers⟩ := track (replies good 32 d) f d 32
    (runs 32 d (Nat.le_refl _) (Nat.le_refl _)).1
  have visit : Trace p f raw t es := ⟨32,d,.inl seen⟩
  refine ⟨d,t,es,frame,answers,runs,?_,unique,?_⟩
  · intro n e more ticks
    obtain ⟨left,right⟩ := Calls.Mixed.stable p more ticks
    exact ⟨record_extends left ticks more seen,record_extends right ticks more seen⟩
  · intro u ys
    refine ⟨fun reached => deterministic reached visit,?_⟩
    rintro ⟨rfl,rfl⟩
    exact visit

/-- Even a trace from an unmonitored execution with arbitrary fuel
consists solely of admitted calls with true postconditions. -/
theorem Verified.answered (ok : Verified p) {i : Nat} {raw : List Schema.Stmt} {es : List Event}
    (index : p.entry = some i) (pos : p.fns[i]? = some f) (read : f.body = some raw)
    (ran : Trace p f raw t es) : MixedEntry.Finishes p f raw t ∧ Answers p es := by
  obtain ⟨_,_,_,_,answers,_,_,unique,only⟩ := ok.2 i f raw index pos read
  obtain ⟨rfl,rfl⟩ := (only _ _).mp ran
  exact ⟨(unique t).mpr rfl,answers⟩

#print axioms track
#print axioms replies
#print axioms history
#print axioms Verified.answered
end Makoto.S1.CoreVC.Native.Structured
