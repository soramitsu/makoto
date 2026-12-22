import CoreVCMixedTrace

/-! Every admitted scalar invocation has an unbounded derivation. The
contracts in its full ordered trace follow from the monitored run and
the all-input theorem. Uniqueness transfers them to all derivations. -/
namespace Makoto.S1.CoreVC.Native.FullTrace
open Bridge
open Entry (Event Answered)
open Calls (Site Answer readArgs)
open Calls.Mixed (dispatch decode iterate performOp)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

variable {p : Schema.Program} {f : Schema.Func} {s t : State}
  {code : List Schema.Stmt} {n d m : Nat} {run : Calls.Runner}

def Covered (p : Schema.Program) (run : Calls.Runner) : Prop :=
  ∀ {i args t x}, run i args = some (t,x) →
    ∃ g b, p.fns[i]? = some g ∧ body g = some b ∧ Admitted g b args ∧
      Answer g b args t x ∧ Good p (.block g b.stmts (initial args)) t

private theorem loop {sub : Calls.Mixed.Block} {w : Loop.Cycle}
    (ih : ∀ {stmts u v}, sub stmts u = some v → Good p (.block f stmts u) v)
    (done : iterate sub w d s = some t) :
    Good p (.instr f (.cycle w) s) t := by
  induction d generalizing s with
  | zero => contradiction
  | succ d next =>
    rw [iterate] at done
    obtain ⟨u,h,done⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨x,test,done⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨before,head,first⟩ := ih h
    split at done <;> rename_i cond
    · subst x
      change some u = some t at done
      cases done
      exact ⟨before,.stop head test,first⟩
    · obtain ⟨one,more⟩ := guard_ok done
      subst x
      obtain ⟨v,b,rest⟩ := Option.bind_eq_some_iff.mp more
      obtain ⟨inside,inner,mid⟩ := ih b
      obtain ⟨after,tail,last⟩ := next rest
      refine ⟨_,.again head test inner tail,?_⟩
      intro e mem
      rcases List.mem_append.mp mem with l|r
      · exact (List.mem_append.mp l).elim (first e) (mid e)
      · exact last e r

private theorem instr {sub : Calls.Mixed.Block} {op : Calls.Mixed.Op}
    (cover : Covered p run)
    (ih : ∀ {stmts u v}, sub stmts u = some v → Good p (.block f stmts u) v)
    (done : performOp run f d sub op s = some t) : Good p (.instr f op s) t := by
  cases op with
  | cycle w => exact loop ih done
  | basic a =>
    rw [performOp] at done
    cases a with
    | inr c =>
      rw [Calls.step,Calls.call] at done
      obtain ⟨args,seen,done⟩ := Option.bind_eq_some_iff.mp done
      obtain ⟨⟨u,x⟩,ran,done⟩ := Option.bind_eq_some_iff.mp done
      obtain ⟨k,found,done⟩ := Option.bind_eq_some_iff.mp done
      obtain ⟨fits,eq⟩ := guard_ok done
      cases eq
      obtain ⟨g,b,pos,read,adm,answer,es,subrun,good⟩ := cover ran
      refine ⟨_,.invoke seen pos read subrun answer.1 found fits,?_⟩
      intro e inList
      rcases List.mem_cons.mp inList with rfl|mem
      · exact ⟨g,b,pos,read,adm,answer⟩
      · exact good e mem
    | inl a =>
      cases a with
      | check e =>
        rw [Calls.step,perform] at done
        obtain ⟨ok,eq⟩ := guard_ok done
        cases eq
        exact ⟨[],.test ok,by simp⟩
      | write i k e a b =>
        rw [Calls.step,perform] at done
        obtain ⟨x,read,done⟩ := Option.bind_eq_some_iff.mp done
        obtain ⟨fit,eq⟩ := guard_ok done
        cases eq
        exact ⟨[],.store read fit,by simp⟩
      | branch e yes no =>
        rw [Calls.step,perform] at done
        obtain ⟨x,read,done⟩ := Option.bind_eq_some_iff.mp done
        obtain ⟨flag,ran⟩ := guard_ok done
        obtain ⟨es,subrun,good⟩ := ih ran
        exact ⟨es,.take read flag subrun,good⟩

theorem fromBlock (cover : Covered p run)
    (done : Calls.Mixed.execute run f d n code s = some t) :
    Good p (.block f code s) t := by
  induction n generalizing code s t with
  | zero => contradiction
  | succ n ih =>
    cases code with
    | nil =>
      cases done
      exact ⟨[],.empty,by simp⟩
    | cons a rest =>
      rw [Calls.Mixed.execute] at done
      obtain ⟨op,dec,done⟩ := Option.bind_eq_some_iff.mp done
      obtain ⟨u,h,tail⟩ := Option.bind_eq_some_iff.mp done
      obtain ⟨one,head,first⟩ := instr cover ih h
      obtain ⟨two,more,last⟩ := ih tail
      exact ⟨_,.next dec head more,fun e mem => (List.mem_append.mp mem).elim (first e) (last e)⟩

theorem covered (procs : MixedEntry.Procedures p) (m d : Nat) : Covered p (dispatch p m d) := by
  induction d with
  | zero => intro i args t x ran; contradiction
  | succ d ih =>
    intro i args t x ran
    have ok := ran
    rw [dispatch] at ok
    obtain ⟨g,pos,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨b,read,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨test,ok⟩ := guard_ok ok
    obtain ⟨idx,other,adm⟩ := Calls.Mixed.eligible_iff.mp test
    obtain ⟨u,exec,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨y,_,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    obtain ⟨b',seen,all⟩ := procs i g idx other pos
    cases Option.some.inj (seen.symm.trans read)
    obtain ⟨_,_,_,answer,_,determined⟩ := all args adm
    cases (determined _).mp ⟨m,d+1,.inl ran⟩
    exact ⟨g,b,pos,read,adm,answer,fromBlock ih exec⟩

theorem procedure (procs : MixedEntry.Procedures p) {i : Nat} {args : List Int} {b : Body}
    (idx : 5 ≤ i) (other : p.entry ≠ some i) (pos : p.fns[i]? = some f)
    (read : body f = some b) (adm : Admitted f b args) :
    ∃ t x es, Answer f b args t x ∧ (∀ e ∈ es, Answered p e) ∧
      ∀ u ys, Eval p (.block f b.stmts (initial args)) u ys ↔ u = t ∧ ys = es := by
  obtain ⟨b',seen,all⟩ := procs i f idx other pos
  cases Option.some.inj (seen.symm.trans read)
  obtain ⟨t,x,d,ans,ran,_⟩ := all args adm
  obtain ⟨_,_,pos',read',_,_,es,trace,good⟩ := covered procs 32 d ran
  cases Option.some.inj (pos'.symm.trans pos)
  cases Option.some.inj (read'.symm.trans read)
  exact ⟨t,x,es,ans,good,fun u ys => ⟨fun h => unique h trace,fun ⟨e,q⟩ => e ▸ q ▸ trace⟩⟩

def Complete (p : Schema.Program) : Prop :=
  MixedEntry.Procedures p ∧ ∃ i f raw t es,
    p.entry = some i ∧ p.fns[i]? = some f ∧ f.body = some raw ∧
    MixedEntry.UnitReturn raw ∧ Frame f t ∧ (∀ e ∈ es, Answered p e) ∧
    ∀ u ys, Eval p (.block f raw.dropLast (initial [])) u ys ↔ u = t ∧ ys = es

theorem entry (good : MixedEntry.Correct p) : Complete p := by
  obtain ⟨procs,i,f,raw,cs,d,t,_,start,pos,_,code,ret,_,_,frame,_,stable,_⟩ := good
  have done := (stable (max 32 cs.length) d (Nat.le_max_left ..) (Nat.le_max_right ..) (by omega)).1.1
  obtain ⟨es,trace,valid⟩ := fromBlock (covered procs _ _) done
  exact ⟨procs,i,f,raw,t,es,start,pos,code,ret,frame,valid,
    fun u ys => ⟨fun h => unique h trace,fun ⟨e,q⟩ => e ▸ q ▸ trace⟩⟩

theorem release {k : NativeProof.DirectAffineGoal.Kernel} {prelude : List UInt8}
    {pkg : Published.Package} (ok : MixedEntry.check k prelude pkg = true) :
    ∀ p, Windows.CoreBytes.Projected (Verify.packBytes pkg.core) Schema.decode p → Complete p :=
  fun p seen => entry ((MixedEntry.total ok).2 p seen)

#print axioms fromBlock
#print axioms covered
#print axioms procedure
#print axioms entry
#print axioms release
end Makoto.S1.CoreVC.Native.FullTrace
