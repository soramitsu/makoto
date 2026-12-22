import CoreVCMixedStructuredTrace

/-! The transition function consumes one item of a control stack. It
has no fuel, contract, ranking or proof inputs. The big-step derivation
supplies a finite bound and validates every push and pop, including
those of calls made in loop heads. -/
namespace Makoto.S1.CoreVC.Native.Machine
open Bridge Entry FullTrace
open Calls (Site Answer readArgs)
open Calls.Mixed (decode)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

inductive Task where
  | block (f : Schema.Func) (code : List Schema.Stmt)
  | instr (f : Schema.Func) (op : Calls.Mixed.Op)
  | decideLoop (f : Schema.Func) (w : Loop.Cycle)
  | restore (f : Schema.Func) (c : Site) (caller : State) (args : List Int) (b : Body)

structure Config where
  stack : List Task
  frame : State

inductive Label where
  | silent
  | push (target : Nat) (args : List Int)
  | pop (event : Event)

def step (p : Schema.Program) : Config → Option (Label × Config)
  | ⟨[],_⟩ => none
  | ⟨.block _ [] :: l,s⟩ => some (.silent,⟨l,s⟩)
  | ⟨.block f (a :: tail) :: l,s⟩ => do
    let op ← decode f a
    return (.silent,⟨.instr f op :: .block f tail :: l,s⟩)
  | ⟨.instr _ (.basic (.inl (.write i k e _ _))) :: l,s⟩ => do
    let x ← eval s none e
    guard (k.fits x)
    return (.silent,⟨l,Bridge.set s i x⟩)
  | ⟨.instr _ (.basic (.inl (.check e))) :: l,s⟩ => do
    guard ((← eval s none e) = 1)
    return (.silent,⟨l,s⟩)
  | ⟨.instr f (.basic (.inl (.branch e yes no))) :: l,s⟩ => do
    let x ← eval s none e
    guard (x = 0 ∨ x = 1)
    return (.silent,⟨.block f (if x = 1 then yes else no) :: l,s⟩)
  | ⟨.instr f (.basic (.inr c)) :: l,s⟩ => do
    let args ← readArgs f s c.args
    let g ← p.fns[c.target]?
    let b ← body g
    return (.push c.target args,
      ⟨.block g b.stmts :: .restore f c s args b :: l,initial args⟩)
  | ⟨.restore f c saved args b :: l,s⟩ => do
    let v ← eval s none b.result
    let k ← slot f c.dst
    guard (k.fits v)
    return (.pop ⟨c.target,args,s,v⟩,⟨l,Bridge.set saved c.dst v⟩)
  | ⟨.instr f (.cycle w) :: l,s⟩ =>
    some (.silent,⟨.block f w.head :: .decideLoop f w :: l,s⟩)
  | ⟨.decideLoop f w :: l,s⟩ => do
    let x ← eval s none w.test
    if x = 0 then return (.silent,⟨l,s⟩)
    guard (x = 1)
    return (.silent,⟨.block f w.body :: .instr f (.cycle w) :: l,s⟩)

def Valid (p : Schema.Program) : Label → Prop
  | .silent => True
  | .push i args => ∃ g b, p.fns[i]? = some g ∧ body g = some b ∧ Admitted g b args
  | .pop e => Answered p e

inductive Finishes (p : Schema.Program) (t : State) : Config → Nat → Prop where
  | halted : Finishes p t ⟨[],t⟩ 0
  | next {c e d n} : step p c = some (e,d) → Valid p e → Finishes p t d n →
      Finishes p t c (n+1)

variable {p : Schema.Program} {t u : State} {c d : Config} {e : Label} {n m : Nat}

def Safe (p : Schema.Program) (t : State) (c : Config) := ∃ n, Finishes p t c n

theorem before (h : step p c = some (e,d)) (v : Valid p e) (s : Safe p t d) :
    Safe p t c := by
  obtain ⟨n,fin⟩ := s
  exact ⟨_,.next h v fin⟩

def start : Work → List Task → Config
  | .block f code s,l => ⟨.block f code :: l,s⟩
  | .instr f op s,l => ⟨.instr f op :: l,s⟩

theorem resume {w : Work} {events : List Event} (ev : Eval p w u events)
    (ok : ∀ a ∈ events, Answered p a) (l : List Task)
    (done : Safe p t ⟨l,u⟩) : Safe p t (start w l) := by
  induction ev generalizing l with
  | empty => exact before (e := .silent) rfl trivial done
  | next dec _ _ head tail =>
    have later := tail (fun a h => ok a (List.mem_append_right _ h)) l done
    have first := head (fun a h => ok a (List.mem_append_left _ h)) _ later
    exact before (e := .silent) (by simp [start,step,dec]) trivial first
  | store got fit =>
    exact before (e := .silent) (by simp [start,step,got,fit,guard]) trivial done
  | test got =>
    exact before (e := .silent) (by simp [start,step,got,guard]) trivial done
  | take got bit _ path =>
    exact before (e := .silent) (by simp [start,step,got,bit,guard]) trivial (path ok l done)
  | @invoke f g s a args x events c b k arg pos read _ ret dst fit call =>
    have answer := ok _ (List.mem_cons_self ..)
    have entered : Valid p (.push c.target args) := by
      obtain ⟨g',b',gs,bs,adm,_⟩ := answer
      exact ⟨_,_,gs,bs,adm⟩
    have back : Safe p t ⟨.restore f c s args b :: l,a⟩ :=
      before (e := .pop ⟨c.target,args,a,x⟩)
        (by simp [step,ret,dst,fit,guard]) answer done
    have inner := call (fun a h => ok a (List.mem_cons_of_mem _ h)) _ back
    exact before (by simp [start,step,arg,pos,read]) entered inner
  | @stop f s a events w _ zero head =>
    have last : Safe p t ⟨.decideLoop f w :: l,a⟩ :=
      before (e := .silent) (by simp [step,zero]) trivial done
    exact before (e := .silent) rfl trivial (head ok _ last)
  | @again f s t' a v front mid after w _ one _ _ head body more =>
    have last := more (fun a h => ok a (List.mem_append_right _ h)) l done
    have inside := body (fun a h => ok a
      (List.mem_append_left _ (List.mem_append_right _ h))) _ last
    have test : Safe p t ⟨.decideLoop f w :: l,a⟩ :=
      before (e := .silent) (by simp [start,step,one,guard]) trivial inside
    exact before (e := .silent) rfl trivial
      (head (fun a h => ok a (List.mem_append_left _ (List.mem_append_left _ h))) _ test)

/-! Prefixes intentionally omit validity conditions and a final state. -/
inductive Prefix (p : Schema.Program) (c : Config) : Nat → Config → Prop where
  | nil : Prefix p c 0 c
  | snoc {j b d l} : Prefix p c j b → step p b = some (l,d) → Prefix p c (j+1) d

theorem consume (h : Finishes p t c n) (trace : Prefix p c m d) :
    ∃ k, n = m+k ∧ Finishes p t d k := by
  induction trace with
  | nil => exact ⟨n,(Nat.zero_add n).symm,h⟩
  | snoc _ edge ih =>
    obtain ⟨k,eq,ok⟩ := ih
    cases ok with
    | halted => contradiction
    | next eq' _ rest =>
      obtain ⟨_,_⟩ := Prod.mk.inj (Option.some.inj (edge.symm.trans eq'))
      subst_vars
      exact ⟨_,by omega,rest⟩

theorem run (h : Finishes p t c n) {orig : Config} (q : Prefix p orig m c) :
    Prefix p orig (m+n) ⟨[],t⟩ := by
  induction h generalizing m with
  | halted => exact q
  | next st _ _ ih =>
    rw [← Nat.add_assoc, Nat.add_right_comm]
    exact ih (.snoc q st)

def Total (p : Schema.Program) (c : Config) (t : State) : Prop :=
  ∃ n, Prefix p c n ⟨[],t⟩ ∧
    ∀ m d, Prefix p c m d →
      (m = n ∧ d = ⟨[],t⟩ ∧ step p d = none) ∨
      (m < n ∧ ∃ e b, step p d = some (e,b) ∧ Valid p e)

theorem progress (ok : Safe p t c) : Total p c t := by
  obtain ⟨n,h⟩ := ok
  refine ⟨n,by simpa using run h (.nil (c := c)),?_⟩
  intro m d path
  obtain ⟨k,eq,rest⟩ := consume h path
  cases rest with
  | halted => exact .inl ⟨eq.symm,rfl,rfl⟩
  | next edge good _ => exact .inr ⟨by omega,_,_,edge,good⟩

theorem terminal (h : Total p c t) (trace : Prefix p c m d) (last : step p d = none) :
    d = ⟨[],t⟩ := by
  obtain ⟨_,_,all⟩ := h
  rcases all m d trace with ⟨_,fin,_⟩|⟨_,_,_,edge,_⟩
  · exact fin
  · rw [last] at edge
    contradiction

theorem bounded (h : Total p c t) : ¬ ∀ n, ∃ d, Prefix p c n d := by
  obtain ⟨n,_,all⟩ := h
  intro inf
  obtain ⟨d,path⟩ := inf (n+1)
  rcases all _ _ path with ⟨eq,_⟩|⟨lt,_⟩ <;> omega

def EntryTotal (p : Schema.Program) : Prop :=
  ∃ i f raw t, p.entry = some i ∧ p.fns[i]? = some f ∧ f.body = some raw ∧
    MixedEntry.UnitReturn raw ∧ Frame f t ∧ Total p ⟨[.block f raw.dropLast],initial []⟩ t

theorem main (h : FullTrace.Complete p) : EntryTotal p := by
  obtain ⟨_,i,f,raw,t,es,start,pos,code,ret,typed,good,run⟩ := h
  exact ⟨i,f,raw,t,start,pos,code,ret,typed,
    progress (resume ((run t es).mpr ⟨rfl,rfl⟩) good [] ⟨0,.halted⟩)⟩

theorem procedure (h : FullTrace.Complete p) {f : Schema.Func} {b : Body}
    {i : Nat} {args : List Int} (idx : 5 ≤ i) (other : p.entry ≠ some i)
    (pos : p.fns[i]? = some f) (read : body f = some b) (adm : Admitted f b args) :
    ∃ t x, Answer f b args t x ∧ Total p ⟨[.block f b.stmts],initial args⟩ t := by
  obtain ⟨t,x,es,ans,good,ran⟩ := FullTrace.procedure h.1 idx other pos read adm
  exact ⟨t,x,ans,progress (resume ((ran t es).mpr ⟨rfl,rfl⟩) good [] ⟨0,.halted⟩)⟩

theorem release {k : NativeProof.DirectAffineGoal.Kernel} {prelude : List UInt8}
    {pkg : Published.Package}
    (ok : Structured.Replay.check k prelude pkg = true ∨ MixedEntry.check k prelude pkg = true) :
    (∃ p, Windows.CoreBytes.Projected (Verify.packBytes pkg.core) Schema.decode p) ∧
    ∀ p, Windows.CoreBytes.Projected (Verify.packBytes pkg.core) Schema.decode p →
      FullTrace.Complete p ∧ EntryTotal p := by
  cases ok with
  | inl yes =>
    obtain ⟨existsProg,all⟩ := FullTrace.whole yes
    exact ⟨existsProg,fun p seen => ⟨(all p seen).2.2,main (all p seen).2.2⟩⟩
  | inr yes =>
    exact ⟨(MixedEntry.total yes).1,fun p seen =>
      ⟨FullTrace.release yes p seen,main (FullTrace.release yes p seen)⟩⟩

#print axioms resume
#print axioms consume
#print axioms run
#print axioms progress
#print axioms terminal
#print axioms bounded
#print axioms main
#print axioms procedure
#print axioms release
end Makoto.S1.CoreVC.Native.Machine
