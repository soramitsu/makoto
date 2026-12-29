import HostCellParserDrive

/-! The same released frame body has both a total scalar proof and
    a call-free typing derivation. The former supplies the successful
    reference trace. The latter lets us transport its prefix to the
    worker, including the true return or the actual budget boundary. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Parser
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
set_option autoImplicit false
set_option maxHeartbeats 7500000
set_option maxRecDepth 8192

def localBody (p : Schema.Program) (f : Func) (code : Raw.Block) : Bool :=
  Calls.declared p f && match Static.block p f code (Static.begin f) with
  | some ⟨none,[]⟩ => true
  | _ => false

def initial (code : Raw.Block) : Cursor := ⟨Raw.start Raw.machine 20 code,[],0⟩

variable {p : Schema.Program} {x : Context} {f : Func} {code : Raw.Block}
    {xs : List Int} {bs : List UInt8} {t : Store}

theorem certified (same : ∀ q, Raw.Represents bs q ↔ q = p)
    (ok : EchoFrameInput.verified bs = true)
    (slot : p.fns[20]? = some f) (body : f.body = some code)
    (localOK : localBody p f code = true) (bytes : EchoParse.Bytes xs)
    (size : xs.length < 2^64)
    (resume : Calls.resume x.worker (some 22) []
      (number (EchoFrameInput.expected xs 4096) .Usize) = some t) :
    ∃ r, run p f (Raw.rank root.budget (real x (initial code)) + 1)
      (real x (initial code)) (active x (Goal.loaded f (EchoFrameInput.args xs 4096))) =
      some r ∧ Valid x t r := by
  obtain ⟨q,read,tests⟩ := (Option.any_eq_true ..).mp ok
  have decoded : Raw.decodeAll bs = some q := by
    simpa only [EchoModel.decode,Raw.decodeAll,Raw.decodeAt,Raw.packQuickEq] using read
  have eq := (same q).mp (Raw.represents decoded)
  subst q
  obtain ⟨entry,rows⟩ := Bool.and_eq_true_iff.mp tests
  rw [slot,Option.any_some] at entry
  have checked := (Bool.and_eq_true_iff.mp entry).1
  have params := (EchoFrameInput.signature checked).1
  have pass : EchoRows.verifySelected EchoRows.Frame.allRows bs 20 = true :=
    (Option.any_eq_true ..).mpr ⟨p,read,rows⟩
  obtain ⟨q,g,block,gs,repr,fn,got,finite,gen,_,⟨m,model⟩,valid⟩ := EchoRows.Frame.certified pass
  have eq := (same q).mp ((repr q).mpr rfl)
  subst q
  cases Option.some.inj (slot.symm.trans fn)
  cases Option.some.inj (body.symm.trans got)
  letI := m
  obtain ⟨decl,static⟩ := Bool.and_eq_true_iff.mp localOK
  have typed : Static.block p f code (Static.begin f) = some ⟨none,[]⟩ := by
    split at static
    · assumption
    · contradiction
  have plain : ∀ q ∈ f.params, q.mode ≠ .RefMut := by simp [params]
  obtain ⟨enough,ty,_⟩ := Calls.declaredParts decl
  obtain ⟨ad,pre⟩ := EchoFrameInput.ready (limit := 4096) checked bytes size (by decide)
  have leaf := Sequence.leafStart (c := initial code) ty enough plain finite body typed gen
    (valid model).1 (Goal.suits ad) pre rfl
  obtain ⟨q,g,block,rep,atFn,got,runs⟩ := EchoFrameInput.executes ok
  have eq := (same q).mp ((rep q).mpr rfl)
  subst q
  cases Option.some.inj (slot.symm.trans atFn)
  cases Option.some.inj (body.symm.trans got)
  obtain ⟨depth,steps,ref⟩ := runs xs 4096 bytes size (by decide) x.input
  let b : Raw.Budget := ⟨steps,depth⟩
  obtain ⟨out,success,value,_,ensured⟩ := ref b (by exact Nat.le_refl _) (by exact Nat.le_refl _)
    (Raw.rank b (initial code) + 1) (Nat.lt_succ_self _)
  obtain ⟨g,c,s,⟨deep,fn,start,_,prepared⟩,exec⟩ := Calls.opened success
  cases Option.some.inj (slot.symm.trans fn)
  have top : c = initial code := by simpa [Raw.beginAt,slot,body,initial] using start.symm
  subst c
  have first : s = Goal.loaded f (EchoFrameInput.args xs 4096) := (Calls.prepared prepared).1
  subst s
  have sync := Calls.bootSynced (input := x.input) (f := f)
    (m := Goal.loaded f (EchoFrameInput.args xs 4096)) deep start
  have view : Calls.viewsOf f = [0] := by simp [Calls.viewsOf,Calls.params,params]
  have boot (s : Store) : Calls.boot f 20 s b x.input = alone x b s := by
    simp [Calls.boot,alone,view,Calls.loansOf,Calls.mutsOf,Calls.params,params]
  rw [boot] at exec sync
  have clean : out.memory.live.store.retired = [] := by
    obtain ⟨g,_,_,r,begins,_,last,_,_,_,_,_,_,_,perm,_⟩ := ensured
    cases Option.some.inj (slot.symm.trans begins.2.1)
    have no : Calls.seen (Calls.viewsOf f) 0 (EchoFrameInput.args xs 4096) = [] := by
      simp [view,Calls.seen,EchoFrameInput.args,List.zipIdx_cons,number,Raw.Full.Value.owners,
        Raw.Full.Kind.owns]
    have counts := perm.length_eq
    rw [no,List.length_nil,List.length_append,List.length_append] at counts
    rw [last]
    change r.retired = []
    exact List.length_eq_zero_iff.mp (by omega)
  rw [← value] at resume
  exact simulate slot leaf sync exec clean resume (by change 27 ≤ 64; decide) (Nat.lt_succ_self _)

#print axioms certified
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Parser
