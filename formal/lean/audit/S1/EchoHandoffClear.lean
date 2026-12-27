import EchoHandoffControl

/-! A successful receive round cannot introduce tickets. The status slot
    remains suitable for the next read, even after the counter resets. -/

namespace Makoto.S1.Raw.Full.Goal.EchoHandoff
open Schema HostLive HostBuffers
open EchoReceive (Free InputsOK put putOther Caller Trace)
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {m : Calls.State} {s t : Store}
  {u n i : Nat} {fd : Int} {bs : Host.Bytes} {r : Host.Reply}
  {obs : Machine.Obs} {w w' : Effects.World} {rs rs' : Machine.Tape obs}
variable {k : StmtKind} {rv : Schema.Rvalue} {o : Schema.Operand} {v : Full.Value}
    {d : Full.Change} {q : Schema.Place} {x y : Machine.Memory obs} {a : Advice}

private def plainValue : Schema.Rvalue → Bool
  | .Use o | .Cast o .. => stays o
  | .Binary _ l r => stays l && stays r
  | _ => false

private def plain : StmtKind → Bool
  | .Let _ rv => plainValue rv
  | .Assign _ o | .If o .. => stays o
  | _ => false

private theorem read (quiet : stays o = true) (ok : readOperand s o = some (v,t)) :
    t = s := by
  cases o <;> try contradiction
  all_goals
    simp only [readOperand,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at ok
  · obtain ⟨_,_,_,_,_,rfl⟩ := ok
    rfl
  · obtain ⟨_,_,_,rfl⟩ := ok
    rfl

private theorem computed (quiet : plainValue rv = true) (ok : compute s rv = .ok (v,t)) :
    t = s := by
  cases rv <;> try contradiction
  all_goals simp only [compute,bindOk,mustOk,pureOk,Prod.mk.injEq] at ok
  case Use => exact read quiet ok
  case Binary =>
    obtain ⟨⟨_,_⟩,one,⟨_,_⟩,two,_,_,_,rfl⟩ := ok
    simp only [plainValue,Bool.and_eq_true] at quiet
    exact (read quiet.2 two).trans (read quiet.1 one)
  case Cast =>
    obtain ⟨⟨_,_⟩,one,done⟩ := ok
    split at done <;> try contradiction
    rename_i same
    cases same
    simp only [bindOk,pureOk,Prod.mk.injEq] at done
    obtain ⟨_,_,_,rfl⟩ := done
    exact read quiet one

private theorem assigned (ok : Full.assign s q v = some t) : t.tickets ⊆ s.tickets := by
  simp only [Full.assign,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,_,_,_,stored⟩ := ok
  obtain ⟨_,rfl⟩ := Static.replaced stored
  exact fun _ mem => (List.mem_filter.mp mem).1

private theorem plainTickets (quiet : plain k = true) (ok : Calls.inside f s k = .ok d) :
    d.data.tickets ⊆ s.tickets := by
  cases k <;> try contradiction
  case Let =>
    simp only [Calls.inside,Full.perform,bindOk,mustOk,pureOk] at ok
    obtain ⟨⟨_,_⟩,made,_,stored,rfl⟩ := ok
    cases computed quiet made
    exact assigned stored
  case Assign =>
    simp only [Calls.inside,Calls.write,bindOk,mustOk,pureOk,reqOk] at ok
    obtain ⟨_,_,⟨_,_⟩,one,_,stored,rfl⟩ := ok
    cases read quiet one
    exact assigned stored
  case If =>
    simp only [Calls.inside,Full.perform,Full.branch,bindOk,mustOk] at ok
    obtain ⟨⟨_,_⟩,one,done⟩ := ok
    cases read quiet one
    split at done <;> try contradiction
    rename_i same
    cases same
    cases done
    exact List.Subset.refl _

structure Keeps (s t : Store) : Prop where
  tickets : t.tickets ⊆ s.tickets
  status : available s 11 = true → available t 11 = true

theorem Keeps.clear {j : Nat} {dest : Option Nat} (keep : Keeps s t)
    (ok : HostLive.clear s j dest = true) : HostLive.clear t j dest = true :=
  List.all_eq_true.mpr fun x mem => List.all_eq_true.mp ok x (keep.tickets mem)

private theorem localStep {c : Calls.State} {z : Calls.Change} (quiet : plain k = true)
    (far : 11 ∉ Calls.touched k) (ok : Calls.perform p c k = .ok z) :
    Keeps c.live.store z.data.live.store := by
  rw [Calls.perform,bindOk] at ok
  obtain ⟨f,_,go⟩ := ok
  rw [bindOk] at go
  obtain ⟨_,_,go⟩ := go
  cases k <;> try contradiction
  all_goals
    simp only [bindOk,pureOk] at go
    obtain ⟨out,ran,rfl⟩ := go
    refine ⟨plainTickets quiet ran,?_⟩
    change available c.live.store 11 = true → available out.data 11 = true
    unfold available
    rw [(Calls.insideSame far ran).2]
    exact id

private theorem statusStep {out : Store}
    (ok : HostLive.step p f EchoReceive.kind obs s w r = some (out,w')) : Keeps s out := by
  cases ready : prepare p f s EchoReceive.kind with
  | none => simp [HostLive.step,ready] at ok
  | some a =>
    have store := (HostLive.safe ready ok).store
    obtain ⟨args,call,_⟩ := (prepared ready).arguments
    have eq : a.dst = 11 := by
      simp only [EchoReceive.kind,StmtKind.Call.injEq,Option.some.injEq] at call
      exact call.1.symm
    refine ⟨by rw [store.tickets]; exact List.Subset.refl _,fun _ => ?_⟩
    unfold available
    rw [← eq,store.status]
    rfl

private def steady (p : Schema.Program) (k : StmtKind) : Prop :=
  (plain k = true ∧ 11 ∉ Calls.touched k) ∨
  (k = EchoReceive.kind ∧ Machine.marked p k = true)

private theorem step (ok : Machine.perform p x k = .ok ⟨y,a,none⟩) (steady : steady p k) :
    Keeps x.calls.live.store y.calls.live.store := by
  rw [Machine.perform] at ok
  split at ok
  · rename_i marked
    rcases steady with ⟨plain,_⟩ | ⟨rfl,_⟩
    · cases k <;> contradiction
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i _ _ ran
    cases ok
    exact statusStep ran
  · rename_i unmarked
    obtain ⟨quiet,far⟩ := steady.resolve_right fun h => unmarked h.2
    cases call : Calls.perform p x.calls k with
    | error => rw [call] at ok; contradiction
    | ok d =>
      rw [call,Machine.ordinary] at ok
      have e := congrArg (fun q : Machine.Change obs => q.data.calls.live.store) (Except.ok.inj ok)
      change d.data.live.store = y.calls.live.store at e
      rw [← e]
      exact localStep quiet far call

theorem Keeps.types (keep : Keeps s t) (ok : TicketTypes f s) : TicketTypes f t :=
  fun x member => ok x (keep.tickets member)

theorem Keeps.next (keep : Keeps s t) (input : InputsOK s fd bs u) :
    available t 11 = true ∧ HostLive.clear t 11 (some 4) = true ∧
      (HostLive.clear s 33 none = true → HostLive.clear t 33 none = true) :=
  ⟨keep.status input.slot,keep.clear input.tickets,keep.clear⟩

theorem Keeps.trans {z : Store} (left : Keeps s t) (right : Keeps t z) : Keeps s z :=
  ⟨right.tickets.trans left.tickets,fun h => right.status (left.status h)⟩

private theorem traceKeeps {actions : List (Nat × StmtKind × Advice)}
    (ran : Trace p actions x y) (all : ∀ op ∈ actions, steady p op.2.1) :
    Keeps x.calls.live.store y.calls.live.store := by
  induction ran with
  | done => exact ⟨List.Subset.refl _,id⟩
  | step first _ ih =>
    exact (step first (all _ (.head _))).trans (ih fun _ mem => all _ (.tail _ mem))

private theorem marked (decl : EchoReceive.declared p f = true) :
    Machine.marked p EchoReceive.kind = true := by
  simp only [EchoReceive.declared,Bool.and_eq_true,Option.any_eq_true,decide_eq_true_eq] at decl
  obtain ⟨_,g,found,⟨op,_⟩,_⟩ := decl
  simp [Machine.marked,EchoReceive.kind,found,(HostDispatch.metadataIff.mp op).1]

variable {frame sender : Func} {b : EchoStart.Body} {next : Span}
    {sp : EchoFrameCall.Spans} {inner : Inner}

private theorem pathSafe (decl : EchoReceive.declared p f = true) :
    ∀ op ∈ path next, steady p op.2.1 := by
  intro op mem
  simp only [path,EchoReceive.path,EchoReceive.beginOps,EchoReceive.continueOps,
    Bool.false_eq_true,ite_false,ops,List.map_cons,List.map_nil,List.cons_append,
    List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact .inr ⟨rfl,marked decl⟩ | exact .inl ⟨rfl,by first | decide | change 11 ∉ ([] : List Nat); decide⟩

theorem Bridge.receiveKeeps (point : Bridge p f frame sender b next sp inner)
    (ran : Trace p (path next) x y) : Keeps x.calls.live.store y.calls.live.store :=
  traceKeeps ran (pathSafe point.worker.receive.types)

theorem Bridge.roundKeeps (point : Bridge p f frame sender b next sp inner)
    (ran : Trace p (EchoStart.roundOps b.loop.breakSpan u ++ path next)
      ⟨Machine.put m (EchoStart.guarded s n),w,rs⟩ ⟨Machine.put m t,w',rs'⟩) : Keeps s t := by
  have guard : Keeps s (EchoStart.guarded s n) := by
    refine ⟨fun _ mem => (List.mem_filter.mp mem).1,?_⟩
    unfold available EchoStart.guarded
    rw [putOther (by decide : 7 ≠ 11)]
    exact id
  refine guard.trans (traceKeeps ran ?_)
  intro op mem
  rcases List.mem_append.mp mem with left | right
  · simp only [EchoStart.roundOps,List.mem_cons,List.not_mem_nil,or_false] at left
    rcases left with rfl|rfl|rfl|rfl
    all_goals exact .inl ⟨rfl,by first | decide | change 11 ∉ ([] : List Nat); decide⟩
  · exact pathSafe point.worker.receive.types op right

theorem Bridge.roundClear (point : Bridge p f frame sender b next sp inner)
    (active : m.live.fid = 7) (views : m.live.views = [])
    (input : EchoStart.Round s fd bs u n) (wide : 32 < s.locals.length)
    (room : n < 1000000) (space : u < 4096) (w : Effects.World) (rs : Machine.Tape obs)
    (yes : 0 < (rs 0 (EchoReceive.site fd bs u)).val.status) :
    let a := EchoReceive.site fd bs u
    let r := (rs 0 a).val
    0 < a.call.n ∧
    prepare p f (EchoReceive.space (EchoStart.tested s u n) u) EchoReceive.kind = some a ∧
    ∃ t, Trace p (EchoStart.roundOps b.loop.breakSpan u ++ path next)
      ⟨Machine.put m (EchoStart.guarded s n),w,rs⟩
      ⟨Machine.put m t,Host.charge a.call.op w,Machine.tail rs⟩ ∧
      Opened s t fd bs u (n+1) r ∧ available t 11 = true ∧
      HostLive.clear t 11 (some 4) = true ∧ (HostLive.clear s 33 none = true → HostLive.clear t 33 none = true) ∧
      (TicketTypes f s → TicketTypes f t) := by
  obtain ⟨positive,prepared,t,run,h⟩ :=
    point.round active views input wide room space w rs yes
  have keep := point.roundKeeps run
  obtain ⟨status,ready,close⟩ := keep.next input.toInputsOK
  exact ⟨positive,prepared,t,run,h,status,ready,close,keep.types⟩

#print axioms Bridge.roundClear
end Makoto.S1.Raw.Full.Goal.EchoHandoff
