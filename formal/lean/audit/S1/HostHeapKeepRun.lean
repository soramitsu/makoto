import HostHeapKeepEdge

/-! The value copied at return is the same integer that was present at
    the head of the block, for either outcome of each allocation. -/
namespace Makoto.S1.HostReserve.StaticBox.Keep
open Schema Raw Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {obs : Obs} {p : Schema.Program} {f : Func} {s : Memory obs}
  {b : Budget} {c : Config Window} {x : Window} {code : Block}
  {args : List Full.Value} {st : Static.St} {fuel j : Nat} {v : Int} {ty : IntTy}

def finalCopy (p : Schema.Program) (f : Func) (j : Nat) (st : Static.St) : StmtKind → Bool
  | .Return (some (.Copy l)) =>
    j == l && Series.finish p f st (.Return (some (.Copy l))) == some 1
  | _ => false

def scan (p : Schema.Program) (f : Func) (j : Nat) (st : Static.St) : Block → Bool
  | [] => false
  | stmt :: rest =>
    if rest.isEmpty then finalCopy p f j st stmt.kind else
      Calls.gentle f stmt.kind && decide (j ∉ Calls.touched stmt.kind) &&
        (edge p f st stmt.kind).any fun u => scan p f j u rest

private theorem answer {m : Calls.State}
    (active : p.fns[m.live.fid]? = some f) (root : m.saved = [])
    (stored : m.live.store.locals[j]? = some (number v ty))
    (w : Effects.World) (rs : Machine.Tape obs) :
    Machine.perform p ⟨m,w,rs⟩ (.Return (some (.Copy j))) =
      .ok {data := ⟨m,w,rs⟩,result := some (number v ty)} := by
  have read : readOperand m.live.store (.Copy j) = some (number v ty,m.live.store) := by
    simp [readOperand,load,locate,stored,resolve,Full.get,number,Full.Value.every,filled,
      Full.Value.owners,Kind.owns,guard]
  simp only [Machine.perform,Machine.marked,Bool.false_eq_true,ite_false,Calls.perform,
    active,Calls.touched,Calls.moved,List.all_nil,must,require,ite_true,bind,Except.bind,
    read,Calls.answer,root]
  rw [← root]
  rfl

theorem run
    (decl : Calls.declared p f = true) (standing : Calls.Stands p f s.host.calls.live)
    (live : StaticSite.Frame p f (Calls.viewsOf f) st s.host.calls)
    (long : Calls.Sized p f (Calls.sizes args) s.host.calls.live.store)
    (bottom : s.host.calls.saved = []) (alone : c.saved = [])
    (top : c.live.stack = [.block x]) (pos : machine.rest x = code)
    (ok : scan p f j st code = true) (stored : s.host.calls.live.store.locals[j]? = some (number v ty))
    (time : c.ticks+code.length ≤ b.steps) (enough : code.length ≤ fuel)
    (stock : fuel ≤ s.stock.length) (oracle : Oracle) :
    ∃ out, drive machine (HostReserve.engine obs oracle) p f b fuel c s = .success out ∧
      out.state.ticks = c.ticks + code.length ∧ out.history.length = code.length ∧
      out.memory.host.world = s.host.world ∧ out.memory.host.tape = s.host.tape ∧
      out.value = number v ty ∧
      out.memory.host.calls.live.store.locals[j]? = some (number v ty) := by
  induction code generalizing x c s st fuel with
  | nil => simp [scan] at ok
  | cons stmt rest ih =>
    obtain ⟨op,site,loc⟩ := stmt
    obtain ⟨next,found,after⟩ := Series.head pos
    rw [scan] at ok
    split at ok
    · rename_i empty
      simp only [List.isEmpty_iff] at empty
      rw [empty] at time enough ⊢
      change finalCopy p f j st op = true at ok
      unfold finalCopy at ok
      split at ok <;> try contradiction
      simp only [Bool.and_eq_true,beq_iff_eq,Series.finish,Option.bind_eq_bind,
        Option.bind_eq_some_iff,Static.guarded] at ok
      obtain ⟨rfl,_,quiet,done,leave,_⟩ := ok
      obtain ⟨out,val,ret,shape,finish,_⟩ := StaticFlow.declaredReturn
        (root := ⟨f,args⟩) rfl long decl live standing bottom quiet leave s.host.world s.host.tape
      have copy := answer (m := s.host.calls) live.active bottom stored s.host.world s.host.tape
      rw [copy] at ret
      have eq : s.host.calls.live.store = out :=
        congrArg (fun d : Machine.Change obs => d.data.calls.live.store) (Except.ok.inj ret)
      have value : some (number v ty) = some val :=
        congrArg (fun d : Machine.Change obs => d.result) (Except.ok.inj ret)
      subst out
      cases value
      have retStep : HostReserve.perform oracle p s (.Return (some (.Copy j))) =
          .ok {data := s,result := some (number v ty)} := by
        change HostBox.ordinary s (Machine.perform p ⟨_,s.host.world,s.host.tape⟩ _) = _
        rw [copy]
        rfl
      cases fuel with
      | zero => simp at enough
      | succ n =>
        exact ⟨_,lastStep top found time alone retStep shape finish f n,rfl,rfl,rfl,rfl,rfl,stored⟩
    · simp only [Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true] at ok
      obtain ⟨⟨quiet,other⟩,u,checked,following⟩ := ok
      rw [List.length_cons] at time enough
      cases fuel with
      | zero => omega
      | succ n =>
        obtain ⟨t,step,frame,fixed,same,cost,plan⟩ :=
          progress live (Calls.declaredParts decl).2.1 (by omega) checked quiet other oracle
        let d := Stack.resume c next [] 1
        have event : Raw.step machine p b {} c = ⟨.next,.running,d⟩ := by
          rw [Static.fetched' top found (by omega) rfl,plan]
          rfl
        have active : Calls.Stands p f (commit s t).host.calls.live :=
          ⟨standing.fn,standing.views,standing.back⟩
        have later : d.ticks+rest.length ≤ b.steps := by change c.ticks+1+_ ≤ _; omega
        have supply : n ≤ (commit s t).stock.length := by change n ≤ t.stock.length; omega
        obtain ⟨out,result,ticks,hist,world,tape,equal,kept⟩ :=
          ih (s := commit s t) (c := d) active frame (long.fixed fixed) bottom alone rfl after following
            (same.trans stored) later (by omega) supply
        rw [Stack.proceed top found (by omega) step frame.shape event,result]
        refine ⟨_,rfl,?_,?_,world,tape,equal,kept⟩
        · change out.state.ticks = c.ticks+(rest.length+1)
          change out.state.ticks = c.ticks+1+rest.length at ticks
          omega
        · exact congrArg Nat.succ hist

#print axioms run
end Makoto.S1.HostReserve.StaticBox.Keep
