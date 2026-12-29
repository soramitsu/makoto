import HostCellConstructorProgress

/-! Decode the scheduler permissions carried by the raw, shared
    and optional handles in the auxiliary frame. A cell issued for
    publication is non-consuming. Only a worker ticket is exclusive. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor
open Schema Raw.Full SharedCells
set_option autoImplicit false
set_option maxHeartbeats 4700000
set_option maxRecDepth 8192

open Tasks.Rights (RightsOf Add Keep)

abbrev WorkerTags := Nat → Nat → Tasks.Tag

def permit (h : Handle) : Tasks.Rights.Ticket := .cell h.id h.kind h.tag false

def readTicket (worker : Tasks.Tag) (ty : Schema.Ty) (v : Makoto.S1.Value) : Option Tasks.Rights.Ticket :=
  match ty,v with
  | .Task _,.task i => some (.worker i worker)
  | .Shared t,.shared w | .Option (.Shared t),.optional (some (.shared w)) =>
    (handle t w).map permit
  | _,_ => (handle ty v).map permit

def permits (p : Schema.Program) (tags : WorkerTags) {obs : Machine.Obs} : RightsOf (Node obs) :=
  fun q z => ∃ i f decl v,
    p.fns[q.data.host.calls.live.fid]? = some f ∧ f.locals[i]? = some decl ∧
    q.aux i = some v ∧ readTicket (tags q.data.host.calls.live.fid i) decl.ty v = some z

variable {p : Schema.Program} {b : Raw.Budget} {obs : Machine.Obs} {q : Node obs}
    {i t id : Nat} {r : Pool obs} {d : Request} {x : Wrap}

variable {tags : WorkerTags} {j : Nat} {z : Tasks.Rights.Ticket}

theorem recovered {h : Handle} {ty : Schema.Ty} {a : Makoto.S1.Value}
    (w : Nat) (ok : handle ty a = some h) : readTicket w ty a = some (permit h) := by
  unfold handle at ok
  split at ok <;> try contradiction
  all_goals cases ok; rfl

theorem issuedSlot (new : Ready p b q d) (tags : WorkerTags) (j : Nat) :
    permits p tags (registered p b q d j) (permit (ticket d j)) ∧
    Add (permits p tags) q (registered p b q d j) (permit (ticket d j)) := by
  obtain ⟨f,g,call,item⟩ := new.source
  obtain ⟨decl,slot,_,layout⟩ := item.layout
  have present := (new.atSlot j).1
  have rawOK : handle decl.ty (raw (ticket d j)) = some (ticket d j) := by
    have tag := item.valid.2
    cases k : d.cell.kind <;> rw [k] at layout tag
    · simp only [layout.1,raw,ticket,k,handle]
    · simp only [layout.1,raw,ticket,k,handle,tag.1]
  constructor
  · exact ⟨_,_,_,_,call.here,slot,present,recovered _ rawOK⟩
  rintro z ⟨i,u,w,v,here,localAt,atSlot,got⟩
  by_cases eq : i = d.atSite.dst
  · subst i
    cases Option.some.inj (here.symm.trans call.here)
    cases Option.some.inj (localAt.symm.trans slot)
    cases Option.some.inj (atSlot.symm.trans present)
    exact .inr (Option.some.inj (got.symm.trans (recovered _ rawOK)))
  · exact .inl ⟨i,u,w,v,here,localAt,by simpa only [registered,setSlot,if_neg eq] using atSlot,got⟩

#print axioms issuedSlot

theorem keeps (w : Verified p b q x) (tags : WorkerTags) (o : Heap.Oracle) :
    Keep (permits p tags) q (result p b q x o) := by
  obtain ⟨f,g,src,record,call,_,_,origin,_,_,rawOK,_,dest,_⟩ := w.call
  simp only [EchoShared.localTypes,List.all_cons,Bool.and_eq_true,List.all_nil,
    and_true,Option.any_eq_true,decide_eq_true_eq] at dest
  obtain ⟨dst,slot,_,ty⟩ := dest
  rintro z ⟨i,u,decl,v,here,localAt,atSlot,got⟩
  cases Option.some.inj (here.symm.trans call.here)
  by_cases eq : i = x.site.dst
  · subst i
    cases Option.some.inj (localAt.symm.trans slot)
    unfold result at atSlot
    rw [(publishedSlots (q := q) (o := o) (h := x.cell)
      (ctrl := next p b q) w.distinct).2.1] at atSlot
    cases Option.some.inj atSlot
    rw [ty] at got
    cases bit : o q.data.next with
    | false =>
      simp only [bit,Bool.false_eq_true,ite_false] at got
      contradiction
    | true =>
      simp only [bit,ite_true] at got
      change (handle src.ty (raw x.cell)).map permit = some z at got
      rw [rawOK,Option.map_some] at got
      cases got
      exact ⟨_,_,_,_,call.here,origin,w.prior,recovered _ rawOK⟩
  · by_cases e : i = x.src
    · simp [result,published,setSlot,e,w.distinct] at atSlot
    exact ⟨_,_,_,_,call.here,localAt,
      by simpa only [result,published,setSlot,if_neg eq,if_neg e] using atSlot,got⟩

#print axioms keeps
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor
