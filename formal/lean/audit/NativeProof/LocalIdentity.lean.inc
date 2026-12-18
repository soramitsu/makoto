import LocalReply

/-!
An allocator can reuse both the address and the extent of a released
payload. Recover its lifetime serial from the call selected by the
source of the saved bytes. Check the first byte only here. The origin
proof for the reply already identifies one source for all 24 bytes.
-/
namespace NativeProof.LocalIdentity
open LocalPlan (Row plan)
open LocalPorts (Data Samples argument result)
open LocalLive (Payload)
open TransferOrigin (Stream locate)
open TransferTrace (historyTo)
open ArenaTrace (Groups)
open Arena (Block Event State Good run empty)

def address (a : TransferRange.Sample) := a.src + (if a.kind = 3 then 24 else 0)

def owner (calls : Groups) (ts : Stream) (n p : Nat) : Option Nat := do
  let x ← locate calls ts n p
  let r ← plan[x.call]?
  return r.value

def agrees (calls : Groups) (ts : Stream) (n : Nat) : Bool :=
  match plan[n]? with
  | none => false
  | some r =>
    if r.kind = 3 ∨ r.kind = 4 then
      match ts[n]?.bind List.head? with
      | some a => decide (owner calls ts n (address a) = some r.prior)
      | none => false
    else true

def check (calls : Groups) (ts : Stream) :=
  (List.range plan.length).all (agrees calls ts)

variable {calls : Groups} {ts : Stream} {ls : List Samples} {fs : List PlainTrace.Frame}
  {n i j v d : Nat} {r q : Row} {ops : Data} {a : TransferRange.Sample}
  {s t : State} {es grants : List Event}

theorem serial (ok : check calls ts = true) (here : plan[n]? = some r)
    (hit : r.kind = 3 ∨ r.kind = 4) (data : ts[n]? = some ops) (first : ops[0]? = some a)
    (origin : locate calls ts n (address a) = some ⟨i,j,d⟩) (src : plan[i]? = some q) :
    q.value = r.prior := by
  have lt := (List.getElem?_eq_some_iff.mp here).1
  have found := List.all_eq_true.mp ok n (List.mem_range.mpr lt)
  have head : ops.head? = some a := by rw [List.head?_eq_getElem?, first]
  simp only [agrees, here, if_pos hit, data, Option.bind_some, head, decide_eq_true_eq] at found
  simpa [owner, origin, src] using found

-- Value storage is the last of the incoming grants. Growth, if any,
-- happens after this point. A zero descriptor consumes no grant.
def incoming (i : Nat) : Bool :=
  match plan[i]?, ArenaTrace.plan[i]? with
  | some src, some events =>
    if src.value = 0 then true else
      match events[src.start-1]? with
      | some (.grant p _) => decide (0 < src.start ∧ p = src.value)
      | _ => false
  | _, _ => false

theorem schedule : (List.range plan.length).all incoming = true := by decide +kernel

variable {cleanup : List Event} {xs : Samples} {f : PlainTrace.Frame}

theorem issued (accepted : ArenaTrace.full calls cleanup)
    (source : plan[i]? = some q) (atCall : calls[i]? = some grants) (nonempty : q.value ≠ 0) :
    ∃ k b, q.start = k+1 ∧ grants[k]? = some (.grant b) ∧ b.serial = q.value := by
  have lt := (List.getElem?_eq_some_iff.mp source).1
  have fact := List.all_eq_true.mp schedule i (List.mem_range.mpr lt)
  simp only [incoming, source, ← accepted.1, List.getElem?_map, atCall, Option.map_some,
    if_neg nonempty] at fact
  cases event : grants[q.start-1]? with
  | none => simp [event] at fact
  | some e =>
    cases e with
    | free b => simp [event, ArenaTrace.action] at fact
    | grant b =>
      simp only [event, Option.map_some, ArenaTrace.action, decide_eq_true_eq] at fact
      exact ⟨_, b, (Nat.sub_add_cancel fact.1).symm, event, fact.2⟩

def block (p v : Nat) : Block := ⟨p, v % 2^64, v / 2^128⟩

theorem live {p : Nat} (held : Payload s p v) (nonempty : p ≠ 0) : block p v ∈ s.live := by
  obtain ⟨b,mem,serial,addr,_,size,_⟩ := held.allocation nonempty
  rw [block, ← serial, addr, size]
  exact mem

theorem grant (accepted : ArenaTrace.full calls cleanup) (source : plan[i]? = some q)
    (atCall : calls[i]? = some grants) (ran : run s (grants.take q.start) = some t)
    (ok : Good t) (input : Payload t q.value v) (nonempty : q.value ≠ 0) :
    ∃ k, q.start = k+1 ∧ grants[k]? = some (.grant (block q.value v)) := by
  obtain ⟨k,b,time,event,serial⟩ := issued accepted source atCall nonempty
  obtain ⟨lt,atGrant⟩ := List.getElem?_eq_some_iff.mp event
  rw [time, List.take_succ_eq_append_getElem lt, atGrant, Arena.append,
    Option.bind_eq_some_iff] at ran
  obtain ⟨u,_,last⟩ := ran
  have active : b ∈ t.live := by
    simp only [run, Arena.step] at last
    split at last
    · cases Option.some.inj last
      exact List.mem_cons_self ..
    · contradiction
  have eq : b = block q.value v := by
    apply Classical.byContradiction
    intro ne
    exact (ok.separate b active _ (live input nonempty) ne).1 serial
  exact ⟨_, time, by rw [← eq]; exact event⟩

theorem supplied (seen : LocalTrace.Reached s grants q f ops xs) :
    ∃ sample mid, xs[1]? = some sample ∧ sample.site = 2 ∧ sample.tick = q.start ∧
      sample.words = [(argument xs).2] ∧ run s (grants.take q.start) = some mid ∧
      Good mid ∧ Payload mid q.value (argument xs).2 := by
  let step := LocalRoute.one 2 q.start 1 .value 0
  have position : (LocalRoute.program q)[1]? = some step := rfl
  obtain ⟨sample,found,site,tick,_,valid⟩ := LocalEdges.reached seen.live position
  obtain ⟨mid,ran,ok,snap⟩ := valid.reached
  obtain ⟨bits,hit,held,_⟩ := snap.fields 0 q.value rfl
  obtain ⟨lt,h1⟩ := List.getElem?_eq_some_iff.mp position
  obtain ⟨le,h2⟩ := List.getElem?_eq_some_iff.mp found
  have bound : 1 < ((LocalRoute.program q).zip xs).length := by rw [List.length_zip]; omega
  have point := seen.points.2 _ (List.getElem_mem bound)
  rw [List.getElem_zip, h1, h2] at point
  have words : sample.words = [(argument xs).2] := point.2.2.2.1
  rw [words] at hit
  have eq : (argument xs).2 = bits := Option.some.inj hit
  subst bits
  rw [← tick] at ran
  exact ⟨_,_,found,site.symm,tick.symm,words,ran,ok,held⟩

-- The interval includes the tail of the source call, every intervening
-- call, and exactly the target events preceding delivery to the caller.
def interval (calls : Groups) (i n : Nat) (grants es : List Event) (start finish : Nat) :=
  grants.drop start ++ ((calls.drop (i+1)).take (n-(i+1))).flatten ++ es.take finish

theorem timeline (earlier : i < n) (source : calls[i]? = some grants) (start finish : Nat) :
    historyTo calls n es finish =
      historyTo calls i grants start ++ interval calls i n grants es start finish := by
  obtain ⟨lt,hit⟩ := List.getElem?_eq_some_iff.mp source
  have splitAt : calls.take n = calls.take (i+1) ++ (calls.drop (i+1)).take (n-(i+1)) := by
    rw [← List.take_add, Nat.add_sub_of_le earlier]
  rw [historyTo, historyTo, interval, splitAt, List.take_succ_eq_append_getElem lt, hit,
    List.flatten_append, List.flatten_append, List.flatten_singleton]
  simp only [List.append_assoc, ← List.append_assoc (grants.take start) (grants.drop start),
    List.take_append_drop]

def Continuous (start : State) (gap grants : List Event) (q : Row) (v : Nat) : Prop :=
  (q.value = 0 ↔ v = 0) ∧
  (q.value ≠ 0 → (∃ k, q.start = k+1 ∧ grants[k]? = some (.grant (block q.value v))) ∧
    PlainPreserve.Keeps gap q.value) ∧
  ∀ k, ∃ mid, run start (gap.take k) = some mid ∧ Good mid ∧ Payload mid q.value v ∧
    (q.value ≠ 0 → block q.value v ∈ mid.live)

theorem continuous {start : State} {gap : List Event} (accepted : ArenaTrace.full calls cleanup)
    (source : plan[i]? = some q) (atCall : calls[i]? = some grants)
    (entry : run s (grants.take q.start) = some start) (ok : Good start)
    (input : Payload start q.value v) (ran : run start gap = some t)
    (output : Payload t q.value v) : Continuous start gap grants q v := by
  refine ⟨input.zero, ?_, ?_⟩
  · intro nonempty
    obtain ⟨b,active,id,_,_,_,size,_⟩ := output.allocation nonempty
    have resident : PlainLayout.Resident t PayloadFixture.bank q.value := ⟨b,active,id,size⟩
    exact ⟨grant accepted source atCall entry ok input nonempty, PlainPreserve.retains ok ran resident⟩
  · intro k
    obtain ⟨mid,reached,held⟩ := (LocalLive.through ok ran input output).2 k
    exact ⟨mid,reached,Arena.safe ok reached,held,live held⟩

-- Include the raw input, the transfer that installed it, the actual
-- argument cell and both ends of the interval in the same witness.
def Journey (calls : Groups) (ts : Stream) (ls : List Samples)
    (n : Nat) (r : Row) (es : List Event) (addr v : Nat) : Prop :=
  ∃ i j q grants ops a xs sample start,
    i < n ∧ plan[i]? = some q ∧ q.value = r.prior ∧ calls[i]? = some grants ∧
    ls[i]? = some xs ∧ (argument xs).2 = v ∧ xs[1]? = some sample ∧
    sample.site = 2 ∧ sample.tick = q.start ∧ sample.words = [v] ∧
    ts[i]? = some ops ∧ ops[j]? = some a ∧
    ((a.kind = 1 ∧ a.input = [(argument xs).1,v]) ∨ (a.kind = 2 ∧ a.input = [v])) ∧
    (∀ b : Nat, b < 24 →
      locate calls ts n (addr+b) = some ⟨i,j,b + (if a.kind = 1 then 24 else 0)⟩) ∧
    run empty (historyTo calls i grants q.start) = some start ∧
    historyTo calls n es r.finish =
      historyTo calls i grants q.start ++ interval calls i n grants es q.start r.finish ∧
    Continuous start (interval calls i n grants es q.start r.finish) grants q v

theorem journey (checked : LocalTrace.Verified calls fs ts ls)
    (accepted : ArenaTrace.full calls cleanup) (ids : check calls ts = true)
    (here : plan[n]? = some r) (hit : r.kind = 3 ∨ r.kind = 4)
    (data : ts[n]? = some ops) (first : ops[0]? = some a)
    (beforeCall : run empty (calls.take n).flatten = some s)
    (delivered : LocalReply.Delivered s es r xs v)
    (origin : LocalValues.FromCaller calls ts (ls.map argument) n (address a) v) :
    Journey calls ts ls n r es (address a) v := by
  obtain ⟨i,j,row,op,key,earlier,arg,rowAt,opAt,kind,_,route⟩ := origin
  obtain ⟨q,grants,f,inputs,before,source,atCall,_,atInput,prior,seen⟩ := checked i row rowAt
  have same := serial ids here hit data first (route 0 (by decide)) source
  rw [List.getElem?_map, atInput, Option.map_some] at arg
  have keys := congrArg Prod.fst (Option.some.inj arg)
  have words : (argument inputs).2 = v := congrArg Prod.snd (Option.some.inj arg)
  obtain ⟨sample,start,found,site,tick,contents,entry,ok,active⟩ := supplied seen
  rw [words] at contents active
  obtain ⟨_,_,_,_,_,_,finish,exitAt,_,payload,_⟩ := delivered
  rw [← same] at payload
  have beginAt : run empty (historyTo calls i grants q.start) = some start := by
    rw [historyTo, Arena.append, prior, Option.bind_some, entry]
  have endAt : run empty (historyTo calls n es r.finish) = some finish := by
    rw [historyTo, Arena.append, beforeCall, Option.bind_some, exitAt]
  have line := timeline (es := es) earlier atCall q.start r.finish
  rw [line, Arena.append, beginAt, Option.bind_some] at endAt
  refine ⟨i,j,q,grants,row,op,inputs,sample,start,earlier,source,same,atCall,atInput,words,
    found,site,tick,contents,rowAt,opAt,?_,route,beginAt,line,
    continuous accepted source atCall entry ok active endAt payload⟩
  rw [keys]
  exact kind

def Verified (calls : Groups) (ts : Stream) (ls : List Samples) : Prop :=
  ∀ n r, plan[n]? = some r → (r.kind = 3 ∨ r.kind = 4) →
    ∃ s es ops xs a v, calls[n]? = some es ∧ ts[n]? = some ops ∧ ls[n]? = some xs ∧
      run empty (calls.take n).flatten = some s ∧ ops[0]? = some a ∧
      (a.kind = 3 ∨ a.kind = 5) ∧ a.output[if a.kind = 3 then 1 else 0]? = some v ∧
      result xs = some [v] ∧ LocalReply.Delivered s es r xs v ∧
      Journey calls ts ls n r es (address a) v

theorem verify (checked : LocalTrace.Verified calls fs ts ls)
    (reply : LocalReply.Verified calls ts ls) (accepted : ArenaTrace.full calls cleanup)
    (ids : check calls ts = true) : Verified calls ts ls := by
  intro n r here hit
  obtain ⟨s,es,ops,xs,_,callAt,data,locals,ran,_,_,answer⟩ := reply n r here
  rw [LocalReply.Answer, if_pos hit] at answer
  obtain ⟨a,v,first,kind,out,cell,delivered,origin⟩ := answer
  exact ⟨s,es,ops,xs,a,v,callAt,data,locals,ran,first,kind,out,cell,delivered,
    journey checked accepted ids here hit data first ran delivered origin⟩

run_cmd do
  checkNativeProofAxioms ``serial
  checkNativeProofAxioms ``schedule
  checkNativeProofAxioms ``issued
  checkNativeProofAxioms ``live
  checkNativeProofAxioms ``grant
  checkNativeProofAxioms ``supplied
  checkNativeProofAxioms ``timeline
  checkNativeProofAxioms ``continuous
  checkNativeProofAxioms ``journey
  checkNativeProofAxioms ``verify

end NativeProof.LocalIdentity
