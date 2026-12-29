import HostStep
import DataStaticModel

/-! A checked host call changes at most two whole locals. Neither a
    signed status nor a byte buffer can be used as a usize index.
    The only row that can change keeps its length. All existing
    tickets, index checks and variant facts therefore remain valid. -/
namespace Makoto.S1.HostLive.StaticWrite
open Schema Raw Full Static
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

def changed (dst : Nat) (slot : Option Nat) (i : Nat) : Bool :=
  i == dst || some i == slot

private def flags (xs : List Bool) (dst : Nat) (slot : Option Nat) (value : Bool) : List Bool :=
  xs.zipIdx.map fun (x,i) => if changed dst slot i then value else x

def after (st : St) (dst : Nat) (slot : Option Nat) : St :=
  { st with
    whole := flags st.whole dst slot true
    maybe := flags st.maybe dst slot false
    holes := st.holes.filter fun h => !changed dst slot h.1.localId }

variable {p : Schema.Program} {f : Func} {st : St} {s out : Store} {k : StmtKind}
  {a : Site} {t : Host.State} {i j dst root : Nat} {slot : Option Nat} {d : LocalDecl}
  {v x : Full.Value} {bs : Host.Bytes} {pi : List Nat} {q : List Schema.Proj}
  {obs : Host.Observe Inputs} {r : Host.Reply} {w u : Effects.World}

theorem width (st : St) (dst : Nat) (slot : Option Nat) :
    (after st dst slot).whole.length = st.whole.length ∧
    (after st dst slot).maybe.length = st.maybe.length := by
  simp [after,flags]

private theorem flagOther (xs : List Bool) (value : Bool) (far : changed dst slot i = false) :
    (flags xs dst slot value)[i]? = xs[i]? := by
  simp only [flags,List.getElem?_map,List.getElem?_zipIdx,Nat.zero_add]
  cases xs[i]? <;> simp [far]

theorem readyAfter (hit : changed dst slot i = true) (inside : i < st.whole.length) :
    (after st dst slot).ready ⟨i,[]⟩ = true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp [St.isWhole,after,flags,List.getElem?_zipIdx,List.getElem?_eq_getElem inside,hit]
  · apply List.all_eq_true.mpr
    intro h mem
    have notHit := (List.mem_filter.mp mem).2
    have other : h.1.localId ≠ i := by
      intro eq
      simp [eq,hit] at notHit
    simp [apart,other]

/-- Recording the two fresh roots can only add ready places. -/
theorem stillReady {q : Schema.Place} (ready : st.ready q = true) :
    (after st dst slot).ready q = true := by
  obtain ⟨full,holes⟩ := Bool.and_eq_true_iff.mp ready
  refine Bool.and_eq_true_iff.mpr ⟨?_,List.all_eq_true.mpr fun h inside =>
    List.all_eq_true.mp holes h (List.mem_filter.mp inside).1⟩
  simp only [St.isWhole,after,flags,List.getElem?_map,List.getElem?_zipIdx,Nat.zero_add] at *
  cases found : st.whole[q.localId]? with
  | none => simp [found] at full
  | some b =>
    simp [found] at full
    simp [full]

theorem ownerFreeAfter (hit : changed dst slot i = true) (inside : i < st.maybe.length) :
    (after st dst slot).may i = false := by
  simp [St.may,after,flags,List.getElem?_zipIdx,List.getElem?_eq_getElem inside,hit]

private theorem resultType (ok : resultSlot f dst = true) :
    ∃ d, f.locals[dst]? = some d ∧ d.ty = .Int .I64 := by
  unfold resultSlot at ok
  split at ok <;> try contradiction
  rename_i d decl
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨d,decl,ok.1.1.2⟩

private theorem unchanged (wrote : Written s a.dst a.slot a.old t out)
    (far : changed a.dst a.slot i = false) : out.locals[i]? = s.locals[i]? := by
  simp only [changed,Bool.or_eq_false_iff,beq_eq_false_iff_ne] at far
  exact wrote.other i far.1 (Ne.symm far.2)

private theorem assigned (wrote : Written s a.dst a.slot a.old t out)
    (hit : changed a.dst a.slot i = true) (loc : out.locals[i]? = some v) :
    v.live = true ∧ v.owners = [] := by
  simp only [changed,Bool.or_eq_true,beq_iff_eq] at hit
  rcases hit with rfl | buf
  · rw [wrote.status] at loc
    cases loc
    exact ⟨wrote.statusLive,by simp [number,Full.Value.owners,Kind.owns]⟩
  · rw [wrote.buffer _ buf.symm] at loc
    cases loc
    exact ⟨wrote.bufferLive,encodeOwners _⟩

private theorem declared (model : Models p f st s) (ready : Ready p f s k (readArg p f s) a)
    (wrote : Written s a.dst a.slot a.old t out) (loc : out.locals[i]? = some v)
    (decl : f.locals[i]? = some d) : Has p true d.ty v := by
  by_cases hit : changed a.dst a.slot i = true
  · simp only [changed,Bool.or_eq_true,beq_iff_eq] at hit
    rcases hit with rfl | slot
    · obtain ⟨_,found,ty⟩ := resultType ready.destination
      rw [decl] at found
      cases found
      rw [wrote.status] at loc
      cases loc
      rw [ty]
      exact widen (wrote.statusHas p)
    · obtain ⟨_,bound,_,found,_,ty⟩ := priorBuffer ready slot.symm
      rw [decl] at found
      cases found
      rw [wrote.buffer _ slot.symm] at loc
      cases loc
      rcases ty with ty | ty
      · rw [ty]
        exact widen (wrote.sliceHas p bound)
      · rw [ty]
        exact widen (wrote.arrayHas p)
  · rw [unchanged wrote (Bool.eq_false_iff.mpr hit)] at loc
    exact model.typed _ _ _ loc decl

/-- Equality of all index lookup results, even at the changed slots. -/
theorem agree (model : Models p f st s) (ready : Ready p f s k (readArg p f s) a)
    (wrote : Written s a.dst a.slot a.old t out) (i : Nat) : Agree s out i := by
  refine ⟨?_,fun ticket _ => by rw [wrote.tickets]⟩
  by_cases hit : changed a.dst a.slot i = true
  · simp only [changed,Bool.or_eq_true,beq_iff_eq] at hit
    rcases hit with rfl | slot
    · obtain ⟨v,loc,_⟩ := ready.vacant
      obtain ⟨d,decl,ty⟩ := resultType ready.destination
      have has := model.typed _ _ _ loc decl
      rw [ty] at has
      cases has <;> simp [Store.nat,loc,wrote.status,number,empty]
    · simp [Store.nat,(ready.source _ slot.symm).1,wrote.buffer _ slot.symm,HostLive.encode]
  · simp [Store.nat,unchanged wrote (Bool.eq_false_iff.mpr hit)]

private theorem byteWalk (go : Walk s root [] (HostLive.encode bs) q pi x) :
    (q = [] ∧ x = HostLive.encode bs) ∨ ∃ b, x = number b .U8 := by
  cases go with
  | here => exact .inl ⟨rfl,rfl⟩
  | step _ child tail =>
    rw [List.getElem?_map] at child
    obtain ⟨b,_,rfl⟩ := Option.map_eq_some_iff.mp child
    cases tail with
    | here => exact .inr ⟨_,rfl⟩
    | step _ impossible => simp at impossible

private theorem tagBefore (model : Models p f st s) (ready : Ready p f s k (readArg p f s) a)
    (loc : s.locals[i]? = some v) (go : Walk s i [] v q pi x) (tag : tagOf x = some j) :
    changed a.dst a.slot i = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  simp only [changed,Bool.or_eq_true,beq_iff_eq] at hit
  rcases hit with rfl | slot
  · obtain ⟨_,decl,ty⟩ := resultType ready.destination
    have has := model.typed _ _ _ loc decl
    rw [ty] at has
    cases has <;> cases go
    all_goals first | contradiction | simp_all only [List.getElem?_nil,reduceCtorEq]
  · rw [(ready.source _ slot.symm).1] at loc
    cases loc
    rcases byteWalk go with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> contradiction

private theorem lengths {place : Schema.Place} {n : Option Nat}
    (model : Models p f st s) (ready : Ready p f s k (readArg p f s) a)
    (wrote : Written s a.dst a.slot a.old t out)
    (old : Long s place n j) : Long out place n j := by
  by_cases hit : changed a.dst a.slot place.localId = true
  · cases n with
    | some => exact old
    | none =>
      intro v pi x loc go row
      simp only [changed,Bool.or_eq_true,beq_iff_eq] at hit
      rcases hit with same | slot
      · rw [same,wrote.status] at loc
        cases loc
        generalize place.proj = proj at go
        cases go with
        | here => contradiction
        | step _ impossible => simp at impossible
      · rw [wrote.buffer _ slot.symm] at loc
        cases loc
        rcases byteWalk go with ⟨root,rfl⟩ | ⟨_,rfl⟩
        · have path : Walk s place.localId [] (HostLive.encode a.old)
              place.proj [] (HostLive.encode a.old) := by rw [root]; exact .here
          have len := old _ _ _ (ready.source _ slot.symm).1 path rfl
          simpa [HostLive.encode,Full.Value.children,wrote.bufferLength] using len
        · contradiction
  · exact longer (unchanged wrote (Bool.eq_false_iff.mpr hit))
      (fun d _ => agree model ready wrote d) old

theorem writtenModels (model : Models p f st s) (ready : Ready p f s k (readArg p f s) a)
    (wrote : Written s a.dst a.slot a.old t out) : Models p f (after st a.dst a.slot) out := by
  have same := agree model ready wrote
  refine ⟨wrote.length.trans model.size,fun _ _ _ loc decl => declared model ready wrote loc decl,
    ?_,?_,?_,?_,?_⟩
  · intro l v pi x full loc seen hole
    have far : changed a.dst a.slot l = false :=
      Bool.eq_false_iff.mpr fun hit => liveGet (assigned wrote hit loc).1 seen hole
    rw [unchanged wrote far] at loc
    simp only [St.isWhole,after,flagOther _ _ far] at full
    obtain ⟨h,inside,eq,rho,y,go,sub⟩ := model.full _ _ _ _ full loc seen hole
    exact ⟨h,List.mem_filter.mpr ⟨inside,by simp [eq,far]⟩,eq,rho,y,carried go (fun d _ => same d),sub⟩
  · intro l v free loc
    by_cases hit : changed a.dst a.slot l = true
    · exact (assigned wrote hit loc).2
    have far := Bool.eq_false_iff.mpr hit
    rw [unchanged wrote far] at loc
    simp only [St.may,after,flagOther _ _ far] at free
    exact model.none _ _ free loc
  · intro q v pi x inside loc go
    obtain ⟨mem,far⟩ := List.mem_filter.mp inside
    simp only [Bool.not_eq_true'] at far
    rw [unchanged wrote far] at loc
    exact model.clean _ _ _ _ mem loc (carried go fun d _ => (same d).symm)
  · intro q j inside
    obtain ⟨v,pi,x,loc,go,tag⟩ := model.fact q j inside
    have far := tagBefore model ready loc go tag
    exact ⟨v,pi,x,(unchanged wrote far).trans loc,carried go (fun d _ => same d),tag⟩
  · intro z q n inside
    obtain ⟨pi,j,route,marks,old⟩ := model.index z q n inside
    refine ⟨pi,j,?_,marked (fun d _ => same d) marks,lengths model ready wrote old⟩
    rw [← rerouted fun d _ => (same d).1]
    exact route

theorem stepModels (model : Models p f st s) (prep : HostLive.prepare p f s k = some a)
    (done : HostLive.step p f k obs s w r = some (out,u)) :
    Models p f (after st a.dst a.slot) out ∧ out.tickets = s.tickets := by
  have wrote := (HostLive.safe prep done).store
  exact ⟨writtenModels model (prepared prep) wrote,wrote.tickets⟩

#print axioms readyAfter
#print axioms stillReady
#print axioms ownerFreeAfter
#print axioms agree
#print axioms writtenModels
#print axioms stepModels
end Makoto.S1.HostLive.StaticWrite
