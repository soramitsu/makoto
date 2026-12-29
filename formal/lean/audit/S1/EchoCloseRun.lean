import EchoClosePath

/-! Arrival at the closing suffix is an input to this proof. The caller
    supplies a typed ordinary store, separate shared handles and the task
    pool projection. There is no assumption about the network close result. -/
namespace Makoto.S1.EchoClose
open Schema Raw HostLive Tasks EchoCounter EchoWake
open Full hiding word
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7000

def unpark (g : Func) : Bool :=
  match g.params,g.intrinsic with
  | [⟨0,.Value⟩],some (.Sync .TaskUnpark) =>
    g.name.modName == "@builtin" && g.name.name == "task_unpark" &&
    g.isPublic && !g.mayDiverge && g.body.isNone && g.requires.isEmpty &&
    g.locals.length == 1 && EchoShared.localTypes g [(0,.Int .U64)] &&
    decide (g.effects = [.Thread] ∧ g.ret = .Unit)
  | _,_ => false

def accepts (p : Schema.Program) : Bool :=
  EchoCounter.executable p && p.fns[38]?.any unpark &&
  p.fns[7]?.any fun f =>
    EchoShared.interface f && layout p f && FixedSlots.check p f &&
    decide (FixedSlots.roots f = [1,2]) && f.body.any fun code =>
      (spans (code.drop 4)).isSome && FixedSlots.closes p f (FixedSlots.roots f) (code.drop 4) &&
        walk p f code true && walk p f code false

def verify (bs : List UInt8) := (EchoLock.decode bs).any accepts

variable {p : Schema.Program} {f : Func} {sp : Nat → Span} {code : Raw.Block}
    {s : Store} {socket parent : Int} {obs : Host.Observe Inputs} {r : Host.Reply}
    {w : Effects.World} {d : Context} {a : EchoCounter.Site → Stmt}
    {u : ServicePool} {z : Stage} {i t : Nat} {bs : List UInt8}

structure Bundle (p : Schema.Program) (f : Func) (sp : Nat → Span) (code : Raw.Block)
    (a : EchoCounter.Site → Stmt) : Prop where
  entry : ∃ g, p.fns[10]? = some g ∧ EchoCounter.entryLoop g = true
  worker : p.fns[7]? = some f
  body : f.body = some code
  suffixAt : code.drop 4 = suffix sp
  signal : ∃ g, p.fns[38]? = some g ∧ unpark g = true
  input : EchoShared.interface f = true
  shape : layout p f = true
  roots : FixedSlots.roots f = [1,2]
  slots : FixedSlots.check p f = true
  control : Control p f code
  locations : EchoCounter.locations p = some a
  recognized : ∀ x, recognize (a x) = some x

theorem checked (ok : verify bs = true) :
    ∃ p f sp code a, decodeAll bs = some p ∧ (∀ q, Represents bs q ↔ q = p) ∧
      Bundle p f sp code a := by
  obtain ⟨p,read,check⟩ := (Option.any_eq_true ..).mp ok
  simp only [accepts,Bool.and_eq_true,Option.any_eq_true,decide_eq_true_eq,
    Option.isSome_iff_exists] at check
  obtain ⟨⟨reviewed,signal⟩,f,idx,⟨⟨⟨it,shape⟩,slots⟩,roots⟩,body,decl,
    ⟨⟨⟨⟨sp,spansOk⟩,tracked⟩,yes⟩,no⟩⟩ := check
  have exactBody : body.drop 4 = suffix sp := by
    unfold spans at spansOk
    split at spansOk <;> cases spansOk
    rename_i shape
    rw [shape]
    rfl
  have original : EchoCounter.review bs = true :=
    (Option.any_eq_true ..).mpr ⟨p,read,reviewed⟩
  obtain ⟨q,g,a,unique,_,entry,loop,locations,right⟩ := EchoCounter.reviewed original
  rw [EchoLock.decodeExact] at read
  have same := (unique p).mp ((uniqueAt read p).mpr rfl)
  subst q
  exact ⟨p,f,sp,body,a,read,unique,⟨g,entry,loop⟩,idx,decl,exactBody,signal,it,shape,roots,slots,
    replay tracked yes no,locations,right⟩

/-- Arbitrary parent word, including zero, with the actual destination of
    the compare selecting whether to enter the notification block. -/
theorem Bundle.prepared (h : Bundle p f sp code a) (start : Start p f s socket parent) :
    prepare p f s close = some (net socket) ∧
    (∃ r, ValidReply obs socket r ∧ ∃ t u, HostLive.step p f close obs s w r = some (t,u)) ∧
    (∀ r, ValidReply obs socket r → ∀ x, Data.inRange .U64 x = true →
      Done p f s w obs r parent x) ∧
    Raw.plan p {condition := decide (parent ≠ 0)} (conditional sp) =
      .enter (if parent = 0 then [] else taken sp) :=
  ⟨EchoClose.prepared h.shape start,progress h.shape start,
    fun _ reply _ range => steps h.shape start reply range,select p sp parent⟩

/-- The worker carrying the parent's nonzero task id. The scheduler supplies
    the old word and determines the notification effect. -/
theorem Bundle.closing (h : Bundle p f sp code a) (start : Start p f s socket mainId)
    (reply : ValidReply obs socket r) (bound : d.limit ≤ ceiling) (pos : 0 < d.id)
    (running : Active d ⟨u,z⟩) (worker : u.tasks.read i = some (.live t .serve))
    (m : SharedCells.Handle) : Shutdown p f sp s w obs r d u z i t m :=
  shutdown h.shape h.roots start reply ⟨bound,pos,h.recognized⟩ running worker m

/-- With no parent id, use the same fetch-add and explicit drop order.
    No signal to a sleeping task is inferred from this case. -/
theorem Bundle.noParent (h : Bundle p f sp code a) (start : Start p f s socket 0)
    (reply : ValidReply obs socket r) (bound : d.limit ≤ ceiling) (pos : 0 < d.id)
    (running : Active d ⟨u,z⟩) (worker : u.tasks.read i = some (.live t .serve))
    (m : SharedCells.Handle) :
    Raw.plan p {condition := decide ((0:Int) ≠ 0)} (conditional sp) = .enter [] ∧
    Released f m (EchoShared.counter d.id d.cell) ∧
    ∃ x, Done p f s w obs r 0 x ∧
      u.cells.read d.id = some ⟨.atomic,d.cell,word x⟩ ∧
      Move d ⟨u,z⟩ ⟨served d u i t x,z⟩ ∧
      (served d u i t x).cells.read d.id = some ⟨.atomic,d.cell,word (wrap false 64 (x+1))⟩ := by
  obtain ⟨x,proof⟩ := projected ⟨bound,pos,h.recognized⟩ running worker m sp
  exact ⟨rfl,released h.roots _ _,x,steps h.shape start reply proof.fits,proof.before,
    proof.counted,proof.afterFetch⟩

/-- Shared handles belong to FixedSlots. If no ordinary heap object is
    outstanding on entry to the suffix, the ordinary return check succeeds. -/
def Free (s : Store) : Prop := ∀ (i : Nat) (v : Full.Value), s.locals[i]? = some v → v.owners = []

private theorem freeSet {s t : Store} {i : Nat} {v : Full.Value} (free : Free s)
    (eq : t.locals = s.locals.set i v) (clean : v.owners = []) : Free t := by
  intro j x found
  rw [eq] at found
  by_cases h : i = j
  · subst j
    have lt := (List.getElem?_eq_some_iff.mp found).choose
    rw [List.length_set] at lt
    simp [lt] at found
    subst x
    exact clean
  · exact free j _ (by simpa [h] using found)

theorem Bundle.finished (h : Bundle p f sp code a) (clean : Free s)
    (status old task : Int) (budget : Budget) (input : Calls.Oracle) :
    Calls.finish p (Calls.boot f 7 (last s status old task) budget input) Full.unit = true := by
  have no : (number status .I64).owners = [] := by simp [number,Value.owners,Kind.owns]
  have h33 : Free (closed s status) := freeSet (i := 33) clean rfl no
  have h34 : Free (saved s status) := freeSet (i := 34) h33 rfl no
  have h35 : Free (fetched s status old) := freeSet (i := 35) h34 rfl (wordFree old)
  have h36 : Free (kept s status old) := freeSet (i := 36) h35 rfl (wordFree old)
  have h37 : Free (last s status old task) :=
    freeSet (i := 37) h36 rfl (bitFree (decide (task ≠ 0)))
  have free : Calls.seen [] 0 (last s status old task).locals = [] := by
    unfold Calls.seen
    apply List.flatMap_eq_nil_iff.mpr
    rintro ⟨v,i⟩ mem
    exact h37 i v (List.mk_mem_zipIdx_iff_getElem?.mp mem)
  have header := h.input
  unfold EchoShared.interface at header
  split at header <;> try contradiction
  rename_i params ret
  have views : Calls.viewsOf f = [] := by rw [Calls.viewsOf,params]; rfl
  have loans : Calls.loansOf f = [] := by rw [Calls.loansOf,Calls.mutsOf,params]; rfl
  simp [Calls.finish,Calls.boot,h.worker,views,loans,free,ret]
  exact ⟨by simp [Full.unit,Value.live,Value.every,filled],rfl⟩

#print axioms Bundle.finished
#print axioms checked
#print axioms Bundle.prepared
#print axioms Bundle.closing
#print axioms Bundle.noParent
end Makoto.S1.EchoClose
