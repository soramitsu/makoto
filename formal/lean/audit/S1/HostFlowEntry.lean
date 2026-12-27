import HostFlowState
import DataStaticRun

/-! Start a checked activation stack from admissible inputs.
    Arguments supply the referents of any external loans. The returned
    ownership list omits the caller's shared views. -/
namespace Makoto.S1.HostLive.StaticFlow
open Schema Raw Full Static
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {allows : Nat → Bool} {p : Schema.Program} {f : Func} {args : List Full.Value}
  {fid : Nat} {b : Raw.Budget} {c : Raw.Config Window} {s : Store}

/-- The statically checked interface alone suffices to initialize
    complete argument values, including parameters lent from outside. -/
theorem initialized (decl : Calls.declared p f = true)
    (argsOk : Static.Admissible p f args) :
    Calls.prepare p f args =
      some ⟨args ++ List.replicate (f.locals.length - args.length) empty,[],[]⟩ := by
  obtain ⟨enough,closed,frame⟩ := Calls.declaredParts decl
  have shape := Static.shaped closed (Calls.freshModels enough argsOk.count
    fun i v d atSlot localDecl => fitsHas (argsOk.typed i v d atSlot localDecl))
  simp only [Calls.framed,Bool.and_eq_true] at frame
  have order : ((f.params.map fun q => if q.mode = .Ghost then q else {q with mode := .Value}).zipIdx.all
      fun (q,i) => q.localId == i && decide (q.mode = .Value)) = true := by
    refine List.all_eq_true.mpr fun ⟨q,i⟩ member => ?_
    have atSlot := List.mk_mem_zipIdx_iff_getElem?.mp member
    simp only [List.getElem?_map,Option.map_eq_some_iff] at atSlot
    obtain ⟨a,atSlot,rfl⟩ := atSlot
    have pos := List.all_eq_true.mp frame.1.2 (a,i) (List.mk_mem_zipIdx_iff_getElem?.mpr atSlot)
    simp only [Bool.and_eq_true,decide_eq_true_eq] at pos
    simp [pos.1,pos.2]
  have few : args.length ≤ f.locals.length := by rw [argsOk.count]; exact enough
  have live : args.all Full.Value.live = true := List.all_eq_true.mpr argsOk.live
  have typed' : typed p {f with params := f.params.map (fun q => if q.mode = .Ghost then q else {q with mode := .Value})}
      ⟨args ++ List.replicate (f.locals.length - args.length) empty,[],[]⟩ = true := shape
  simp only [Calls.prepare,Full.init,List.length_map,argsOk.count,order,frame.2,live,Option.bind_eq_bind]
  simp only [← argsOk.count,few,and_self,guard,if_true]
  simp [typed',Store.inventory,Store.ids,Full.noOwners,argsOk.distinct]

theorem begun (good : accepts p f allows = true) (index : p.fns[fid]? = some f)
    (argsOk : Static.Admissible p f args) (depth : 0 < b.depth) :
    ∃ s code, f.body = some code ∧
      Calls.Begins p fid args b f ⟨Raw.start machine fid code,[],0⟩ s := by
  obtain ⟨_,_,_,code,body,_⟩ := functionParts good
  have first : beginAt machine p fid = some ⟨Raw.start machine fid code,[],0⟩ := by
    simp [beginAt,index,body]
  exact ⟨_,code,body,depth,index,first,by rw [← initial machine,first]; rfl,
    initialized (Bool.and_eq_true_iff.mp good).1 argsOk⟩

theorem preparedFrame {p : Schema.Program} {f : Func} {fid : Nat} {args : List Full.Value} {s : Store}
    (decl : Calls.declared p f = true) (index : p.fns[fid]? = some f)
    (prep : Calls.prepare p f args = some s) (b : Raw.Budget) (stream : Calls.Oracle) :
    Calls.Stands p f (Calls.boot f fid s b stream).live ∧
    StaticSite.Frame p f (Calls.viewsOf f) (Static.begin f) (Calls.boot f fid s b stream) ∧
    Calls.Sized p f (Calls.sizes args) s ∧
    (Calls.engine.books (Calls.boot f fid s b stream)).Nodup := by
  obtain ⟨enough,_,_⟩ := Calls.declaredParts decl
  obtain ⟨books,distinct⟩ := Calls.bootFirst (fid := fid) (b := b) (input := stream) prep
  have shape : Calls.shape p (Calls.boot f fid s b stream) = true := by
    rw [show Calls.shape p (Calls.boot f fid s b stream) = Full.typed p f s from
      Calls.bootShape (g := f) index]
    exact (Calls.prepared prep).2.2.2.2.2
  obtain ⟨rfl,count,_,live,_,typed⟩ := Calls.prepared prep
  refine ⟨⟨index,rfl,Calls.mutsBack⟩,
    ⟨index,rfl,shape,Calls.freshModels enough count ?_,TicketTypes.empty rfl⟩,
    ?_,books.symm ▸ distinct⟩
  · intro i v d here localDecl
    simp only [Full.typed,Bool.and_eq_true,zipAll] at typed
    have near := (List.getElem?_eq_some_iff.mp here).choose
    have fits := typed.2 i v d (by rw [List.getElem?_append_left near]; exact here) localDecl
    exact complete (fitsHas fits) (live v (List.mem_of_getElem? here))
  · intro i d v _ _ atSlot
    rcases Static.padded atSlot with here | ⟨_,rfl⟩
    · exact .inr (by simp [Calls.sizes,here])
    · exact .inl rfl

/-- Conversely any successful entry validation supplies the necessary
    live, typed arguments and leaves the ticket list empty. -/
theorem entered (good : accepts p f allows = true) (begins : Calls.Begins p fid args b f c s)
    (input : Calls.Oracle) : Inv allows ⟨f,args⟩ p b c (Calls.boot f fid s b input) := by
  obtain ⟨depth,index,first,_,prep⟩ := begins
  have synced : Calls.Synced b c (Calls.boot f fid s b input) := Calls.bootSynced depth first
  obtain ⟨enough,_,_,code,body,checked⟩ := functionParts good
  simp only [beginAt,index,body,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
    Option.some.injEq] at first
  subst c
  obtain ⟨standing,live,long,_⟩ := preparedFrame (Bool.and_eq_true_iff.mp good).1 index prep b input
  refine ⟨f,good,synced,standing,⟨Calls.sizes args,long,rfl,rfl⟩,Static.begin f,live,?_⟩
  · show Flows p f allows (machine.rest (machine.start code)) (Static.begin f) _
    rw [machine.init]
    exact ⟨_,checked,by simp,by simp⟩

theorem entry (good : accepts p f allows = true) (index : p.fns[fid]? = some f)
    (argsOk : Static.Admissible p f args) (depth : 0 < b.depth) (input : Calls.Oracle) :
    ∃ s code, f.body = some code ∧ Calls.prepare p f args = some s ∧
      Inv allows ⟨f,args⟩ p b ⟨Raw.start machine fid code,[],0⟩ (Calls.boot f fid s b input) ∧
      (Calls.engine.books (Calls.boot f fid s b input)).Nodup := by
  obtain ⟨store,code,body,begins⟩ := begun good index argsOk depth
  have prep := begins.2.2.2.2
  obtain ⟨books,distinct⟩ := Calls.bootFirst (fid := fid) (b := b) (input := input) prep
  exact ⟨store,code,body,prep,entered good begins input,books.symm ▸ distinct⟩

#print axioms begun
#print axioms entered
#print axioms entry
end Makoto.S1.HostLive.StaticFlow
