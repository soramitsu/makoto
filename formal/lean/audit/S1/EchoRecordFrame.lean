import EchoRecordDrive

/-! Set up the three callback parameters, save the shared input values
    and move the payload into the recorder by exclusive loan. -/
namespace Makoto.S1.EchoLock.Record
open Schema Raw Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000

variable {p : Schema.Program} {f g : Func} {fp gp : Spans} {t : Store}
  {r s x y : Int} {v : V} {b : Budget} {n ticks : Nat}

def store (v : V) (x y : Int) : Store := ⟨[v,word x,word y],[],[]⟩
def frame (v : V) (x y : Int) : Calls.Act := ⟨13,store v x y,[1,2],targets,none⟩
def outer (v : V) (x y : Int) (b : Budget) : State :=
  ⟨frame v x y,Calls.noInput,[],b.depth-1⟩

theorem slots (h : Shape p f g fp gp) (ok : Fit p (.Refined 2) v) (hx : Word x) (hy : Word y) :
    typed p f (store v x y) = true := by
  apply (typedMap h.rootTypes).mpr
  refine ⟨rfl,?_⟩
  intro k z ty found decl
  match k with
  | 0 => cases found; cases decl; exact ok
  | 1 => cases found; cases decl; exact wordFit p hx
  | 2 => cases found; cases decl; exact wordFit p hy
  | k+3 => simp [store] at found

theorem suspended (h : Shape p f g fp gp) (hx : Word x) (hy : Word y) :
    fitsCaller p (frame empty x y) :=
  ⟨f,h.root,slots h (by rfl) hx hy⟩

theorem startStore (h : Shape p f g fp gp) (hr : Word r) (hs : Word s) (hx : Word x) (hy : Word y) :
    Calls.prepare p f [stats r s,word x,word y] = some (store (stats r s) x y) := by
  have len : f.locals.length = 3 := by
    have e := congrArg List.length h.rootTypes
    rw [List.length_map] at e
    exact e
  let h' := {f with params := f.params.map fun (q : Schema.Param) => if q.mode = Schema.ParamMode.Ghost then q else {q with mode := .Value}}
  have first : typed p h' (store (stats r s) x y) = true :=
    slots (f := f) h (statsFit h.stats hr hs) hx hy
  have ps : h'.params = [⟨0,.Value⟩,⟨1,.Value⟩,⟨2,.Value⟩] := by
    dsimp only [h']
    rw [h.rootParams]
    rfl
  have size : h'.locals.length = 3 := len
  have kinds : slotKinds 3 h'.locals = true := slotKindsPlain (locals := f.locals) h.ghosts
  have free : (store (stats r s) x y).inventory = [] := by simp [store,Store.inventory,Store.ids]
  change init p h' _ = _
  simp only [init,ps,size,List.length_cons,List.length_nil]
  simp [guard,kinds,show typed p h' ⟨[stats r s,word x,word y],[],[]⟩ = true from first,
    show Store.inventory ⟨[stats r s,word x,word y],[],[]⟩ = [] from free,store]

def paramsIn : List Schema.Arg := [.Mut ⟨0,[]⟩,.Value (.Copy 1),.Value (.Copy 2)]

theorem transfer (h : Shape p f g fp gp) :
    Calls.lend p (Calls.elems p g) (store (stats r s) x y) 0 g.params paramsIn =
      some ([stats r s,word x,word y],[],targets,store empty x y) := by
  have typed : (g.locals[0]?).map (·.ty) = some (.Refined 2) := by
    rw [← List.getElem?_map,h.locals]
    rfl
  obtain ⟨d,found,ty⟩ := Option.map_eq_some_iff.mp typed
  have elem : Calls.elems p g 0 = false := by
    obtain ⟨_,_,q,idx,base,_⟩ := StatsRefinement.declared h.stats
    simp [Calls.elems,found,ty,Calls.slices,idx,base]
  have moved : take (store (stats r s) x y) ⟨0,[]⟩ false =
      some (stats r s,store empty x y) := by
    simp [take,Full.partly,Full.cut,Full.locate,store,Full.get,Full.resolve,patch,Store.replace,guard]
  simp only [h.params,paramsIn,Calls.lend,Calls.pass,elem,moved]
  simp [targets,readOperand,load,Full.locate,store,Full.get,Full.resolve,guard]

theorem enterHelper (h : Shape p f g fp gp) (depth : 2 ≤ b.depth) :
    Calls.perform p (outer (stats r s) x y b) callKind =
      .ok {data := memory (frame empty x y) (b.depth-2) (initial r s x y)} := by
  have len : g.locals.length = 18 := by
    have sz := congrArg List.length h.locals
    rw [List.length_map] at sz
    exact sz
  have op : Calls.opOf g = none := by simp [Calls.opOf,h.helperCode]
  have noOutput : Calls.output g none paramsIn [] = none := by simp [Calls.output,h.helperCode]
  have no : Calls.readTarget g none paramsIn [] = false := by simp [Calls.readTarget,h.helperCode]
  let a := outer (stats r s) x y b
  have touched : ((Calls.touched callKind).all fun l => !a.live.views.contains l) = true := rfl
  have room : 0 < a.room := by simp [a,outer]; omega
  have loan : Calls.lend p (Calls.elems p g) a.live.store 0 g.params paramsIn =
      some ([stats r s,word x,word y],[],targets,store empty x y) := transfer h
  change Calls.perform p a (.Call none (.Fn 16) paramsIn []) = _
  simp only [Calls.perform,show a.live.fid = 13 from rfl,h.root,must,bind,Except.bind]
  change Calls.reach p a none 16 paramsIn [] = _
  simp only [Calls.reach,h.helper,must,bind,Except.bind,op,noOutput,no,Bool.false_eq_true,ite_false]
  simp only [Calls.call,h.helper,must,bind,Except.bind,h.sig,loan,len,require,room,decide_true]
  rfl

end Makoto.S1.EchoLock.Record
