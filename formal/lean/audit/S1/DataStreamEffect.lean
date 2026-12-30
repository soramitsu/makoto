import DataStreamStore

/-! One decoded call updates precisely the selected destination.
    The terminal copy consumes no additional input. -/
namespace Makoto.S1.Raw.Full.Calls.Series
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4100000

variable {p : Schema.Program} {f : Func} {xs : List Value}
  {input : Oracle} {i j k fid : Nat} {b : Budget} {v : Option UInt8}
  {code : Block} {js : List Nat}

theorem Sequence.bounded (seq : Sequence p f code js k) : ∀ j ∈ js, j < f.locals.length := by
  induction seq with
  | last => simp
  | next _ slot _ _ ih =>
    intro j mem
    rcases List.mem_cons.mp mem with rfl|tail
    · exact List.getElem?_eq_some_iff.mp slot |>.choose
    · exact ih j tail

theorem target (read : readSite p (some j) i [] [] = true) :
    ∃ g, p.fns[i]? = some g ∧ g.body = none ∧ opOf g = none ∧
      readTarget g (some j) [] [] = true := by
  cases idx : p.fns[i]? with
  | none => simp [readSite,idx] at read
  | some g =>
    have valid : readTarget g (some j) [] [] = true := by simpa [readSite,idx] using read
    obtain ⟨_,_,_,_,heap,decl⟩ := readParts valid
    exact ⟨g,rfl,(byteDeclParts decl).1,heap,valid⟩

theorem Ready.assigned (h : Ready p f xs) (pos : j < f.locals.length) (v : Option UInt8) :
    result [] ⟨xs,[],[]⟩ (byteValue v) (some j) = some ⟨xs.set j (byteValue v),[],[]⟩ := by
  rw [← h.len] at pos
  have getValue := List.getElem?_eq_getElem pos
  have clear := h.free j _ getValue
  simp [result,assign,locate,resolve,get,patch,Store.replace,guard,pos,live,clear]

theorem received (h : Ready p f xs) (idx : p.fns[fid]? = some f)
    (read : readSite p (some j) i [] [] = true) (pos : j < f.locals.length) :
    Calls.perform p (state fid xs input b) (.Call (some j) (.Fn i) [] []) =
      .ok {data := state fid (xs.set j (byteValue (input 0))) (nextInput input) b} := by
  obtain ⟨g,found,body,heap,valid⟩ := target read
  simp [Calls.perform,state,idx,touched,reach,found,heap,output,valid,receive,
    h.assigned pos,must,require,Bind.bind,Except.bind,pure,Except.pure]

theorem returned (idx : p.fns[fid]? = some f) (stored : xs[k]? = some (byteValue v)) :
    Calls.perform p (state fid xs input b) (.Return (some (.Copy k))) =
      .ok {data := state fid xs input b,result := some (byteValue v)} := by
  have got : readOperand ⟨xs,[],[]⟩ (.Copy k) = some (byteValue v,⟨xs,[],[]⟩) := by
    simp [readOperand,load,locate,stored,resolve,get,guard,live,bytePlain]
  simp [Calls.perform,state,idx,touched,moved,got,must,require,
    Bind.bind,Except.bind,Calls.answer]

def cursor (fid : Nat) (w : Window) (tick : Nat) : Config Window :=
  ⟨⟨fid,[.block w],false,false⟩,[],tick⟩

variable {w next : Window} {tick site : Nat} {span : Span}

theorem movedRead (read : readSite p (some j) i [] [] = true)
    (found : machine.fetch w = some (⟨.Call (some j) (.Fn i) [] [],site,span⟩,next))
    (room : tick < b.steps) :
    Raw.step machine p b {} (cursor fid w tick) =
      ⟨.next,.running,cursor fid next (tick+1)⟩ := by
  obtain ⟨g,index,body,_,_⟩ := target read
  rw [Static.fetched' (k := []) rfl found room rfl]
  simp [plan,invoke,index,body]
  rfl

theorem movedReturn
    (found : machine.fetch w = some (⟨.Return (some (.Copy k)),site,span⟩,next))
    (room : tick < b.steps) :
    Raw.step machine p b {} (cursor fid w tick) =
      ⟨.ret,.returned,cursor fid next (tick+1)⟩ := by
  rw [Static.fetched' (k := []) rfl found room rfl]
  rfl

#print axioms received
#print axioms returned
#print axioms movedRead
#print axioms movedReturn
end Makoto.S1.Raw.Full.Calls.Series
