import HostFixedAgreement

/-! The fixed observation tuple is independent of the caller's output.
    Its shared arguments are whole byte lists, checked ranges, or
    literals. Prefix arguments keep the exact count as a separate input. -/
namespace Makoto.S1.Raw.Full.HostQuestions.Fixed
open Schema Goal HostLive
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

variable {p : Schema.Program} {f g : Func} {s : Store} {σ : Sym} {ρ : Valuation}
  {a : HostLive.Site} {args : List Arg} {ts terms : List Term} {v : Term}
  {i j : Nat} {z : Int} {ℓ : Nat → Nat} {bs : Host.Bytes} {op : HostOp}

private def sourceTerm (ts : List Term) : Source → Option Term
  | .whole j | .value j _ => ts[j]?
  | .prefixOf j => do return .part (← ts[j]?) (.int 0) (← ts[j+1]?)

private theorem sourceTuple (used : tuple op ts = some terms) :
    (sources op).mapM (sourceTerm ts) = some terms := by
  unfold tuple at used
  split at used <;> cases used <;> rfl

variable [Meaning]

private theorem localWord (sim : Sim p f ρ σ.cur s) (known : σ.at i = some v)
    (live : IntegerLocal f s i .Usize z) : v.val p ρ = .int z := by
  obtain ⟨_,_,_,slot,_,seen⟩ := sim i v known
  rw [live.1] at slot
  cases slot
  exact seesNumber seen

private theorem sharedPassed {mode : ParamMode} {q : Schema.Place}
    (state : Holds p f ℓ ρ σ s) (origin : RangeSource f s q bs)
    (accepted : pass p f σ g i mode (.Shared q) = some v) :
    v.val p ρ = byteImage bs := by
  obtain ⟨j,proj⟩ := q
  rcases origin with ⟨rfl,whole⟩ | ⟨lo,hi,x,y,xs,rfl,base,left,right,_,_,_,_,rfl,_⟩
  · cases mode <;> simp only [pass,Goal.passes,Goal.place,Goal.project,Option.bind_eq_bind,
      Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.exists,Prod.mk.injEq,
      reduceCtorEq] at accepted
    obtain ⟨_,_,⟨_,_,_,root,rfl,rfl⟩,_,_,rfl⟩ := accepted
    exact oldBytes state.sim root whole.1
  · cases mode <;> simp only [pass,Goal.passes,Option.bind_eq_bind,
      Option.bind_eq_some_iff,reduceCtorEq] at accepted
    obtain ⟨_,_,_,_,_,_,_,_,_,root,_,one,_,two,loan⟩ := accepted
    obtain ⟨_,_,_,value,_⟩ := loanValue p loan state.facts (oldBytes state.sim root base.1)
    rw [localWord state.sim one left,localWord state.sim two right,Image.numInt,Image.numInt] at value
    have diff : ((y : Int)-x).toNat = y-x := by omega
    simpa [V2.list_slice,byteImage,HostBuffers.integers,List.map_drop,List.map_take,
      List.drop_take,diff] using value

theorem sharedValue (state : Holds p f ℓ ρ σ s)
    (ready : HostLive.Ready p f s (.Call (some a.dst) (.Fn a.callee) args []) (readArg p f s) a)
    (read : HostQuestions.inputs p f σ g 0 g.params args = some ts)
    (actual : a.actuals[i]? = some (.shared bs)) (atTerm : ts[i]? = some v) :
    v.val p ρ = byteImage bs := by
  obtain ⟨xs,arg,call,here,origin⟩ := ready.position actual
  cases call
  obtain ⟨mode,passed⟩ := inputAt read here atTerm
  rcases origin with ⟨q,rfl,_,src⟩ | ⟨j,rfl,literal⟩
  · exact sharedPassed state src passed
  · cases mode <;> simp only [pass,Goal.passes,literal,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,reduceCtorEq] at passed
    obtain ⟨_,_,_,_,rfl⟩ := passed
    rw [constantVal,← byteEncoded]
    simp [Constant.value,HostLive.encode,Function.comp_def]

private theorem sourceValue {source : Source} {x : HostLive.Input}
    (state : Holds p f ℓ ρ σ s)
    (ready : HostLive.Ready p f s (.Call (some a.dst) (.Fn a.callee) args []) (readArg p f s) a)
    (read : HostQuestions.inputs p f σ g 0 g.params args = some ts)
    (actual : source.Realizes a.actuals x) (atTerm : sourceTerm ts source = some v) :
    v.val p ρ = inputImage x := by
  cases source with
  | whole j =>
    obtain ⟨_,slot,rfl⟩ := actual
    exact sharedValue state ready read slot atTerm
  | value j ty =>
    obtain ⟨_,slot,rfl⟩ := actual
    exact scalarValue state.sim ready read slot atTerm
  | prefixOf j =>
    obtain ⟨bs,z,slot,count,rfl⟩ := actual
    simp only [sourceTerm,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at atTerm
    obtain ⟨_,src,_,n,rfl⟩ := atTerm
    simp [inputImage,sharedValue state ready read slot src,scalarValue state.sim ready read count n,
      Goal.slice,byteImage,bytes,HostBuffers.integers,List.map_take]

theorem tupleValue (state : Holds p f ℓ ρ σ s)
    (ready : HostLive.Ready p f s (.Call (some a.dst) (.Fn a.callee) args []) (readArg p f s) a)
    (read : HostQuestions.inputs p f σ g 0 g.params args = some ts)
    (used : tuple a.op ts = some terms) :
    ((chain terms).val p ρ).children = a.call.inputs.map inputImage := by
  have tupleRead := sourceTuple used
  obtain ⟨len,each⟩ := mapsTo tupleRead
  rw [chainVal]
  change _ = ((sources a.op).map (Source.read a.actuals)).map inputImage
  apply List.ext_getElem
  · simp [len]
  intro j left right
  simp only [List.length_map] at left right
  have src := observedActual ready.layout (List.getElem_mem right)
  have got := each j _ _ (List.getElem?_eq_getElem right) (List.getElem?_eq_getElem left)
  simp only [List.getElem_map]
  exact sourceValue state ready read src got

#print axioms sharedValue
#print axioms tupleValue
end Makoto.S1.Raw.Full.HostQuestions.Fixed
