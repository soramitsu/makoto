import RemainingEffectRows

/-! Bind the transfer to the exact ordered arguments and to both
pending-flag outcomes of the corresponding generated caller. -/
namespace NiuePay.RemainingEffect
open InnerChain InnerEffects InnerPaths InnerHandlers InnerEntry InnerRealized
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
noncomputable section

theorem names (n : Nat) (b : Binding) (bound : bindings[n]? = some (some b))
    (l : InnerJoin.Label) (slot : (InnerJoin.labels InnerJoin.inventory)[n]? = some l) :
    b.decoder = l.decoder ∧ b.localIndex = l.ordinal ∧ b.target.name = l.target := by
  have h := congrArg (fun xs : List (Option (String × Nat × String)) => xs[n]?) labels
  simp only [List.getElem?_map,List.getElem?_zipWith,bound,slot,Option.map_some] at h
  have e : b.label = (l.decoder,l.ordinal,l.target) := Option.some.inj (Option.some.inj h)
  simpa only [Binding.label,Prod.mk.injEq] using e

theorem site (d : InnerJoin.Decoder) (i : Fin d.count) (b : Binding)
    (bound : bindings[d.offset+i.val]? = some (some b)) :
    b.program = (InnerJoin.lookup d i).index.val ∧
    b.target.arity = (InnerJoin.lookup d i).program.2.length := by
  let n := d.offset + i.val
  have slot : n < OrderedSites.rows.length := (InnerJoin.position d i).isLt
  have h := congrArg (fun xs : List (Option (Bool × Nat)) => xs[n]?) positions
  change bindings[n]? = some (some b) at bound
  simp only [List.getElem?_map,List.getElem?_zipWith,bound,List.getElem?_eq_getElem slot,
    Option.map_some] at h
  have index : b.program = (InnerJoin.lookup d i).index.val :=
    congrArg Prod.snd (show (false,b.program) = OrderedSites.rows[n]
      from Option.some.inj (Option.some.inj h))
  have correct : b.target.arity = arity b.program :=
    eq_of_beq (List.all_eq_true.mp sizes (some b) (List.mem_of_getElem? bound))
  refine ⟨index,correct.trans ?_⟩
  rw [index]
  let j := (InnerJoin.lookup d i).index.val
  have eq := congrArg (fun xs : List Nat => xs[j]?) correctArity
  have lim : j < 4817 := (InnerJoin.lookup d i).index.isLt
  have known : j < OperandCorpus.programs.length := by rw [OperandCorpus.size]; exact lim
  simp only [List.getElem?_map,List.getElem?_range lim,List.getElem?_eq_getElem known,
    Option.map_some] at eq
  exact Option.some.inj eq

theorem immediate (n : Nat) (b : Binding) (bound : bindings[n]? = some (some b))
    (e : InnerReturns.Exit) (found : InnerExitIndex.exits[n]? = some e) :
    ∃ ops, e.mode = .inl ops := by
  have h := congrArg (fun xs : List (Option Bool) => xs[n]?) pending
  simp only [List.getElem?_map,List.getElem?_zipWith,bound,found,Option.map_some] at h
  have flag : false = InnerExitIndex.unchecked e := Option.some.inj (Option.some.inj h)
  cases choice : e.mode with
  | inl ops => exact ⟨_,rfl⟩
  | inr i => simp [InnerExitIndex.unchecked,choice] at flag

variable {ε : Type}

def raised : Outcome ε → Bool
  | .done _ => false
  | .trapped .. => true

theorem resumes (e : InnerReturns.Exit) (checked : ∃ ops, e.mode = .inl ops)
    (out : Outcome ε) :
    InnerReturns.resume id e (raised out) out = (raised out,out) := by
  obtain ⟨ops,h⟩ := checked
  cases out <;> simp [InnerReturns.resume,h,raised,InnerReturns.cleanup id (fun _ => rfl)]

theorem reached (a : Environment State) (j : Fin 3909)
    (s t : Store (World State)) (i : Nat)
    (hit : InnerEntry.run a j s true = (t,.out (.call i))) (entry : fetch a j)
    (b : Binding) (bound : bindings[(decoder j).offset+i]? = some (some b))
    (domain : ∀ (lt : i < (decoder j).count),
      let p := InnerJoin.lookup (decoder j) ⟨i,lt⟩
      ∀ (ok : OperandSites.atCall p a.regs) (args : Args),
        (∀ c, OperandSites.evaluate p a.regs ok c = some (.invoke args)) → valid args b.target.source)
    (sp : Nat) (left right : Nat → Nat) (x : InnerEnable.Input) (take : InnerEnable.Transfer ε)
    (feature : (x.sme || x.sve) = true) :
    InnerEntry.run a j s false = (t,.out (.call i)) ∧
    b.decoder = (decoder j).name ∧ b.localIndex = i ∧ b.target.name = (decoder j).target ∧
    ∃ (lt : i < (decoder j).count),
      let p := InnerJoin.lookup (decoder j) ⟨i,lt⟩
      b.program = p.index.val ∧
      ∃ (ok : OperandSites.atCall p a.regs) (args : Args) (after : Outcome (InnerEnable.Fault ε))
        (e : InnerReturns.Exit),
        args.length = b.target.arity ∧ valid args b.target.source ∧
        (∀ c, OperandSites.evaluate p a.regs ok c = some (.invoke args)) ∧
        execute false b.target args sp left x take t.state.2 = some after ∧
        execute true b.target args sp right x take t.state.2 = some after ∧
        InnerExitIndex.exits[(decoder j).offset+i]? = some e ∧
        InnerReturns.resume id e (raised after) after = (raised after,after) := by
  obtain ⟨path,lt,label,ok,args,e,len,agree,exit,_⟩ :=
    InnerCompletion.completion (β := Outcome (InnerEnable.Fault ε)) a j s t i hit entry
  obtain ⟨name,localId,target⟩ := names _ b bound _ label
  obtain ⟨prog,arity⟩ := site (decoder j) ⟨i,lt⟩ b bound
  obtain ⟨out,emitted,source⟩ := enabled b.target args sp left right x take t.state.2 feature
  exact ⟨path,name,localId,target,lt,prog,ok,args,out,e,len.trans arity.symm,
    domain lt ok args agree,agree,source,emitted,
    exit,resumes e (immediate _ _ bound _ exit) out⟩

#print axioms names
#print axioms site
#print axioms immediate
#print axioms resumes
#print axioms reached
end
end NiuePay.RemainingEffect
