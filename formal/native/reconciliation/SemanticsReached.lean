import SemanticsABI

/-! Restrict the execution proof to selected calls. We need neither an
encoding of all mathematical states into a finite register bank nor a
total semantics of cleanup for malformed heaps. -/
namespace NiuePay.SemanticsReached
open SemanticsPending SemanticsDecode SemanticsABI InnerCleanup InnerReturns
open InnerChain (decoder)
open InnerRealized
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
noncomputable section

variable {α : Type} (d : Image α)

def safe : List Op → Heap → Prop
  | [], _ => True
  | .drop :: ops, h => (∀ w ∈ d.destroy h, Allowed (occupied d) w) ∧ safe ops (drop d h)
  | _ :: ops, h => safe ops h

def path (e : Exit) (b : Bool) :=
  match e.mode,b with
  | .inl ops,true => ops
  | _,_ => e.normal

theorem preservedBytes (ops : List Op) (h : Heap) (ok : safe d ops h) :
    Preserved (occupied d) h (tail (drop d) ops h) := by
  induction ops generalizing h with
  | nil => intro _ _ _ _; rfl
  | cons op ops ih =>
    cases op with
    | drop =>
      change (∀ w ∈ d.destroy h, Allowed (occupied d) w) ∧ _ at ok
      intro p mem i hit
      exact (ih _ ok.2 p mem i hit).trans (SemanticsPending.cleanup _ _ h ok.1 p mem i hit)
    | _ => exact ih _ ok

theorem observed (h k : Heap) (b : Bool) (ok : Preserved (occupied d) h k) :
    observe (runtime d) b k = observe (runtime d) b h := by
  have regs : Preserved d.regs h k := by
    intro p mem
    exact ok p (by simp [occupied,mem])
  have eq : (runtime d).state k = (runtime d).state h := congrArg d.decode (window_eq regs)
  have live : (runtime d).payload k = (runtime d).payload h := by
    change SemanticsABI.fault d _ = SemanticsABI.fault d _
    simp only [SemanticsABI.fault,window_eq ok]
  simp only [observe,eq,live]

def returns (name : String) (e : Exit) (post : Heap) :=
  ∀ i, e.mode = .inr i → ∀ entry ∈ SemanticsLink.roots, entry.name = name →
    SemanticsLink.Returned entry (pending d.flag post)

theorem resumed (name : String) (e : Exit) (post : Heap)
    (keys : ∀ i, e.mode = .inr i → InnerExitIndex.names[i]? = some name)
    (trace : returns d name e post)
    (privateWrites : safe d (path e (pending d.flag post)) post) :
    let y := finish (runtime d) e post
    observe (runtime d) y.1 y.2 = result (runtime d) post := by
  have eq := observed d _ _ (pending d.flag post) (preservedBytes d _ post privateWrites)
  change (let y := InnerReturns.resume (drop d) e (pending d.flag post) post
          observe (runtime d) y.1 y.2 = observe (runtime d) (pending d.flag post) post)
  cases test : e.mode with
  | inl ops =>
    cases fb : pending d.flag post <;>
      simpa only [InnerReturns.resume,path,test,fb] using eq
  | inr i =>
    obtain ⟨r,mem,_,named⟩ := SemanticsLink.root (keys i test)
    obtain ⟨b,resets,_,proof⟩ := trace i test r mem named
    have clear : pending d.flag post = false :=
      SemanticsLink.noPending (List.mem_append.mpr (.inl mem)) proof
    simpa only [InnerReturns.resume,path,test,clear] using eq

/-- A successful call has no tag or payload premise. For a fault we
read the tag at the actual address, before masking private bytes. -/
inductive Encoded (h : Heap) : Answer α → Prop
  | ok (x : Input α) (clear : pending d.flag h = false) (read : machine d h = x) :
      Encoded h (.ok x)
  | fault (x : Input α) (kind arg loc : String)
      (raised : pending d.flag h = true) (read : machine d h = x)
      (tag : kinds[le32 d.exception h]? = some kind)
      (payload : d.readFault kind (window (occupied d) h) = (arg,loc)) :
      Encoded h (.thrown x (.error kind arg loc))

theorem tagBytes (h : Heap) :
    le32 d.exception (window (occupied d) h) = le32 d.exception h := by
  have same (i : Nat) (lo : d.exception ≤ i) (hi : i < d.exception + 16) :
      window (occupied d) h i = h i := by
    have found : (occupied d).any (fun p => decide (p.base ≤ i ∧ i < p.base+p.size)) = true :=
      List.any_eq_true.mpr ⟨⟨d.exception,16⟩,by simp [occupied],decide_eq_true ⟨lo,hi⟩⟩
    exact if_pos found
  simp only [le32,octet,same d.exception (by omega) (by omega),
    same (d.exception+1) (by omega) (by omega),same (d.exception+2) (by omega) (by omega),
    same (d.exception+3) (by omega) (by omega)]

theorem recover {h : Heap} {v : Answer α} (encoded : Encoded d h v) :
    result (runtime d) h = v := by
  cases encoded with
  | ok x clear read => simp [result,observe,runtime,clear,read]
  | fault x kind arg loc raised read tag payload =>
    simp [result,observe,runtime,raised,read,SemanticsABI.fault,tagBytes,tag,payload]

abbrev Oracle (α : Type) := String → List Scalar.Arg → Input α → Answer α
variable (m : Model α Heap)

def Selected (a : Environment α) (j : Fin 3909) (s : Input α) :=
  ∃ isa pc word before after fn xs, ∃ w : TopControl.World α,
    Dispatch.decode false isa word before = (after,.call fn xs) ∧
    w.see = after ∧ TopControl.Terminal.lookup fn = none ∧ Fits isa word ∧ position fn = some j ∧
    a = issued (m.read isa pc fn xs w) isa word ∧ s = m.load w

/-- A real position, environment, pre-call path, operand vector and exit.
The input is the world *after* early helpers have finished. -/
def Reached (name : String) (args : List Scalar.Arg) (t : Input α) (e : Exit) :=
  ∃ a j s i, Selected m a j s ∧ (decoder j).target = name ∧
    InnerEntry.run a j s true = (t,.out (.call i)) ∧
    InnerExitIndex.exits[(decoder j).offset+i]? = some e ∧
    ∃ (bound : i < (decoder j).count),
      let site := InnerJoin.lookup (decoder j) ⟨i,bound⟩
      ∃ ok : OperandSites.atCall site a.regs,
        OperandSites.evaluate site a.regs ok true = some (.invoke args)

def post (n : String) (args : List Scalar.Arg) (x : Input α) :=
  d.invoke n args (enter d x)

/-- The witness must be allowed by the body relation at the actual
loaded state. The entry and the trace need only be justified here. -/
def Obligations (spec : InnerCompletion.Spec α) :=
  ∀ name args t e, Reached m name args t e →
    let h := post d name args t
    machine d (d.init t) = t ∧
    returns d name e h ∧ safe d (path e (pending d.flag h)) h ∧
    ∃ v, spec name args (machine d (enter d t)) v ∧ Encoded d h v

def resolve : Oracle α := fun name args t => result (runtime d) (post d name args t)

def Permitted (spec : InnerCompletion.Spec α) (pick : Oracle α) :=
  ∀ n args t e, Reached m n args t e → spec n args t (pick n args t)

theorem permitted (spec : InnerCompletion.Spec α) (apart : ∀ p ∈ d.regs, ¬ Contains p d.flag)
    (proof : Obligations d m spec) : Permitted m spec (resolve d) := by
  intro name args t e used
  obtain ⟨initial,_,_,v,legal,value⟩ := proof name args t e used
  have pres : Preserved d.regs (d.init t) (enter d t) := by
    intro p mem i hit
    have ne : i ≠ d.flag := fun eq => apart p mem (eq ▸ hit)
    simp [enter,store,ne]
  have eq : machine d (enter d t) = t := (congrArg d.decode (window_eq pres)).trans initial
  rw [eq,← recover d value] at legal
  exact legal

def withOracle (pick : Oracle α) : Model α Heap :=
  {m with cpu := {cpu d with sail := pick}}

def Corresponds (pick : Oracle α) :=
  ∀ name args t e, Reached m name args t e →
    let h := post d name args t
    returns d name e h ∧ safe d (path e (pending d.flag h)) h ∧ resolve d name args t = pick name args t

variable (pick : Oracle α)

theorem paired (ok : Corresponds d m pick) (a : Environment α) (j : Fin 3909) (s : Input α)
    (selected : Selected m a j s) (entry : InnerEntry.fetch a j) :
    ∃ out, ∀ side, complete (withOracle d m pick).cpu a j s side = some out := by
  have sameRun : ∀ side, InnerEntry.run a j s side = InnerEntry.run a j s true := by
    intro side
    cases side
    · exact (InnerEntry.same a j s).symm
    · rfl
  obtain ⟨t,choice,h⟩ : ∃ t choice, InnerEntry.run a j s true = (t,choice) := ⟨_,_,rfl⟩
  cases choice with
  | exception f => exact ⟨.early t (.exception f),fun side => by simp only [complete,sameRun side,h]⟩
  | out exit =>
    cases exit with
    | quiet => exact ⟨.early t (.out .quiet),fun side => by simp only [complete,sameRun side,h]⟩
    | assertion => exact ⟨.early t (.out .assertion),fun side => by simp only [complete,sameRun side,h]⟩
    | undefined => exact ⟨.early t (.out .undefined),fun side => by simp only [complete,sameRun side,h]⟩
    | call i =>
      obtain ⟨_,bound,label,guard,args,_,values⟩ := InnerInvocation.arguments a j s t i h entry
      obtain ⟨e,found,_,keys⟩ := InnerExitIndex.lookup _ _ label
      let n := (decoder j).target
      have used : Reached m n args t e := ⟨a,j,s,i,selected,rfl,h,found,bound,guard,values true⟩
      obtain ⟨trace,priv,matchResult⟩ := ok n args t e used
      have eq : ∀ side, answer (withOracle d m pick).cpu n args t e side = pick n args t := by
        intro side
        cases side
        · rfl
        · exact (resumed d n e (post d n args t) keys trace priv).trans matchResult
      refine ⟨.invoked n args t (pick n args t),fun side => ?_⟩
      unfold n at eq ⊢
      simp only [complete,sameRun side,h,send,dif_pos bound,dif_pos guard,values side,found,eq side]

open TopControl

theorem body_eq (ok : Corresponds d m pick) (isa : String) (pc word : Nat)
    (before after : Int) (fn : String) (xs : List Nat)
    (hit : Dispatch.decode false isa word before = (after,.call fn xs)) (w : World α)
    (seen : w.see = after) :
    body (withOracle d m pick) true isa pc word fn xs w =
    body (withOracle d m pick) false isa pc word fn xs w := by
  unfold body
  cases h : Terminal.lookup fn with
  | some p => exact congrArg some (terminals _ p xs w)
  | none =>
    have unlisted : fn ∉ leaves := fun mem => by
      have found := List.all_eq_true.mp leaves_known fn mem
      simp [h] at found
    by_cases fits : Fits isa word
    · let a := m.read isa pc fn xs w
      obtain ⟨_,j,pos,_,entry⟩ := selectPosition groups a hit unlisted fits
      have used : Selected m (issued a isa word) j (m.load w) :=
        ⟨isa,pc,word,before,after,fn,xs,w,hit,seen,h,fits,pos,rfl,rfl⟩
      obtain ⟨out,eq⟩ := paired d m pick ok _ _ _ used entry
      have both := (eq true).trans (eq false).symm
      simp [fits,pos,withOracle,a] at both ⊢
      rw [both]
    · simp [fits]

theorem handlers_eq (ok : Corresponds d m pick) (other : Handler α) :
    handlers (withOracle d m pick) other true = handlers (withOracle d m pick) other false := by
  funext symbol args w
  unfold handlers link
  cases instructionSet symbol with
  | none => rfl
  | some isa =>
    match args with
    | [] | [_] | _::_::_::_ => rfl
    | [pc,word] =>
      simp only [Dispatch.decode_eq]
      cases hit : Dispatch.decode false isa word w.see with
      | mk after action =>
        cases action with
        | undefined | constrained => rfl
        | call fn xs =>
          have both := body_eq d m pick ok isa pc word _ after fn xs hit {w with see := after} rfl
          simp only [SemanticsDecode.resume,both]

theorem steps (ok : Corresponds d m pick) (other : Handler α) (depth count : Nat) :
    Relation.record (run patched (handlers (withOracle d m pick) other true) depth .step []) count =
    Relation.record (run sail (handlers (withOracle d m pick) other false) depth .step []) count := by
  rw [patched_unrestricted,handlers_eq d m pick ok other]


/-- One resolution works simultaneously for every bound, initial world and
outside handler. The choice of body answers cannot depend on the depth,
the remaining step count or the caller's cleanup. -/
theorem refinement (spec : InnerCompletion.Spec α) (apart : ∀ p ∈ d.regs, ¬ Contains p d.flag)
    (ok : Obligations d m spec) :
    ∃ choice, Permitted m spec choice ∧ ∀ (other : Handler α) (depth count : Nat),
      Relation.record (run patched (handlers (withOracle d m d.sail) other true) depth .step []) count =
      Relation.record (run sail (handlers (withOracle d m choice) other false) depth .step []) count := by
  have same : Corresponds d m (resolve d) := by
    intro name args t e used
    obtain ⟨_,tr,privateWrites,_⟩ := ok name args t e used
    exact ⟨tr,privateWrites,rfl⟩
  exact ⟨resolve d,permitted d m spec apart ok,steps d m (resolve d) same⟩

theorem fixed (apart : ∀ p ∈ d.regs, ¬ Contains p d.flag)
    (ok : Obligations d m (fun n args t v => v = d.sail n args t))
    (other : Handler α) (depth count : Nat) :
    Relation.record (run patched (handlers (withOracle d m d.sail) other true) depth .step []) count =
    Relation.record (run sail (handlers (withOracle d m d.sail) other false) depth .step []) count := by
  apply steps
  intro name args t e used
  obtain ⟨_,tr,privateWrites,_⟩ := ok name args t e used
  exact ⟨tr,privateWrites,permitted d m _ apart ok name args t e used⟩

#print axioms refinement
#print axioms fixed
#print axioms preservedBytes
#print axioms observed
#print axioms resumed
#print axioms tagBytes
#print axioms recover
#print axioms permitted
#print axioms paired
#print axioms body_eq
#print axioms handlers_eq
#print axioms steps

end
end NiuePay.SemanticsReached
