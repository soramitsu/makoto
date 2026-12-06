import audit.NativeProof.RecursiveSchemaProgram

/-! One concrete evaluator family that satisfies the hypotheses of the
declaration and composition theorems together, so they are consistent. Values
are integers, integer lists and propositions. Relations compare the integer
view, the sequence operations are Makoto's, a conditional evaluates only its
chosen arm and a recursive call is interpreted by the supplied function. It is
a consistency witness, not a source semantics: every quantifier ranges over
all values, a match takes its first arm, unknown builtins such as
`Makoto.Seq.update` evaluate to the integer 0, and lists compare by their
integer view 0. -/
namespace NativeProof.RecursiveSchemas
open Descent

inductive Val where
  | int (n : Int)
  | seq (s : List Int)
  | prop (p : Prop)

instance : Inhabited Val := ⟨.int 0⟩

def Val.asInt : Val → Int
  | .int n => n
  | _ => 0

def Val.asSeq : Val → List Int
  | .seq s => s
  | _ => []

def Val.holds : Val → Prop
  | .prop p => p
  | _ => False

def binopV (op : Op) (x y : Val) : Val :=
  match op with
  | .add => .int (x.asInt + y.asInt)
  | .sub => .int (x.asInt - y.asInt)
  | .mul => .int (x.asInt * y.asInt)
  | .div => .int (x.asInt / y.asInt)
  | .mod => .int (x.asInt % y.asInt)
  | .and => .prop (x.holds ∧ y.holds)
  | .or => .prop (x.holds ∨ y.holds)
  | .imp => .prop (x.holds → y.holds)
  | .iff => .prop (x.holds ↔ y.holds)
  | .le => .prop (x.asInt ≤ y.asInt)
  | .lt => .prop (x.asInt < y.asInt)
  | .ge => .prop (y.asInt ≤ x.asInt)
  | .gt => .prop (y.asInt < x.asInt)
  | .eq => .prop (x.asInt = y.asInt)
  | .ne => .prop (x.asInt ≠ y.asInt)

def valSem (T : Name → List Val → Val) : Sem Val where
  intV := .int
  asInt := Val.asInt
  asSeq := Val.asSeq
  holds := Val.holds
  binop := binopV
  notV x := .prop (¬x.holds)
  lenV x := .int (Makoto.Seq.len x.asSeq)
  getV s i := .int (Makoto.Seq.get s.asSeq i.asInt)
  subV s a b := .seq (Makoto.Seq.subrange s.asSeq a.asInt b.asInt)
  callee := T
  witness := .prop True
  int_view _ := rfl
  add_view _ _ := rfl
  sub_view _ _ := rfl
  div_view _ _ := rfl
  rel_view op r x y h := by
    cases op <;> simp [relation] at h <;> subst h <;> simp [binopV, Val.holds, Descent.holds]
  and_view _ _ := Iff.rfl
  not_view _ := Iff.rfl
  len_view _ := rfl
  slice_view _ _ _ := rfl

theorem valSem_withCallee (T T' : Name → List Val → Val) : (valSem T).withCallee T' = valSem T' := rfl

def constV (c : String) (vs : List Val) : Val :=
  if c = "Makoto.Seq.len" then
    match vs with
    | [s] => .int (Makoto.Seq.len s.asSeq)
    | _ => default
  else if c = "Makoto.Seq.get" then
    match vs with
    | [s, i] => .int (Makoto.Seq.get s.asSeq i.asInt)
    | _ => default
  else if c = "Makoto.Seq.subrange" then
    match vs with
    | [s, a, b] => .seq (Makoto.Seq.subrange s.asSeq a.asInt b.asInt)
    | _ => default
  else default

def applyV (own : Name) (T : Name → List Val → Val) (go : List Val → Val) (head : Term) (vs : List Val) : Val :=
  match head with
  | .specFn n => if n = own then go vs else T n vs
  | .const c => constV c vs
  | _ => default

open Classical in
mutual
noncomputable def evalT (own : Name) (T : Name → List Val → Val) (go : List Val → Val) :
    (Nat → Val) → Term → Val
  | ρ, .var id => ρ id
  | _, .int n => .int n
  | _, .leaf => default
  | _, .const _ => default
  | _, .specFn _ => default
  | _, .hole => default
  | ρ, .app head args => applyV own T go head (evalArgs own T go ρ args)
  | ρ, .infixE op a b => binopV op (evalT own T go ρ a) (evalT own T go ρ b)
  | ρ, .not a => .prop (¬(evalT own T go ρ a).holds)
  | ρ, .opaque1 a => evalT own T go ρ a
  | ρ, .opaque2 a b => binopV .add (evalT own T go ρ a) (evalT own T go ρ b)
  | ρ, .opaqueN xs => .seq ((evalArgs own T go ρ xs).map Val.asInt)
  | ρ, .quant b body => .prop (∀ x, (evalT own T go (bindV ρ b x) body).holds)
  | ρ, .letE b r body => evalT own T go (bindV ρ b (evalT own T go ρ r)) body
  | ρ, .cond w g x y =>
    if (evalT own T go ρ g).holds then evalT own T go (bindO ρ w (.prop True)) x
    else evalT own T go (bindO ρ w (.prop True)) y
  | ρ, .matchE s arms => evalArms own T go ρ (evalT own T go ρ s) arms
noncomputable def evalArgs (own : Name) (T : Name → List Val → Val) (go : List Val → Val) :
    (Nat → Val) → Terms → List Val
  | _, .nil => []
  | ρ, .cons t ts => evalT own T go ρ t :: evalArgs own T go ρ ts
noncomputable def evalArms (own : Name) (T : Name → List Val → Val) (go : List Val → Val) :
    (Nat → Val) → Val → Arms → Val
  | _, _, .nil => default
  | ρ, v, .cons binder t _ => evalT own T go (bindO ρ binder v) t
end

/-- The evaluator as an `Eval`. -/
noncomputable def evalE (own : Name) (T : Name → List Val → Val) : Eval Val :=
  fun go ρ t => evalT own T go ρ t

theorem evalArgs_evs (own : Name) (T : Name → List Val → Val) (go : List Val → Val) (ρ : Nat → Val) :
    ∀ ts, evalArgs own T go ρ ts = evs (evalE own T go ρ) ts
  | .nil => by simp [evalArgs, evs]
  | .cons t ts => by simp [evalArgs, evs, evalArgs_evs own T go ρ ts, evalE]

theorem evalArgs_length (own : Name) (T : Name → List Val → Val) (go : List Val → Val) (ρ : Nat → Val) :
    ∀ ts, (evalArgs own T go ρ ts).length = (evs (fun _ => (default : Val)) ts).length
  | .nil => by simp [evalArgs, evs]
  | .cons t ts => by simp [evalArgs, evs, evalArgs_length own T go ρ ts]

theorem eval_laws (own : Name) (T : Name → List Val → Val) : Laws (valSem T) own (evalE own T) where
  var _ _ _ := by simp [evalE, evalT]
  int _ _ _ := by simp [evalE, evalT, valSem]
  infixE _ _ _ _ _ := by simp [evalE, evalT, valSem]
  not _ _ _ := by simp [evalE, evalT, valSem]
  len _ _ _ := by simp [evalE, evalT, evalArgs, applyV, constV, valSem]
  get _ _ _ _ := by simp [evalE, evalT, evalArgs, applyV, constV, valSem]
  subrange _ _ _ _ _ := by simp [evalE, evalT, evalArgs, applyV, constV, valSem]
  self go ρ args := by simp [evalE, evalT, applyV, evalArgs_evs]
  callee go ρ n args ne := by simp [evalE, evalT, applyV, ne, evalArgs_evs, valSem]
  letE _ _ _ _ _ := by simp [evalE, evalT]

theorem eval_cond (own : Name) (T : Name → List Val → Val) : CondLaw (valSem T) (evalE own T) where
  yes go ρ w g x y h := by
    have h' : (evalT own T go ρ g).holds := h
    simp only [evalE, evalT, bindW, valSem]
    rw [if_pos h']
  no go ρ w g x y h := by
    have h' : ¬(evalT own T go ρ g).holds := h
    simp only [evalE, evalT, bindW, valSem]
    rw [if_neg h']

mutual
theorem eval_local (own : Name) (T : Name → List Val → Val) (go go' : List Val → Val) :
    ∀ (t : Term) (ρ : Nat → Val),
    (∀ b, Reach (valSem T) own (evalE own T) go ρ t b → go b = go' b) →
    evalT own T go ρ t = evalT own T go' ρ t
  | .var _, _, _ => by simp [evalT]
  | .int _, _, _ => by simp [evalT]
  | .leaf, _, _ => by simp [evalT]
  | .const _, _, _ => by simp [evalT]
  | .specFn _, _, _ => by simp [evalT]
  | .hole, _, _ => by simp [evalT]
  | .app head args, ρ, agree => by
    have vals := eval_localArgs own T go go' args ρ (fun b h => agree b (.args h))
    simp only [evalT]
    rw [← vals]
    cases head with
    | specFn n =>
      simp only [applyV]
      by_cases self : n = own
      · subst self
        simp only [if_true]
        apply agree
        rw [evalArgs_evs]
        exact .self
      · simp [self]
    | _ => simp [applyV]
  | .infixE op a b, ρ, agree => by
    simp only [evalT]
    rw [eval_local own T go go' a ρ (fun c h => agree c (.infixL h)),
      eval_local own T go go' b ρ (fun c h => agree c (.infixR h))]
  | .not a, ρ, agree => by
    simp only [evalT]
    rw [eval_local own T go go' a ρ (fun c h => agree c (.not h))]
  | .opaque1 a, ρ, agree => by
    simp only [evalT]
    exact eval_local own T go go' a ρ (fun c h => agree c (.op1 h))
  | .opaque2 a b, ρ, agree => by
    simp only [evalT]
    rw [eval_local own T go go' a ρ (fun c h => agree c (.op2L h)),
      eval_local own T go go' b ρ (fun c h => agree c (.op2R h))]
  | .opaqueN xs, ρ, agree => by
    simp only [evalT]
    rw [eval_localArgs own T go go' xs ρ (fun c h => agree c (.opN h))]
  | .quant b body, ρ, agree => by
    simp only [evalT]
    have each : ∀ x, evalT own T go (bindV ρ b x) body = evalT own T go' (bindV ρ b x) body :=
      fun x => eval_local own T go go' body _ (fun c h => agree c (.quant x h))
    simp only [each]
  | .letE b r body, ρ, agree => by
    simp only [evalT]
    have hr := eval_local own T go go' r ρ (fun c h => agree c (.letV h))
    have hb := eval_local own T go go' body (bindV ρ b (evalT own T go ρ r)) (fun c h => agree c (.letB h))
    rw [hb, hr]
  | .cond w g x y, ρ, agree => by
    simp only [evalT]
    have hg := eval_local own T go go' g ρ (fun c h => agree c (.guard h))
    rw [← hg]
    by_cases truth : (evalT own T go ρ g).holds
    · rw [if_pos truth, if_pos truth]
      exact eval_local own T go go' x _ (fun c h => agree c (.yes truth h))
    · rw [if_neg truth, if_neg truth]
      exact eval_local own T go go' y _ (fun c h => agree c (.no truth h))
  | .matchE s arms, ρ, agree => by
    simp only [evalT]
    have hs := eval_local own T go go' s ρ (fun c h => agree c (.scrut h))
    rw [← hs]
    exact eval_localArms own T go go' arms ρ _ (fun c h => agree c (.arm h))
theorem eval_localArgs (own : Name) (T : Name → List Val → Val) (go go' : List Val → Val) :
    ∀ (ts : Terms) (ρ : Nat → Val),
    (∀ b, ReachArgs (valSem T) own (evalE own T) go ρ ts b → go b = go' b) →
    evalArgs own T go ρ ts = evalArgs own T go' ρ ts
  | .nil, _, _ => by simp [evalArgs]
  | .cons t ts, ρ, agree => by
    simp only [evalArgs]
    rw [eval_local own T go go' t ρ (fun c h => agree c (.here h)),
      eval_localArgs own T go go' ts ρ (fun c h => agree c (.there h))]
theorem eval_localArms (own : Name) (T : Name → List Val → Val) (go go' : List Val → Val) :
    ∀ (arms : Arms) (ρ : Nat → Val) (v : Val),
    (∀ b, ReachArms (valSem T) own (evalE own T) go ρ arms b → go b = go' b) →
    evalArms own T go ρ v arms = evalArms own T go' ρ v arms
  | .nil, _, _, _ => by simp [evalArms]
  | .cons binder t _, ρ, v, agree => by
    simp only [evalArms]
    exact eval_local own T go go' t _ (fun c h => agree c (.here v h))
end

theorem eval_isLocal (own : Name) (T : Name → List Val → Val) : Local (valSem T) own (evalE own T) :=
  fun go go' ρ t agree => eval_local own T go go' t ρ agree

/-! The callees a body consults, with their arities. -/

mutual
def calls : Term → List (Name × Nat)
  | .app head args =>
    (match head with
      | .specFn n => [(n, argCount args)]
      | _ => []) ++ calls head ++ callsArgs args
  | .infixE _ a b => calls a ++ calls b
  | .not a => calls a
  | .opaque1 a => calls a
  | .opaque2 a b => calls a ++ calls b
  | .opaqueN xs => callsArgs xs
  | .quant _ body => calls body
  | .letE _ r body => calls r ++ calls body
  | .cond _ g x y => calls g ++ calls x ++ calls y
  | .matchE s arms => calls s ++ callsArms arms
  | _ => []
def callsArgs : Terms → List (Name × Nat)
  | .nil => []
  | .cons t ts => calls t ++ callsArgs ts
def callsArms : Arms → List (Name × Nat)
  | .nil => []
  | .cons _ t rest => calls t ++ callsArms rest
def argCount : Terms → Nat
  | .nil => 0
  | .cons _ ts => argCount ts + 1
end

theorem evalArgs_count (own : Name) (T : Name → List Val → Val) (go : List Val → Val) (ρ : Nat → Val) :
    ∀ ts, (evalArgs own T go ρ ts).length = argCount ts
  | .nil => by simp [evalArgs, argCount]
  | .cons t ts => by simp [evalArgs, argCount, evalArgs_count own T go ρ ts]

/-- Tables that agree on every consulted callee at its arity give the same value. -/
def TablesAgree (own : Name) (cs : List (Name × Nat)) (T T' : Name → List Val → Val) : Prop :=
  ∀ p ∈ cs, p.1 ≠ own → ∀ vs : List Val, vs.length = p.2 → T p.1 vs = T' p.1 vs

mutual
theorem eval_tables (own : Name) (T T' : Name → List Val → Val) (go : List Val → Val) :
    ∀ (t : Term) (ρ : Nat → Val), TablesAgree own (calls t) T T' → evalT own T go ρ t = evalT own T' go ρ t
  | .var _, _, _ => by simp [evalT]
  | .int _, _, _ => by simp [evalT]
  | .leaf, _, _ => by simp [evalT]
  | .const _, _, _ => by simp [evalT]
  | .specFn _, _, _ => by simp [evalT]
  | .hole, _, _ => by simp [evalT]
  | .app head args, ρ, agree => by
    have vals := eval_tablesArgs own T T' go args ρ
      (fun p hp => agree p (by simp only [calls]; exact List.mem_append_right _ hp))
    simp only [evalT]
    rw [vals]
    cases head with
    | specFn n =>
      simp only [applyV]
      by_cases self : n = own
      · simp [self]
      · simp only [self, if_false]
        apply agree (n, argCount args) (by simp [calls]) self
        exact evalArgs_count own T' go ρ args
    | _ => simp [applyV]
  | .infixE op a b, ρ, agree => by
    simp only [evalT]
    rw [eval_tables own T T' go a ρ (fun p hp => agree p (by simp [calls, hp])),
      eval_tables own T T' go b ρ (fun p hp => agree p (by simp [calls, hp]))]
  | .not a, ρ, agree => by
    simp only [evalT]
    rw [eval_tables own T T' go a ρ (fun p hp => agree p (by simp [calls, hp]))]
  | .opaque1 a, ρ, agree => by
    simp only [evalT]
    exact eval_tables own T T' go a ρ (fun p hp => agree p (by simp [calls, hp]))
  | .opaque2 a b, ρ, agree => by
    simp only [evalT]
    rw [eval_tables own T T' go a ρ (fun p hp => agree p (by simp [calls, hp])),
      eval_tables own T T' go b ρ (fun p hp => agree p (by simp [calls, hp]))]
  | .opaqueN xs, ρ, agree => by
    simp only [evalT]
    rw [eval_tablesArgs own T T' go xs ρ (fun p hp => agree p (by simp [calls, hp]))]
  | .quant b body, ρ, agree => by
    simp only [evalT]
    have each : ∀ x, evalT own T go (bindV ρ b x) body = evalT own T' go (bindV ρ b x) body :=
      fun x => eval_tables own T T' go body _ (fun p hp => agree p (by simp [calls, hp]))
    simp only [each]
  | .letE b r body, ρ, agree => by
    simp only [evalT]
    rw [eval_tables own T T' go r ρ (fun p hp => agree p (by simp [calls, hp])),
      eval_tables own T T' go body _ (fun p hp => agree p (by simp [calls, hp]))]
  | .cond w g x y, ρ, agree => by
    simp only [evalT]
    rw [eval_tables own T T' go g ρ (fun p hp => agree p (by simp [calls, hp])),
      eval_tables own T T' go x _ (fun p hp => agree p (by simp [calls, hp])),
      eval_tables own T T' go y _ (fun p hp => agree p (by simp [calls, hp]))]
  | .matchE s arms, ρ, agree => by
    simp only [evalT]
    rw [eval_tables own T T' go s ρ (fun p hp => agree p (by simp [calls, hp]))]
    exact eval_tablesArms own T T' go arms ρ _ (fun p hp => agree p (by simp [calls, hp]))
theorem eval_tablesArgs (own : Name) (T T' : Name → List Val → Val) (go : List Val → Val) :
    ∀ (ts : Terms) (ρ : Nat → Val), TablesAgree own (callsArgs ts) T T' →
    evalArgs own T go ρ ts = evalArgs own T' go ρ ts
  | .nil, _, _ => by simp [evalArgs]
  | .cons t ts, ρ, agree => by
    simp only [evalArgs]
    rw [eval_tables own T T' go t ρ (fun p hp => agree p (by simp [callsArgs, hp])),
      eval_tablesArgs own T T' go ts ρ (fun p hp => agree p (by simp [callsArgs, hp]))]
theorem eval_tablesArms (own : Name) (T T' : Name → List Val → Val) (go : List Val → Val) :
    ∀ (arms : Arms) (ρ : Nat → Val) (v : Val), TablesAgree own (callsArms arms) T T' →
    evalArms own T go ρ v arms = evalArms own T' go ρ v arms
  | .nil, _, _, _ => by simp [evalArms]
  | .cons binder t _, ρ, v, agree => by
    simp only [evalArms]
    exact eval_tables own T T' go t _ (fun p hp => agree p (by simp [callsArms, hp]))
end

/-- The admitted declarations of a program evaluated by `evalE`. -/
theorem eval_declOk (d : Decl) (m : Measure) (hm : d.measure = some m)
    (adm : Admitted d.name m d.pids d.body) :
    DeclOk (valSem default) evalE d := by
  unfold DeclOk
  rw [hm]
  exact ⟨adm, fun T => ⟨eval_laws d.name T, eval_isLocal d.name T⟩⟩

end NativeProof.RecursiveSchemas
