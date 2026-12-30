import HostTypedSpecArithmetic

/-! Compare the complete argument list with the declaration before
    admitting a contract call. Check the result carrier from the body
    for the acyclic tables. This concerns carriers, not satisfaction
    of a specification function's preconditions. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {m : Meaning} {r : Table} {t : Schema.Ty}
  {v : Value} {d : Image} {w : IntTy} {i j : Nat} {e a b : Spec} {view : View}
variable {g : SpecFn} {xs : List Spec} {ds : List Image}

def numberBody : Spec → Bool
  | ⟨.Binary .Add ..,_,_⟩ | ⟨.Binary .Sub ..,_,_⟩ | ⟨.Binary .Div ..,_,_⟩
  | ⟨.Binary .Mod ..,_,_⟩ | ⟨.Neg _,_,_⟩ | ⟨.Machine .BitXor .U32 [_,_],_,_⟩ => true
  | ⟨.If _ a b,_,_⟩ => numberBody a && numberBody b
  | _ => false

theorem produced (ok : numberBody e = true) :
    ∃ n, @mean m p view e = .int n := by
  induction e using numberBody.induct <;> simp only [numberBody,Bool.and_eq_true] at ok <;>
    first | contradiction | (simp only [mean,meanBinary]; exact ⟨_,rfl⟩) | skip
  rename_i ia ib
  rw [mean,either]
  split
  · exact ia ok.1
  exact ib ok.2

def pairBody : Spec → Bool
  | ⟨.SeqPush ⟨.SeqPush ⟨.SeqEmpty,_,_⟩ a,_,_⟩ b,_,_⟩ => numberBody a && numberBody b
  | _ => false

theorem pairProduced (ok : pairBody e = true) :
    ∃ xs, @mean m p view e = row xs ∧ xs.length = 2 := by
  unfold pairBody at ok
  split at ok <;> try contradiction
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨x,xv⟩ := produced (m := m) (p := p) (view := view) left
  obtain ⟨y,yv⟩ := produced (m := m) (p := p) (view := view) right
  exact ⟨[x,y],by rw [mean,mean,mean,xv,yv]; rfl,rfl⟩

def resultShape (r : Table) (i n : Nat) (t : Schema.Ty) (e : Spec) : Bool :=
  match r,i,n,t with
  | .acyclic,_,_,.Bool => true
  | .acyclic,_,_,.Seq .MathInt => pairBody e
  | .acyclic,_,_,.MathInt | .acyclic,_,_,.Int _ => numberBody e
  | .sum,0,1,.MathInt | .total,0,2,.Int .U8 | .total,1,2,.Int .U8
  | .service,0,2,.MathInt | .service,1,1,.Bool => true
  | _,_,_,_ => false

def call (p : Schema.Program) (r : Table) (i : Nat) (xs : List Spec) (t : Schema.Ty) : Bool :=
  (p.specFns[i]?).any fun g =>
    decide (g.params = List.range xs.length ∧ g.locals.map (·.ty) = xs.map (·.ty) ∧
      g.ret = t ∧ g.body.ty = t) && resultShape r i xs.length t g.body

theorem declared (ok : call p r i xs t = true) :
    ∃ g, p.specFns[i]? = some g ∧ g.params = List.range xs.length ∧
      g.locals.map (·.ty) = xs.map (·.ty) ∧ g.ret = t ∧ g.body.ty = t ∧
      resultShape r i xs.length t g.body = true := by
  simp only [call,Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨g,idx,⟨params,types,ret,body⟩,result⟩ := ok
  exact ⟨g,idx,params,types,ret,body,result⟩

theorem application (defs : accepts p r = true) (ok : call p r i xs t = true)
    (len : ds.length = xs.length) :
    let m := interpretation p r
    Rep p t (if isBool p t then judged (@Meaning.truth m i ds) else @Meaning.value m i ds) := by
  obtain ⟨g,idx,_,_,_,_,shape⟩ := declared ok
  rw [← len] at shape
  dsimp only
  have base (h : r = .acyclic) :
      @Meaning.value (interpretation p r) i ds = @mean (interpretation p r) p (.given g ds) g.body := by
    subst r
    have law : Follows p (interpretation p .acyclic) :=
      meaningFollows (Bool.and_eq_true_iff.mp defs).1
    exact (law _ _ _ idx).1
  unfold resultShape at shape
  split at shape <;> try contradiction
  all_goals first
    | exact flag _
    | (rw [base rfl]; exact produced shape)
    | (rw [base rfl]; obtain ⟨xs,result,_⟩ := pairProduced shape; exact ⟨xs,result⟩)
    | (match ds with
       | [_] | [_,_] => first | exact ⟨_,rfl⟩ | (simp only [List.length_cons,List.length_nil] at *; omega)
       | [] | _::_::_::_ => (simp only [List.length_cons,List.length_nil] at *; omega))

#print axioms produced
#print axioms pairProduced
#print axioms declared
#print axioms application
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications
