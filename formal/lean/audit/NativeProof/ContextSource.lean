/- Generated from the context simplifier in np_context.mkt. -/
namespace NativeProof.ContextSubstitution

def visitsQuantifier (isOuter : Bool) : Bool := !isOuter
def learnedRelation (l r : α) : Prop := l = r
def splitRelation (p q : Prop) : Prop := p ∧ q

end NativeProof.ContextSubstitution
