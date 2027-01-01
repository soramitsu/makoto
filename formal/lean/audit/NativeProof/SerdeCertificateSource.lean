-- Record of revision 48cecfbf: the expanded serde Serialize implementations of that revision.
import audit.NativeProof.SerdeValueWriter

namespace NativeProof.SerdeCertificateSource
open SerdeValueWriter EvidenceSource EvidenceReplay EvidenceObjectOrder

def uint (n : Nat) : Value := .number (.nonnegative n)
def sint : Int → Value
  | .ofNat n => uint n
  | .negSucc n => .number (.negative (.negSucc n))

def selector : Selector → String
  | .direct => "direct"
  | .expanded => "expanded"
  | .contextual => "contextual"
  | .focused => "focused"
  | .computed => "computed"
  | .sparse => "sparse"
  | .thin => "thin"
  | .components => "components"
  | .cases => "cases"
  | .induction => "induction"
  | .bounds => "bounds"
  | .recursive => "recursive"
  | .recursiveCore => "recursive_core"
  | .congruence => "congruence"
  | .pointwiseStore => "pointwise_store"
  | .relational => "relational"
  | .polynomial => "polynomial"
  | .abstract => "abstract"
  | .frames => "frames"
  | .readChain => "read_chain"
  | .packedWord => "packed_word"
  | .frameObservations => "frame_observations"
  | .guardedCalculation => "guarded_calculation"
  | .rejectedCell => "rejected_cell"
  | .callFootprint => "call_footprint"
  | .checkedCallValue => "checked_call_value"
  | .frameReturn => "frame_return"
  | .copyStep => "copy_step"
  | .pruned => "pruned"
  | .grounded => "grounded"
  | .concreteEncodings => "concrete_encodings"
  | .wordCases => "word_cases"
  | .caseComponents => "case_components"
  | .integerRelations => "integer_relations"
  | .predicateFacts => "predicate_facts"
  | .functionBounds => "function_bounds"
  | .boundedWords => "bounded_words"
  | .tree => "tree"
  | .sliced => "sliced"
  | .integerCuts => "integer_cuts"
  | .focusedCuts => "focused_cuts"
  | .control => "control"
  | .finiteRange => "finite_range"
  | .invertedCases => "inverted_cases"
  | .contractCases => "contract_cases"
  | .discreteCases => "discrete_cases"
  | .discreteRanges => "discrete_ranges"
  | .affine => "affine"
  | .arithmeticClasses => "arithmetic_classes"
  | .affineClasses => "affine_classes"
  | .liftedProducts => "lifted_products"

def stepValue : Step → Value
  | .by p0 => .object [("by",.string (selector p0))]
  | .guards => .string "guards"
  | .intro => .string "intro"
  | .split p0 => .object [("split",uint p0.toNat)]
  | .premise p0 => .object [("premise",uint p0.toNat)]
  | .codec => .string "codec"
  | .refute => .string "refute"
  | .invert => .string "invert"
  | .specialize p0 p1 => .object [("specialize",.array [uint p0.toNat,uint p1.toNat])]
  | .witnessVar p0 => .object [("witness_var",uint p0.toNat)]
  | .exists p0 => .object [("exists",sint p0.toInt)]
  | .left => .string "left"
  | .right => .string "right"
  | .contracts => .string "contracts"
  | .call p0 => .object [("call",uint p0.toNat)]
  | .condition p0 => .object [("condition",uint p0.toNat)]
  | .recurrence => .string "recurrence"
  | .records => .string "records"

def fieldValue (c : Cert) : Key → Value
  | .profile => .string c.profile
  | .base => .string (EvidenceDigest.spelling c.base)
  | .id => .string c.id
  | .goal => .string (EvidenceDigest.spelling c.goal)
  | .translation => .string (selector c.translation)
  | .components => .array (c.parts.map (fun x0 => .string (selector x0)))
  | .cuts => .array (c.cuts.map (fun x0 => uint x0.toNat))
  | .steps => .array (c.steps.map (fun x0 => stepValue x0))
  | .prepared => .bool c.prepared
  | .weights => .array (c.weights.map (fun x0 => .array (x0.map (fun x1 => uint x1.toNat))))

def structKeys (c : Cert) : List Key :=
  [.profile] ++
  [.base] ++
  [.id] ++
  [.goal] ++
  [.translation] ++
  (if c.parts.isEmpty then [] else [.components]) ++
  (if c.cuts.isEmpty then [] else [.cuts]) ++
  (if c.steps.isEmpty then [] else [.steps]) ++
  (if c.prepared then [.prepared] else []) ++
  [.weights]

def members (c : Cert) := (structKeys c).map (fun k => (name k,fieldValue c k))

end NativeProof.SerdeCertificateSource
