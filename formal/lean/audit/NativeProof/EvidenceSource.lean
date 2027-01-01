-- Generated from the certificate schema of toolchain/nativeproof by evidence_decoder.sh.
namespace NativeProof.EvidenceSource
inductive Selector where
  | direct
  | expanded
  | contextual
  | focused
  | computed
  | sparse
  | thin
  | components
  | cases
  | induction
  | bounds
  | recursive
  | recursiveCore
  | congruence
  | pointwiseStore
  | relational
  | polynomial
  | abstract
  | frames
  | readChain
  | packedWord
  | frameObservations
  | guardedCalculation
  | rejectedCell
  | callFootprint
  | checkedCallValue
  | frameReturn
  | copyStep
  | pruned
  | grounded
  | concreteEncodings
  | wordCases
  | caseComponents
  | integerRelations
  | predicateFacts
  | functionBounds
  | boundedWords
  | tree
  | sliced
  | integerCuts
  | focusedCuts
  | control
  | finiteRange
  | invertedCases
  | contractCases
  | discreteCases
  | discreteRanges
  | affine
  | arithmeticClasses
  | affineClasses
  | liftedProducts
  deriving DecidableEq

inductive Step where
  | by (p0 : Selector)
  | guards
  | intro
  | split (p0 : BitVec 16)
  | premise (p0 : BitVec 16)
  | codec
  | refute
  | invert
  | specialize (p0 : BitVec 16) (p1 : BitVec 16)
  | witnessVar (p0 : BitVec 16)
  | exists (p0 : BitVec 16)
  | left
  | right
  | contracts
  | call (p0 : BitVec 16)
  | condition (p0 : BitVec 16)
  | recurrence
  | records
  deriving DecidableEq

def selectorName : Selector → String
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

inductive Payload where
  | text (s : String) | num (z : Int) | pair (a b : Nat)

def stepEncoding : Step → String × Option Payload
  | .by p0 => ("by", some (.text (selectorName p0)))
  | .guards => ("guards", none)
  | .intro => ("intro", none)
  | .split p0 => ("split", some (.num p0.toNat))
  | .premise p0 => ("premise", some (.num p0.toNat))
  | .codec => ("codec", none)
  | .refute => ("refute", none)
  | .invert => ("invert", none)
  | .specialize p0 p1 => ("specialize", some (.pair p0.toNat p1.toNat))
  | .witnessVar p0 => ("witness_var", some (.num p0.toNat))
  | .exists p0 => ("exists", some (.num p0.toInt))
  | .left => ("left", none)
  | .right => ("right", none)
  | .contracts => ("contracts", none)
  | .call p0 => ("call", some (.num p0.toNat))
  | .condition p0 => ("condition", some (.num p0.toNat))
  | .recurrence => ("recurrence", none)
  | .records => ("records", none)

inductive Kind where
  | tree | pruned | components | leaf
  deriving DecidableEq

def kind : Selector → Kind
  | .tree => .tree
  | .pruned => .pruned
  | .components | .cases | .induction | .caseComponents | .discreteRanges | .discreteCases | .contractCases | .invertedCases | .finiteRange | .control | .wordCases => .components
  | _ => .leaf

inductive Field where
  | profile | base | id | goal

def identityFields : List Field := [.profile, .base, .id, .goal]
def byteLimit : Nat := 2^20
def profile : String := "makoto-linear/3"
def profile4 : String := "makoto-linear/4"
def contiguous : String := "makoto-linear/4-contiguous/1"
def guardedPush : String := "makoto-linear/4-guarded-push/1"
def hostEquality : String := "makoto-linear/4-host-equality/1"
def cryptoEquality : String := "makoto-linear/4-crypto-equality/1"
def recordCases : String := "makoto-linear/4-record-cases/1"
def finiteCollections : String := "makoto-linear/4-finite-collections/1"
def constructorEquality : String := "makoto-linear/4-constructor-equality/1"
def recordSequences : String := "makoto-linear/4-record-sequences/1"
def finiteContracts : String := "makoto-linear/4-finite-contracts/1"
def contractModels : String := "makoto-linear/4-contract-models/1"
def symbolicModels : String := "makoto-linear/4-symbolic-models/1"
def closedStore : String := "makoto-linear/4-closed-store/1"
def recordPaths : String := "makoto-linear/4-record-paths/1"
def structuralWf : String := "makoto-linear/4-structural-wf/1"
def foldStep : String := "makoto-linear/4-fold-step/1"
def mapCancel : String := "makoto-linear/4-map-cancel/1"
def mapUpdates : String := "makoto-linear/4-map-updates/1"
def recordConcat : String := "makoto-linear/4-record-concat/1"
def joinedReads : String := "makoto-linear/4-joined-reads/1"
def branchReads : String := "makoto-linear/4-branch-reads/1"
def vectorSlice : String := "makoto-linear/4-vector-slice/1"
def fieldSlice : String := "makoto-linear/4-field-slice/1"
def frameReads : String := "makoto-linear/4-frame-reads/1"
def bigIntegers : String := "makoto-linear/4-big-integers/1"
def signedRanges : String := "makoto-linear/4-signed-ranges/1"
def offsetFrames : String := "makoto-linear/4-offset-frames/1"
def guardedData : String := "makoto-linear/4-guarded-data/1"
def closedConstructor : String := "makoto-linear/4-closed-constructor/1"

end NativeProof.EvidenceSource
