import CubicalSignatureNativeCoarseSpanArrowReplacement
import SyntacticCwFHammockHorizontalSubcomplex

namespace NatCubical.Glue.Sections.SignatureNativeCoarseSpanHorizontalReplacement

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativeVaryingReedySpans (JointSpan)
open SignatureNativeMarkedTransportRowLifts (RelativeEndpointFills)
open SignatureNativeVaryingMarkedTransportRows (spanMarks)
open SignatureNativeJointSpanMatching (JointMarked)
open SignatureNativeCoarseSpanArrowReplacement (diagram toNatural backNatural to_jointMarked diagram_coarse graphNatural graph_coarse graph_to graph_back)
open SignatureSimplicialRealization (Simplicial)
open SyntacticCwF.Hammock (rawMappingSpace)
open SyntacticCwF.Hammock.HorizontalReplacement (Setup Sweep expandRaw strongBackwards expands_strong)

universe u
noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} (ends : Bool → Endpoint S)
  (fills : RelativeEndpointFills ends)

def setup : Setup (spanMarks ends) JointMarked where
  apex := diagram ends fills
  cover := toNatural ends fills
  exit := backNatural ends fills
  coverIn := to_jointMarked ends fills
  coverMarked f := (to_jointMarked ends fills f).1.1
  apexMarked := diagram_coarse ends fills

def sweep : Sweep (spanMarks ends) (setup ends fills) where
  graph := graphNatural ends fills
  graphMarked := graph_coarse ends fills
  coverReads := graph_to ends fills
  exitReads := graph_back ends fills

/-- In every degree and through arbitrary earlier square changes,
    the originally presented coarse signed word can be expanded
    using only jointly marked backward columns. -/
def expansion (X Y : JointSpan ends) :
    Simplicial.Map (rawMappingSpace (spanMarks ends) X Y) (rawMappingSpace (spanMarks ends) X Y) :=
  expandRaw (spanMarks ends) (setup ends fills) X Y

theorem expandsJoint (X Y : JointSpan ends) {n : Nat}
    (word : (rawMappingSpace (spanMarks ends) X Y).grade n) :
    strongBackwards (spanMarks ends) (V := JointMarked) ((expansion ends fills X Y).apply word) :=
  expands_strong (spanMarks ends) (setup ends fills) word

/-- A full original coarse ladder is compared to its horizontally
    joint-marked expansion by the actual marked graph homotopy.
    The input words are unreduced; both outputs use the canonical
    reduced hammock normalization. -/
def expansionHomotopy (X Y : JointSpan ends) :=
  SyntacticCwF.Hammock.HorizontalReplacement.expansionHomotopy (spanMarks ends) (setup ends fills)
    (sweep ends fills) X Y

/-- The expansion factors through the actual reduced subcomplex in
    which backward components have the joint marks and vertical
    components retain their coarse marks. -/
def expansionIntoJointBackwards (X Y : JointSpan ends) :=
  SyntacticCwF.Hammock.HorizontalReplacement.expandedIntoSubcomplex (spanMarks ends)
    (SignatureNativeJointSpanMatching.marks ends) (setup ends fills) X Y

/-- The preceding factorization composes into the original coarse
    reduced hammock by a simplicial homotopy from raw normalization. -/
def expansionIntoJointBackwardsHomotopy (X Y : JointSpan ends) :=
  SyntacticCwF.Hammock.HorizontalReplacement.homotopyIntoSubcomplex (spanMarks ends)
    (SignatureNativeJointSpanMatching.marks ends) (setup ends fills) (sweep ends fills) X Y

end
end NatCubical.Glue.Sections.SignatureNativeCoarseSpanHorizontalReplacement
