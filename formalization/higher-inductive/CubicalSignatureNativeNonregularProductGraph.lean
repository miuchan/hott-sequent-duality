import CubicalSignatureNativeKanGraphNonregular
import CubicalSignatureNativeBooleanProductGraph

namespace NatCubical.Glue.Sections.SignatureNativeNonregularProductGraph

open BoundSides (CubeSub)
open VertexLabelKernel (Vertex)
open SignatureNativeBooleanProductGraph (nativePrefix arity model arrow path earlier apex sourceBody apexBody
  draw drawBody product apexProduct positiveMotion comparisonAt bodyAt copy site atLabel atLabel_fits copy_reads)
open SignatureNativeThinIndexClockSections (signedBase)
open SignatureNativeKanArgumentGraphTransport (extendCompact extendCompact_over extended_probe
  compactComparison compactComparison_lower compactComparison_upper compactComparison_over originalBody evalExtendedGraph)
open SignatureNativeArgumentGraphContraction (OldArguments addAt)
open SignatureNativePiClockComparison (GraphFunctions)
open SignatureNativeKanGraphNonregular (selected_upper)
open SmallDisplayedProducts (encodeMap fibrant)
open DependentProduct (compactMapWithSection compactMapWithSection_probe)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths constant endpoint applyPaths)

noncomputable section
set_option maxHeartbeats 1700000

private abbrev originalBase := copy.thenMap product.family.projection
private abbrev signedChoice := SignatureNativeThinIndexClockSections.BooleanTables.signed

/-- The same native Boolean-table body, with the valid ordinary chosen
    Kan operation which assigns true at every uncontrolled vertex. -/
def nonregularBody : Fibrant.{1,0} apex.family.total :=
  ⟨apexBody.family, SignatureNativeKanGraphNonregular.kan apex.family.total⟩

/-- Apply actual ordinary Kan body transport to the nonconstant compact
    copy function at the original native graph. -/
def extended : Map (arity.space model) apexProduct.family.total :=
  extendCompact nativePrefix arrow (Z := sourceBody) (T := nonregularBody) drawBody copy

theorem extended_labels {d e : Nat} (parameter : (arity.space model).At d) (sub : CubeSub d e)
    (arg : apex.family.total.At e)
    (fits : apex.family.projection.apply arg = (arity.space path.apex).restrict (extended.apply parameter).1 sub)
    (vertex : Vertex e) :
    (((encodeMap apex.family apexBody.family).apply (extended.apply parameter)).2.apply sub arg fits).2 vertex = true := by
  have probe := extended_probe nativePrefix arrow (Z := sourceBody) (T := nonregularBody) drawBody copy parameter sub arg fits
  exact (congrArg (fun point : apexBody.family.total.At e => point.2 vertex) probe).trans
    (selected_upper apex.family.total _ vertex)

/-- The two actual original signed transport maps, applied to the chosen
    ordinary-Kan extension. -/
def signedResult (side : Bool) : Map (arity.space model) product.family.total :=
  extended.thenMap (compactMapWithSection (comparisonAt side) (bodyAt side) (signedChoice side)).value

def entireResult : Map (arity.space model) (paths product.family.total) :=
  extended.thenMap positiveMotion

theorem entireResult_end (side : Bool) :
    entireResult.thenMap (endpoint product.family.total side) = signedResult side :=
  congrArg extended.thenMap (SignatureNativeBooleanProductGraph.positiveMotion_signed side)

/-- The selected ordinary-Kan body is read through the actual dependent
    product application at every generalized probe in either signed end. -/
theorem signedResult_labels (side : Bool) {d e : Nat} (parameter : (arity.space model).At d) (sub : CubeSub d e)
    (arg : earlier.family.total.At e)
    (fits : earlier.family.projection.apply arg = (arity.space model).restrict (signedResult side |>.apply parameter).1 sub)
    (vertex : Vertex e) :
    (((encodeMap earlier.family sourceBody.family).apply ((signedResult side).apply parameter)).2.apply sub arg fits).2 vertex = true := by
  let source := extended.apply parameter
  let moved := compactMapWithSection (comparisonAt side) (bodyAt side) (signedChoice side)
  have originalFits : earlier.family.projection.apply arg =
      (arity.space model).restrict ((signedBase arrow side).apply source.1) sub :=
    fits.trans (congrArg (fun point => (arity.space model).restrict point sub) (moved.over source))
  let asked : (earlier.family.projection.pullback (signedBase arrow side)).At e :=
    ⟨((arity.space path.apex).restrict source.1 sub, arg), originalFits.trans ((signedBase arrow side).natural source.1 sub)⟩
  let chosen := (signedChoice side).choose.apply asked
  have apexFits : apex.family.projection.apply chosen = (arity.space path.apex).restrict source.1 sub :=
    (signedChoice side).parameter asked
  exact (congrArg (fun point : sourceBody.family.total.At e => point.2 vertex)
    (compactMapWithSection_probe (comparisonAt side) (bodyAt side) (signedChoice side) source sub arg originalFits)).trans
    (extended_labels parameter sub chosen apexFits vertex)

private theorem probe_congr {d e : Nat} {first next : product.family.total.At d} (same : first = next)
    (sub : CubeSub d e) (arg : earlier.family.total.At e)
    (before : earlier.family.projection.apply arg = (arity.space model).restrict first.1 sub)
    (after : earlier.family.projection.apply arg = (arity.space model).restrict next.1 sub) :
    ((encodeMap earlier.family sourceBody.family).apply first).2.apply sub arg before =
      ((encodeMap earlier.family sourceBody.family).apply next).2.apply sub arg after := by
  cases same
  rfl

/-- Either actual signed compact comparison differs from the original
    compact function, at the literal false input of its degree-zero fibre. -/
theorem signedResult_ne_copy (side : Bool) : signedResult side ≠ copy := by
  intro same
  let arg := atLabel false
  have members : (signedResult side).apply site = copy.apply site :=
    congrArg (fun map => map.apply site) same
  have onCopy : earlier.family.projection.apply arg = (arity.space model).restrict (copy.apply site).1 CubeSub.identity :=
    atLabel_fits false
  have onSigned : earlier.family.projection.apply arg =
      (arity.space model).restrict ((signedResult side).apply site).1 CubeSub.identity :=
    onCopy.trans (congrArg (fun value => (arity.space model).restrict value.1 CubeSub.identity) members).symm
  have related := congrArg (fun value : sourceBody.family.total.At 0 => value.2 Fin.elim0)
    (probe_congr members CubeSub.identity arg onSigned onCopy)
  exact Bool.noConfusion ((signedResult_labels side site CubeSub.identity arg onSigned Fin.elim0).symm.trans
    (related.trans (copy_reads false)))

/-- Ordinary Kan transport does not force the exact stationary graph law
    for the whole compact Π motion. -/
theorem entireResult_ne_stationary : entireResult ≠ copy.thenMap (constant product.family.total) := by
  intro same
  apply signedResult_ne_copy false
  exact (entireResult_end false).symm.trans
    ((congrArg (fun map => map.thenMap (endpoint product.family.total false)) same).trans
      (congrArg copy.thenMap (BrownMappingPaths.constant_endpoint product.family.total false)))

/-- The graph still has a whole comparison between the original body
    evaluation and the actual extended function's body evaluation. -/
def wholeBodyComparison :
    Map (OldArguments nativePrefix originalBase) (paths apexBody.family.total) :=
  compactComparison nativePrefix arrow (Z := sourceBody) (T := nonregularBody) drawBody copy

theorem wholeBodyComparison_lower :
    wholeBodyComparison.thenMap (endpoint apexBody.family.total false) =
      originalBody nativePrefix arrow (Z := sourceBody) (T := nonregularBody) drawBody copy :=
  compactComparison_lower nativePrefix arrow (Z := sourceBody) (T := nonregularBody) drawBody copy

theorem wholeBodyComparison_upper :
    wholeBodyComparison.thenMap (endpoint apexBody.family.total true) =
      evalExtendedGraph nativePrefix arrow (Z := sourceBody) (T := nonregularBody) drawBody copy :=
  compactComparison_upper nativePrefix arrow (Z := sourceBody) (T := nonregularBody) drawBody copy

theorem wholeBodyComparison_stationary :
    wholeBodyComparison.thenMap (applyPaths apexBody.family.projection) =
      ((addAt nativePrefix arrow originalBase).thenMap (apex.family.projection.pullbackForget
        (originalBase.thenMap (arity.change path.graph)))).thenMap (constant apex.family.total) :=
  compactComparison_over nativePrefix arrow (Z := sourceBody) (T := nonregularBody) drawBody copy

end
end NatCubical.Glue.Sections.SignatureNativeNonregularProductGraph
