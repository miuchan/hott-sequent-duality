import CubicalSignatureNativeVaryingCartesianRoofLegs
import CubicalSignatureNativeCheckedTwoPointsFree

namespace NatCubical.Glue.Sections.SignatureNativeNonCartesianLineReindexObstruction

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeGuardedCellCorners (onePoint)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (external)
open SignatureNativePrefixUniverseShapes (weaken)
open SignatureNativePrefixCylinders (cylinder)
open SignatureNativePrefixCodeLineModels (Model Arrow pairEndpoints)
open SignatureNativeCodeLineFixedFibre (fixedEnds install)
open SignatureNativeFixedCodeLineTransport (Line)
open SignatureNativeCheckedTwoPointsFree (labels label)
open SignatureNativeVaryingReedySpans (transport)
open SignatureNativeVaryingSpanFixedComparison (readSpan)
open SignatureNativeVaryingCodeLineSpans (endpointArrow endpointArrow_trajectory)
open SignatureNativeCodeLineTransportSpans (clock)
open SignatureNativeLinePathSpans (trajectory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (endpoint)

noncomputable section

private abbrev base : Context.{0} := onePoint.{1}
private abbrev native := Prefix.native base
private abbrev arity := external native.paths base
private abbrev pair := (native.adjoinUniverse arity).adjoinUniverse (weaken arity arity)
private abbrev ends := pairEndpoints arity

/-- Both actual earlier universe declarations retain the same nonthin
    discrete code. Its two labels have no paths between them. -/
def both : pair.models.Obj :=
  ⟨⟨native.terminal.obj, labels base⟩, labels base⟩

private def force (bit : Bool) :
    FamilyMap (labels base).family.projection (labels base).family.projection (Map.identityMap base) :=
  ⟨(labels base).family.projection.thenMap (label base bit), fun _ => rfl⟩

/-- This actual earlier arrow selects opposite Boolean labels in the
    two independently declared universes. -/
def opposing : pair.models.Hom both both :=
  ⟨⟨native.models.id native.terminal.obj, force false⟩, force true⟩

/-- The constant Boolean line exists at this actual previous model. -/
def stationary : Model ends where
  native := ⟨both, labels ((cylinder (SignatureNativePrefixCodeLineModels.pairArity arity)).space both)⟩
  atEnd side := by cases side <;> rfl

private abbrev atBoth := fixedEnds ends both

private abbrev source (F : Line atBoth) := install ends both F

private def probe (F : Line atBoth) : ((transport (P := pair) ends).obj (source F)).span.middle.total.At 0 :=
  let span := readSpan (P := pair) ends ((transport (P := pair) ends).obj (source F)).span
  ((Classical.choice (span.cover false)).contractedFibres.centre).apply ((label base false).apply PUnit.unit)

private theorem reads (F : Line atBoth) (g : Arrow (source F) stationary)
    (over : g.native.old = opposing) (side : Bool) :
    (stationary.native.total.restrict
      (g.native.value.value.apply ((trajectory (clock base) (source F).native.family).apply (probe F)))
      (CubeSub.close side)).2 = ULift.up side := by
  let q := probe F
  let oldLine := (trajectory (clock base) (source F).native.family).apply q
  let oldEnd := (endpointArrow (P := pair) (ends := ends) (source F) side).value.value.apply q
  have sourceSigned : (endpoint (source F).native.total side).apply oldLine =
      ((source F).includeEnd side).value.apply oldEnd :=
    (endpointArrow_trajectory (P := pair) (ends := ends) (source F) side q).symm
  have target : stationary.native.total.restrict (g.native.value.value.apply oldLine) (CubeSub.close side) =
      (stationary.includeEnd side).value.apply (((ends side).change opposing).value.apply oldEnd) :=
    ((g.native.value.value.natural oldLine (CubeSub.close side)).trans
      (congrArg g.native.value.value.apply sourceSigned)).trans
      ((congrArg (fun map => map.apply oldEnd) (g.atEnd side)).trans
        (congrArg (fun f => (stationary.includeEnd side).value.apply (((ends side).change f).value.apply oldEnd)) over))
  cases side with
  | false => exact congrArg Sigma.snd target
  | true => exact congrArg Sigma.snd target

/-- The target line has no lift along this genuine earlier arrow, even
    allowing any signed line over the original source model. Both
    source and target admit signed lines; the obstruction is their
    simultaneous signed readback under the prescribed earlier map. -/
theorem no_lift (F : Line atBoth) :
    ¬ ∃ g : Arrow (source F) stationary, g.native.old = opposing := by
  rintro ⟨g, over⟩
  have lower := reads F g over false
  have upper := reads F g over true
  have same : (ULift.up false : ULift.{0} Bool) = ULift.up true := lower.symm.trans upper
  exact Bool.noConfusion (congrArg ULift.down same)

end
end NatCubical.Glue.Sections.SignatureNativeNonCartesianLineReindexObstruction
