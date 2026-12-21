import CubicalSignatureNativeCheckedTorusRoofGraphFunctor
import CubicalSignatureNativeJointPathRefinementMarking

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusRoofGraphMarks

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeFullGuardedJSmallness (displayedSmall)
open SignatureNativeSmallAttachmentModels (Model Arrow Marked)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeSmallAttachmentRoofConnector (Roof Marks refine)
open SignatureNativeCheckedTorusPathReification (rawProjection smallApex)
open SignatureNativeCheckedTorusRoofGraphFunctor (pushed pushRefinement pushRefinement_old pushRefinement_value)
open SignatureNativeSmallKanDisplay (decode encode iso)
open SignatureNativeJointMappingPathFactorization (matchLeft)
open SignatureNativeJointPathRefinementMarking (familyChange pathChange_uniform pathChange_reflect matchingUniformOfCharts)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open OperationalHypercovers (Cocycle)
open CubicalMaps (Iso)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (small : ∀ model : P.models.Obj, Small.{u} (site.input.space model))

private abbrev attached := attachment site.input Globular.{u}

variable {X Y : Model (attached site)} {R T : Roof site.input Globular.{u} (X := X) (Y := Y)}
  (edge : Cocycle.Refinement (@Marks K P site.input Globular.{u}) R T)

private theorem base_right :
    (site.input.change edge.value.old).thenMap (site.input.change T.right.old) = site.input.change R.right.old :=
  (site.input.change_comp edge.value.old T.right.old).symm.trans
    (congrArg (fun (leg : Arrow R.apex Y) => site.input.change leg.old) edge.right)

private theorem right_reads : edge.value.value.thenMap T.right.value = R.right.value :=
  congrArg Arrow.value edge.right

private abbrev rawMove := familyChange (base_right site edge) R.right.display.value T.right.display.value
  edge.value.display.value (right_reads site edge)

private abbrev smallModel (M : Model (attached site)) :=
  displayedSmall M.family.family (small M.old)

private abbrev smallPath (V : Roof site.input Globular.{u} (X := X) (Y := Y)) :=
  smallApex site V.right (smallModel site small V.apex) (smallModel site small Y)

private abbrev chart (V : Roof site.input Globular.{u} (X := X) (Y := Y)) :=
  iso (rawProjection site V.right) (smallPath site small V)

private theorem chart_base (V : Roof site.input Globular.{u} (X := X) (Y := Y)) :
    (chart site small V).forward.thenMap (rawProjection site V.right) = (pushed site small V).apex.project :=
  Map.equal_of_apply_eq (decode (rawProjection site V.right) (smallPath site small V)).over

private theorem raw_value : (refine site.input Globular.{u} R T edge).value = (rawMove site edge).value := rfl

private theorem compatible :
    (pushRefinement site small edge).value.value.thenMap (chart site small T).forward =
      (chart site small R).forward.thenMap (rawMove site edge).value := by
  refine (congrArg (fun map => map.thenMap (chart site small T).forward)
    (pushRefinement_value site small edge)).trans ?_
  refine (congrArg (fun map => (((chart site small R).forward.thenMap map).thenMap (chart site small T).backward).thenMap
    (chart site small T).forward) (raw_value site edge)).trans ?_
  exact Map.equal_of_apply_eq fun point => (chart site small T).forward_backward
    ((rawMove site edge).value.apply ((chart site small R).forward.apply point))

/-- A refinement marked by the original native matching lift remains
    marked after graph push, with the original earlier mark untouched.
    Its reified lift uses the strict coordinate pullback of that same
    original matching map. -/
def pushRefinement_uniform (marked : Marks site.input Globular.{u} edge.value) :
    UniformFillers
      (over := SignatureNativePrefixUniverseModels.matchingMap (pushRefinement site small edge).value.display)
      Cofibrations.original := by
  have raw : UniformFillers (over := matchLeft (rawMove site edge)) Cofibrations.original :=
    pathChange_uniform (base_right site edge) R.right.display.value T.right.display.value
      edge.value.display.value (right_reads site edge) (Classical.choice marked.2)
  exact matchingUniformOfCharts (pushRefinement site small edge).value.display.value (rawMove site edge)
    (chart site small R) (chart site small T) (chart_base site small R) (chart_base site small T)
      (compatible site small edge) raw

theorem pushRefinement_marked (marked : Marks site.input Globular.{u} edge.value) :
    Marks site.input Globular.{u} (pushRefinement site small edge).value :=
  ⟨(pushRefinement_old site small edge).symm ▸ marked.1, ⟨pushRefinement_uniform site small edge marked⟩⟩

private def inverseChart (V : Roof site.input Globular.{u} (X := X) (Y := Y)) :=
  let forward := chart site small V
  { forward := forward.backward
    backward := forward.forward
    backward_forward := forward.forward_backward
    forward_backward := forward.backward_forward : Iso _ _ }

private theorem inverse_base (V : Roof site.input Globular.{u} (X := X) (Y := Y)) :
    (inverseChart site small V).forward.thenMap (pushed site small V).apex.project = rawProjection site V.right :=
  Map.equal_of_apply_eq fun point =>
    (congrArg (fun map => map.apply ((chart site small V).backward.apply point)) (chart_base site small V)).symm.trans
      (congrArg (rawProjection site V.right).apply ((chart site small V).forward_backward point))

private theorem inverse_compatible :
    (rawMove site edge).value.thenMap (inverseChart site small T).forward =
      (inverseChart site small R).forward.thenMap (pushRefinement site small edge).value.value := by
  apply Map.equal_of_apply_eq
  intro d point
  let earlier := (chart site small R).backward.apply point
  have reads := congrArg (fun map => map.apply earlier) (compatible site small edge)
  exact (congrArg (fun value => (chart site small T).backward.apply ((rawMove site edge).value.apply value))
    ((chart site small R).forward_backward point)).symm.trans
    ((congrArg (chart site small T).backward.apply reads).symm.trans
      ((chart site small T).backward_forward ((pushRefinement site small edge).value.value.apply earlier)))

/-- On original strict refinements, graph push preserves and reflects
    the inherited mark. -/
theorem pushRefinement_marked_iff :
    Marks site.input Globular.{u} (pushRefinement site small edge).value ↔
      Marks site.input Globular.{u} edge.value := by
  constructor
  · intro marked
    have raw : UniformFillers (over := matchLeft (rawMove site edge)) Cofibrations.original :=
      matchingUniformOfCharts (rawMove site edge) (pushRefinement site small edge).value.display.value
        (inverseChart site small R) (inverseChart site small T) (inverse_base site small R) (inverse_base site small T)
        (inverse_compatible site small edge) (Classical.choice marked.2)
    exact ⟨(pushRefinement_old site small edge) ▸ marked.1,
      ⟨pathChange_reflect (base_right site edge) R.right.display.value T.right.display.value
        edge.value.display.value (right_reads site edge) raw⟩⟩
  · exact pushRefinement_marked site small edge

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusRoofGraphMarks
