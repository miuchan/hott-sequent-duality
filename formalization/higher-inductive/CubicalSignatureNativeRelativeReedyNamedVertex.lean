import CubicalSignatureNativeRelativeReedyReplacement
import CubicalSignatureNativeAttachmentUnitUnder

namespace NatCubical.Glue.Sections.SignatureNativeRelativeReedyNamedVertex

open PrincipalMatching (SortCategory Diagram DiagramMap)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Attachment Marked category)
open SignatureNativeSmallAttachmentSplitEquivalence (DisplayAt Reads)
open SignatureNativeRelativeKanSmallness (Small SmallAt)
open SignatureNativeSmallKanDisplay (model encode encode_decode decode iso)
open SignatureNativeKanLeftLifting (Lifts)
open SignatureNativeRelativeReedyReplacement (build freeRelative build_small buildArityKan build_lifts)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownOutgoingMatchingKan (Assoc)
open CubicalMaps (Iso)
open RoofLocalization (Functor Inverse)
open GuardedCarrierReflection

universe u v w

noncomputable section

variable {J : SortCategory.{u+1,u+1}} (shape : BrownDiagramMatching.Shape J) (assoc : Assoc shape)
  {original arities : Diagram.{u+1,u+1,u+1} J} (base : DiagramMap original arities)
  (rank : Nat) (i : shape.Node) (present : shape.rank i < rank)
  {K : Context.{u}} {P : Prefix K} {arity : Shape P.paths} {attached : Attachment arity} {old : P.models.Obj}
  (before : DisplayAt attached old)
  (sourceChart : Iso before.family.family.total (original.carrier (shape.sort i)))
  (arityChart : Iso (arity.space old) (arities.carrier (shape.sort i)))
  (chartOver : before.family.family.projection.thenMap arityChart.forward =
    sourceChart.forward.thenMap (base.component (shape.sort i)))
  (smallSource : ∀ a, Small.{u} (original.carrier (shape.sort a)))
  (smallArity : ∀ a, Small.{u} (arities.carrier (shape.sort a)))
  (smallSlots : ∀ a, SmallAt.{u} (Σ b, shape.Edge a b))

private abbrev vertex := (build (shape := shape) (base := base) freeRelative rank).entry i present
private abbrev movedOver := (vertex shape base rank i present).over.thenMap arityChart.backward

private def indexChange : FamilyMap (movedOver shape base rank i present arityChart)
    (vertex shape base rank i present).over arityChart.forward where
  value := Map.identityMap _
  over point := (arityChart.forward_backward ((vertex shape base rank i present).over.apply point)).symm

private def indexLift : (indexChange shape base rank i present arityChart).Lift where
  lift _ value _ := value
  lift_parameter parameter _value same := (congrArg arityChart.backward.apply same).trans (arityChart.backward_forward parameter)
  lift_value _ _ _ := rfl
  ext _ same := same

private def chosen : Kan Cofibrations.original (movedOver shape base rank i present arityChart) :=
  (indexLift shape base rank i present arityChart).liftKan (buildArityKan (base := base) freeRelative assoc rank i present)

private abbrev small := build_small (shape := shape) (base := base) smallSource smallArity smallSlots rank i present

private def rawUnit : FamilyMap before.family.family.projection (movedOver shape base rank i present arityChart)
    (Map.identityMap _) where
  value := sourceChart.forward.thenMap (vertex shape base rank i present).unit
  over {d} point := by
    have indexReads := congrArg
      (fun map : Map (original.carrier (shape.sort i)) (arities.carrier (shape.sort i)) =>
        map.apply (sourceChart.forward.apply (d := d) point))
      (vertex shape base rank i present).index
    exact (congrArg arityChart.backward.apply indexReads).trans
      ((congrArg (fun map => arityChart.backward.apply (map.apply point)) chartOver.symm).trans
        (arityChart.backward_forward _))

private abbrev unitDisplay := model (movedOver shape base rank i present arityChart)
  (small shape base rank i present smallSource smallArity smallSlots) (chosen shape assoc base rank i present arityChart)

def unitFamily : FamilyMap before.family.family.projection
    (unitDisplay shape assoc base rank i present arityChart smallSource smallArity smallSlots).family.projection
    (Map.identityMap _) :=
  (rawUnit shape base rank i present before sourceChart arityChart chartOver).thenFamily
    (encode (movedOver shape base rank i present arityChart) (small shape base rank i present smallSource smallArity smallSlots))

/-- The replacement carries the entire original name into the
    reified completed display over the same earlier model. -/
def after : DisplayAt attached old :=
  ⟨unitDisplay shape assoc base rank i present arityChart smallSource smallArity smallSlots,
    before.name.thenFamily (unitFamily shape assoc base rank i present before sourceChart arityChart chartOver
      smallSource smallArity smallSlots)⟩

theorem reads :
    Reads before (after shape assoc base rank i present before sourceChart arityChart chartOver smallSource smallArity smallSlots)
      (unitFamily shape assoc base rank i present before sourceChart arityChart chartOver smallSource smallArity smallSlots) := rfl

private theorem chartLifts {A B : Context.{u}} (chart : Iso A B) : Lifts chart.forward := by
  intro _ _ _ _ seed goal fits
  refine ⟨chart.backward.thenMap seed, Map.equal_of_apply_eq fun p => congrArg seed.apply (chart.backward_forward p), ?_⟩
  exact (congrArg chart.backward.thenMap fits).trans
    (Map.equal_of_apply_eq fun p => congrArg goal.apply (chart.forward_backward p))

private theorem unitLifts :
    Lifts (unitFamily shape assoc base rank i present before sourceChart arityChart chartOver
      smallSource smallArity smallSlots).value := by
  let display := movedOver shape base rank i present arityChart
  let sized := small shape base rank i present smallSource smallArity smallSlots
  let raw := (rawUnit shape base rank i present before sourceChart arityChart chartOver).value
  apply SignatureNativeKanLeftLifting.transport (first := raw) (iso display sized)
  · exact congrArg (rawUnit shape base rank i present before sourceChart arityChart chartOver).value.thenMap
      (encode_decode display sized)
  · have oldLifts : Lifts (vertex shape base rank i present).unit :=
      build_lifts (shape := shape) (base := base) freeRelative rank i present
    exact @SignatureNativeKanLeftLifting.comp _ _ _ sourceChart.forward (vertex shape base rank i present).unit
      (chartLifts sourceChart) oldLifts

variable {C : SortCategory.{v,w}} (observe : Functor (category attached) C) {seed : C.Obj}
  (origin : C.Hom seed (observe.obj before.model))

/-- The actual name-preserving reified unit is invertible in the
    original marked localization under any prescribed incoming map. -/
def invert : Inverse ((Localization.includeMaps (D := MarkedComma.category observe seed)
    (fun {_ _} map => Marked attached map.val)).map
      (SignatureNativeAttachmentUnitUnder.unit before
        (after shape assoc base rank i present before sourceChart arityChart chartOver smallSource smallArity smallSlots)
        (unitFamily shape assoc base rank i present before sourceChart arityChart chartOver smallSource smallArity smallSlots)
        (reads shape assoc base rank i present before sourceChart arityChart chartOver smallSource smallArity smallSlots)
        observe origin)) :=
  SignatureNativeAttachmentUnitUnder.invert before
    (after shape assoc base rank i present before sourceChart arityChart chartOver smallSource smallArity smallSlots)
    (unitFamily shape assoc base rank i present before sourceChart arityChart chartOver smallSource smallArity smallSlots)
    (reads shape assoc base rank i present before sourceChart arityChart chartOver smallSource smallArity smallSlots)
    (unitLifts shape assoc base rank i present before sourceChart arityChart chartOver smallSource smallArity smallSlots) observe origin

end
end NatCubical.Glue.Sections.SignatureNativeRelativeReedyNamedVertex
