import CubicalSignatureNativePrefixCompatibleUniformity
import CubicalSignatureNativeRightPathDeformation
import CubicalSignatureNativePointedEndpointFilling
import CubicalSignatureBrownMappingPathDenominators
import CubicalSignatureNativeGuardedCellCorners

namespace NatCubical.Glue.Sections.SignatureNativePrefixPathCompatibility

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixArityLimits (product productLift productProjection pullback left right lift
  pathShape endpointMorphism constantMorphism)
open SignatureNativePrefixRelativeInputUniformity (matchingMap matchingTarget)
open SignatureNativePrefixCompatibleUniformity (productUniform compatibleUniform)
open SignatureNativeRightPathDeformation (coherent Choice embed)
open SignatureNativePointedEndpointFilling (relativeEndsUniform)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open BrownDenominators (UniformFillers)
open BrownMappingPathFibration (relativeEnds relativeEndsMap relativeEndsKan RelativeEnds)
open BrownMappingPathDenominators (CarrierKan)
open SignatureNativeGuardedCellCorners (onePoint)
open CubicalMaps (Iso)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {L R D : Shape P}

/-- The lower end stores the original right operand, the upper end the left. -/
def parts (L R : Shape P) : ULift.{u} Bool → Shape P
  | ⟨false⟩ => R
  | ⟨true⟩ => L

abbrev operands (L R : Shape P) := product (parts L R)

abbrev ends (D : Shape P) := product (fun _ : ULift.{u} Bool => D)

/-- The original operands provide both exact requested endpoints. -/
def request (l : Morphism L D) (r : Morphism R D) : Morphism (operands L R) (ends D) :=
  productLift _ fun
    | ⟨false⟩ => (productProjection (parts L R) ⟨false⟩).thenMap r
    | ⟨true⟩ => (productProjection (parts L R) ⟨true⟩).thenMap l

/-- Read the actual two cubical endpoint restrictions of the whole common path. -/
def observe (D : Shape P) : Morphism (pathShape D) (ends D) :=
  productLift _ fun side => endpointMorphism D side.down

variable (l : Morphism L D) (r : Morphism R D)

/-- Compatibility equipped with its complete moving common-coordinate witness. -/
abbrev withPath := pullback (request l r) (observe D)

/-- A strictly compatible pair names its original two operands and the
    constant common-coordinate path, compatibly with every prefix motion. -/
def includeStrict : Morphism (pullback l r) (withPath l r) :=
  lift (request l r) (observe D)
    (productLift (parts L R) fun
      | ⟨false⟩ => right l r
      | ⟨true⟩ => left l r)
    ((right l r).thenMap (r.thenMap (constantMorphism D))) (fun X => by
      apply Map.equal_of_apply_eq
      intro d point
      funext slot
      rcases slot with ⟨sign⟩
      cases sign
      · exact (restrict_weaken_close (D.space X) ((r.map X).apply point.val.2) false).symm
      · exact point.property.symm.trans (restrict_weaken_close (D.space X) ((r.map X).apply point.val.2) true).symm)

variable (X : C.Obj)

/-- At any actual model the compatibility witness is literally the
    relative coherent choice, with the left parameter kept in place. -/
def choiceIso : Iso ((withPath l r).space X) (coherent (r.map X) (l.map X)) where
  forward := ⟨fun point => ⟨point.val.1 ⟨true⟩, point.val.1 ⟨false⟩, point.val.2,
    congrFun point.property ⟨false⟩, congrFun point.property ⟨true⟩⟩,
    fun _ _ => Choice.ext _ _ rfl rfl rfl⟩
  backward := ⟨fun point => ⟨((fun
    | ⟨false⟩ => point.initial
    | ⟨true⟩ => point.base), point.witness), funext fun
      | ⟨false⟩ => point.lower
      | ⟨true⟩ => point.upper⟩,
    fun _ _ => Subtype.ext (Prod.ext (funext fun | ⟨false⟩ => rfl | ⟨true⟩ => rfl) rfl)⟩
  backward_forward _ := Subtype.ext (Prod.ext (funext fun | ⟨false⟩ => rfl | ⟨true⟩ => rfl) rfl)
  forward_backward _ := Choice.ext _ _ rfl rfl rfl

theorem includeStrict_reads : ((includeStrict l r).map X).thenMap (choiceIso l r X).forward =
    embed (r.map X) (l.map X) :=
  Map.equal_of_apply_eq fun _ => Choice.ext _ _ rfl rfl rfl

section Absolute

variable (D : Shape P)

private abbrev forgetCommon : Map (D.space X) onePoint.{u+1} := ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩

/-- At an actual object, the endpoint observation is the same signed
    relative request over the unique path in the terminal context. -/
def absoluteObservationIso : Iso ((ends D).space X) (relativeEnds (forgetCommon X D)) where
  forward := ⟨fun point => ⟨PUnit.unit, fun side => point (ULift.up side), fun _ => rfl⟩,
    fun _ _ => RelativeEnds.ext _ rfl rfl⟩
  backward := ⟨fun point side => point.point side.down, fun _ _ => rfl⟩
  backward_forward _ := rfl
  forward_backward _ := RelativeEnds.ext _ rfl rfl

/-- Pointwise Kan of the common coordinate produces the actual signed
    endpoint observation's Kan composition. -/
def observationKan (ambient : CarrierKan (D.space X)) : Kan Cofibrations.original ((observe D).map X) := by
  let chart := absoluteObservationIso X D
  let move : FamilyMap ((observe D).map X) (relativeEndsMap (forgetCommon X D)) chart.forward :=
    ⟨Map.identityMap _, fun _ => RelativeEnds.ext _ rfl rfl⟩
  let lift : move.Lift := {
    lift := fun _ value _ => value
    lift_parameter := fun _ value same => ((chart.backward_forward _).symm.trans
      (congrArg chart.backward.apply ((move.over value).symm.trans same))).trans (chart.backward_forward _)
    lift_value := fun _ _ _ => rfl
    ext := fun _ same => same }
  exact lift.liftKan (relativeEndsKan (forgetCommon X D) ambient)

end Absolute

section Change

variable {X} {Y : C.Obj} (f : C.Hom X Y)

/-- The right relative matching space of the signed endpoint observation
    retains the target whole path and the original source endpoints. -/
def observationMatchingIso : Iso (matchingTarget (observe D) f) (relativeEnds (D.change f)) where
  forward := ⟨fun point => ⟨point.val.1, fun side => point.val.2 (ULift.up side),
    fun side => congrFun point.property (ULift.up side)⟩, fun _ _ => RelativeEnds.ext _ rfl rfl⟩
  backward := ⟨fun point => ⟨(point.named, fun side => point.point side.down), funext fun side => point.atEnd side.down⟩,
    fun _ _ => Subtype.ext rfl⟩
  backward_forward _ := Subtype.ext rfl
  forward_backward _ := RelativeEnds.ext _ rfl rfl

/-- An original-face mark of the common coordinate gives the actual
    matching lifts for the signed observation of the entire common path. -/
def observationMatchingUniform (common : UniformFillers (over := D.change f) Cofibrations.original) :
    UniformFillers (over := matchingMap (observe D) f) Cofibrations.original :=
  let chart := observationMatchingIso (D := D) f
  UniformFillers.retract (larger := relativeEndsMap (D.change f)) {
    intoDomain := Map.identityMap _
    backDomain := Map.identityMap _
    intoBase := chart.forward
    backBase := chart.backward
    intoSquare _ := RelativeEnds.ext _ rfl rfl
    backSquare _ := Subtype.ext rfl
    domainCancel _ := rfl
    baseCancel := chart.backward_forward } (relativeEndsUniform _ common)

/-- All actual path-compatible arguments lift when their two operand
    maps and common-coordinate map are marked. No local relative test
    on either of the two endpoint expressions is needed. -/
def withPathUniform (leftInput : UniformFillers (over := L.change f) Cofibrations.original)
    (rightInput : UniformFillers (over := R.change f) Cofibrations.original)
    (common : UniformFillers (over := D.change f) Cofibrations.original) :
    UniformFillers (over := (withPath l r).change f) Cofibrations.original :=
  compatibleUniform (request l r) (observe D) f
    (productUniform (parts L R) f fun
      | ⟨false⟩ => rightInput
      | ⟨true⟩ => leftInput)
    (observationMatchingUniform f common)

end Change
end
end NatCubical.Glue.Sections.SignatureNativePrefixPathCompatibility
