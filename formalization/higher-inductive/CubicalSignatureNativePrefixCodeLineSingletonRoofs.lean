import CubicalSignatureNativeCodeLineClockSpan
import CubicalSignatureNativePrefixCodeLineSingletonTerminal
import CubicalSignatureNativePrefixExternalPiTerminal
import CubicalSignatureCocycleNerveInitiality
import CubicalSignatureRoofPostLocalization

namespace NatCubical.Glue.Sections.SignatureNativePrefixCodeLineSingletonRoofs

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCylinders (cylinder signed)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow category forget)
open SignatureNativePrefixUniverseModels (matchingMap matchingTarget)
open SignatureNativeMixedCodeLineExtension (Marked)
open SignatureNativePrefixMemberIdentityTerminal (SingletonAlong)
open SignatureNativePrefixCodeLineSingletonTerminal (atObject atObjectSingleton)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open CubicalMaps (Iso)
open GuardedCarrierReflection
open OperationalHypercovers (Cocycle HypercoverSystem)
open RoofLocalization (Functor Transformation)
open RoofNerves
open SignatureCocycleNerveInitiality (Contraction InitialAt)
open SignatureGraphRoofPostcomparison (render)
open SignatureMarkedRoofTargetChange (post)

universe u

noncomputable section

private def singletonUniform {E I : Context.{u}} {over : Map E I}
    (fibres : SingletonAlong over (Map.identityMap I)) : UniformFillers (over := over) Cofibrations.original :=
  UniformFillers.retract (larger := Map.identityMap I) {
    intoDomain := over
    backDomain := fibres.sectionMap
    intoBase := Map.identityMap I
    backBase := Map.identityMap I
    intoSquare _ := rfl
    backSquare point := (fibres.chosen point).property
    domainCancel point := fibres.thin (over.apply point) (fibres.chosen (over.apply point)).property rfl
    baseCancel _ := rfl } (UniformFillers.identity I Cofibrations.original)

variable {B : Context.{u}} {old : Prefix B} {S : Shape old.paths} {ends : Bool → Endpoint S}

/-- A singleton lower endpoint forces the whole Kan family's projection
    to have uniform lifts. Use the two marked evaluations of the clock
    span and a section of its upper evaluation. -/
def wholeUniform (X : Model ends)
    (lower : SingletonAlong ((ends false).family X.old).family.projection (Map.identityMap (S.space X.old))) :
    UniformFillers (over := X.native.projection) Cofibrations.original := by
  let source := X.family
  let upper := SignatureNativeCodeLineClockSpan.upperProjection source
  let low := SignatureNativeCodeLineClockSpan.lowerProjection source
  let whole := SignatureNativeCodeLineClockSpan.model source
  let lowFamily := source.reindex ((signed S false).map X.old)
  have lowNamed : SingletonAlong lowFamily.family.projection (Map.identityMap (S.space X.old)) := by
    rw [show lowFamily = (ends false).family X.old from X.atEnd false]
    exact lower
  let lowFibres := SignatureNativePrefixExternalPiTerminal.reindex lowFamily lowNamed
    (SignatureNativeCodeLineClockSpan.intervalDrop (S.space X.old))
  let lowFill := Classical.choice (SignatureNativeCodeLineClockSpan.lowerProjection_marked source)
  let upperChoice := (Classical.choice (SignatureNativeCodeLineClockSpan.upperProjection_marked source)).contractedFibres
  have projection : low.value.thenMap (SignatureNativeCodeLineClockSpan.lowerType source).family.projection =
      whole.family.projection := Map.equal_of_apply_eq low.over
  refine UniformFillers.retract (larger := whole.family.projection) ?_ (projection ▸ lowFill.compose (singletonUniform lowFibres))
  exact {
    intoDomain := upperChoice.centre
    backDomain := upper.value
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare := fun point => ((upper.over (upperChoice.centre.apply point)).symm).trans
      (congrArg X.native.projection.apply (upperChoice.sectionAt point))
    backSquare := upper.over
    domainCancel := upperChoice.sectionAt
    baseCancel := fun _ => rfl }

private abbrev WholeSingleton (Y : Model ends) :=
  SingletonAlong Y.native.projection (Map.identityMap ((cylinder S).space Y.old))

private def into {X Y : Model ends} (f : old.models.Hom X.old Y.old) (target : WholeSingleton Y) : Arrow X Y where
  native := ⟨f, ⟨(X.native.projection.thenMap ((cylinder S).change f)).thenMap target.sectionMap,
    fun point => (target.chosen (((cylinder S).change f).apply point.1)).property⟩⟩
  atEnd side := Map.equal_of_apply_eq fun point => by
    let base := ((ends side).family X.old).family.projection.apply point
    let expected := ((signed S side).map Y.old).apply ((S.change f).apply base)
    apply target.thin expected
    · exact (target.chosen (((cylinder S).change f).apply ((X.includeEnd side).value.apply point).1)).property.trans
        ((congrArg ((cylinder S).change f).apply ((X.includeEnd side).over point)).trans
          (congrArg (fun map => map.apply base) ((signed S side).natural f)))
    · exact ((Y.includeEnd side).over (((ends side).change f).value.apply point)).trans
        (congrArg ((signed S side).map Y.old).apply (((ends side).change f).over point))

private theorem into_ext {X Y : Model ends} (target : WholeSingleton Y) {first next : Arrow X Y}
    (same : first.native.old = next.native.old) : first = next := by
  apply Arrow.ext
  apply SignatureNativePrefixUniverseModels.Arrow.ext same
  apply Map.equal_of_apply_eq
  intro d point
  exact target.thin _ (first.native.value.over point)
    ((next.native.value.over point).trans (congrArg (fun move => ((cylinder S).change move).apply point.1) same.symm))

private def matchingChart {X Y : Model ends} (f : old.models.Hom X.old Y.old) (target : WholeSingleton Y) :
    Iso ((cylinder S).space X.old) (matchingTarget (into f target).native) where
  forward := ⟨fun point => ⟨(target.sectionMap.apply (((cylinder S).change f).apply point), point),
    (target.chosen (((cylinder S).change f).apply point)).property.symm⟩,
    fun point sub => Subtype.ext (Prod.ext ((((cylinder S).change f).thenMap target.sectionMap).natural point sub) rfl)⟩
  backward := ((cylinder S).change f).pullbackForget Y.native.projection
  backward_forward _ := rfl
  forward_backward point := Subtype.ext (Prod.ext
    (target.thin _ (target.chosen (((cylinder S).change f).apply point.val.2)).property point.property.symm) rfl)

private theorem markedInto {X Y : Model ends} (f : old.models.Hom X.old Y.old) (target : WholeSingleton Y)
    (source : UniformFillers (over := X.native.projection) Cofibrations.original) (mark : old.Marked f) :
    Marked old ends (into f target) := by
  let chart := matchingChart f target
  let chosen : UniformFillers (over := chart.forward) Cofibrations.original :=
    UniformFillers.retract (larger := Map.identityMap (matchingTarget (into f target).native)) {
      intoDomain := chart.forward
      backDomain := chart.backward
      intoBase := Map.identityMap _
      backBase := Map.identityMap _
      intoSquare _ := rfl
      backSquare := chart.forward_backward
      domainCancel := chart.backward_forward
      baseCancel _ := rfl } (UniformFillers.identity _ Cofibrations.original)
  exact ⟨mark, ⟨source.compose chosen⟩⟩

variable (old) (ends)

abbrev EndpointSingletons := ∀ X : old.models.Obj, ∀ side : Bool,
  SingletonAlong ((ends side).family X).family.projection (Map.identityMap (S.space X))

variable (fibres : EndpointSingletons old ends)

abbrev line (X : old.models.Obj) := atObject X (fibres X)

private abbrev lineSingleton (X : old.models.Obj) := atObjectSingleton X (fibres X)

def lift : Functor old.models (category ends) where
  obj := line old ends fibres
  map {_ Y} f := into f (lineSingleton old ends fibres Y)
  map_id X := into_ext (lineSingleton old ends fibres X) rfl
  map_comp {_ _ Z} _ _ := into_ext (lineSingleton old ends fibres Z) rfl

theorem lift_marked {X Y : old.models.Obj} (f : old.models.Hom X Y) (mark : old.Marked f) :
    Marked old ends ((lift old ends fibres).map f) :=
  markedInto (X := line old ends fibres X) (Y := line old ends fibres Y)
    f (lineSingleton old ends fibres Y) (singletonUniform (lineSingleton old ends fibres X)) mark

/-- The collapse to the thin whole line retains the precise selected
    endpoints, not just their underlying weak equivalence classes. -/
def collapse : Transformation (Nerve.identity (category ends)) ((forget ends).comp (lift old ends fibres)) where
  component X := into (old.models.id X.old) (lineSingleton old ends fibres X.old)
  natural {_ Y} f := into_ext (lineSingleton old ends fibres Y.old)
    ((old.models.then_id f.native.old).trans (old.models.id_then f.native.old).symm)

theorem collapse_marked (X : Model ends) : Marked old ends ((collapse old ends fibres).component X) :=
  markedInto (X := X) (Y := line old ends fibres X.old) (old.models.id X.old) (lineSingleton old ends fibres X.old)
    (wholeUniform X (fibres X.old false)) (old.identityMarked X.old)

variable {start : old.models.Obj}

private abbrev restrict (target : old.models.Obj) :=
  render (forget ends) (Marked old ends) old.Marked (fun _ mark => mark.1)
    (line old ends fibres start) (line old ends fibres target)

private abbrev extend (target : old.models.Obj) :=
  render (lift old ends fibres) old.Marked (Marked old ends) (lift_marked old ends fibres) start target

def collapseRoofs (target : old.models.Obj) : Transformation
    (Nerve.identity (Cocycle.category (D := category ends) (Marked old ends)
      (line old ends fibres start) (line old ends fibres target)))
    ((restrict old ends fibres (start := start) target).comp (extend old ends fibres (start := start) target)) where
  component roof := ⟨(collapse old ends fibres).component roof.apex,
    into_ext (lineSingleton old ends fibres start) (old.models.id_then _),
    into_ext (lineSingleton old ends fibres target) (old.models.id_then _)⟩
  natural f := Cocycle.Refinement.ext (D := category ends) (Marked old ends)
    ((collapse old ends fibres).natural f.value)

/-- Propagate higher initiality through the literal signed model
    category, using marked collapse at the actual target and roof apices. -/
def initial (covers : HypercoverSystem (D := category ends) (Marked old ends))
    (prior : InitialAt (C := old.models) old.Marked start) :
    InitialAt (C := category ends) (Marked old ends) (line old ends fibres start) := by
  intro target
  let restored := (prior target.old).retractAlong (restrict old ends fibres (start := start) target.old)
    (extend old ends fibres (start := start) target.old)
    (.reverse (.step (Nerve.transformationHomotopy (collapseRoofs old ends fibres (start := start) target.old))))
  let forward := (collapse old ends fibres).component target
  let inverted := SignatureRoofPostLocalization.ofInverse (Marked old ends) (line old ends fibres start) covers forward
    (Localization.inverts (Marked old ends) forward (collapse_marked old ends fibres target))
  exact restored.retractAlong (post (Marked old ends) (line old ends fibres start) forward) inverted.back inverted.before

end
end NatCubical.Glue.Sections.SignatureNativePrefixCodeLineSingletonRoofs
