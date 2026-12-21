import CubicalSignatureNativeRelativeMappingPathContraction
import CubicalSignatureNativeSmallAttachmentRelativeInitiality
import CubicalSignatureLocalizationTransformations

namespace NatCubical.Glue.Sections.SignatureNativeSmallAttachmentSplitEquivalence

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixUniverseModels (matchingMap matchingTarget)
open SignatureNativeSmallAttachmentModels (Attachment Model Arrow category Marked)
open SignatureNativeSmallAttachmentHomotopy (includeMaps)
open SignatureNativeSmallAttachmentRelativeInitiality (Seeded Move)
open SignatureNativeUniverseMappingPaths (triples first last graph firstUniform graph_first graph_last)
open SignatureNativeRelativeMappingPathContraction (lastUniform)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedCarrierReflection
open BrownDenominators (UniformFillers)
open RoofLocalization (Inverse)

universe u

noncomputable section

private def invertFactor {C : PrincipalMatching.SortCategory.{u,u}} (marks : ∀ {X Y}, C.Hom X Y → Prop)
    {X Y M : C.Obj} (map : C.Hom X Y) (enter : C.Hom X M) (leave : C.Hom M X) (finish : C.Hom M Y)
    (goesBack : C.thenDo enter leave = C.id X) (factors : C.thenDo enter finish = map) (a : marks leave) (b : marks finish) :
    Inverse ((Localization.includeMaps marks).map map) := by
  let Q := Localization.includeMaps marks
  let L := Localization.category marks
  let left := Localization.inverts marks leave a
  let right := Localization.inverts marks finish b
  have sectionEq : L.thenDo (Q.map enter) (Q.map leave) = L.id _ :=
    (Q.map_comp _ _).symm.trans ((congrArg Q.map goesBack).trans (Q.map_id _))
  have retractionEq : L.thenDo (Q.map leave) (Q.map enter) = L.id _ := by
    apply Inverse.cancel_right left
    exact (L.assoc _ _ _).trans ((congrArg (L.thenDo (Q.map leave)) sectionEq).trans
      ((L.then_id _).trans (L.id_then _).symm))
  let enterInverse : Inverse (E := L) (Q.map enter) := ⟨Q.map leave, sectionEq, retractionEq⟩
  have full := composeInverse (D := L) enterInverse right
  have target := (Q.map_comp enter finish).symm.trans (congrArg Q.map factors)
  exact target ▸ full

variable {B : Context.{u}} {P : Prefix B} {arity : Shape P.paths} (attached : Attachment arity) (old : P.models.Obj)

/-- A model whose preceding object is literally the specified old
    model, allowing ordinary fibrewise maps over its identity. -/
structure DisplayAt where
  family : Fibrant.{u+1,u} (arity.space old)
  name : FamilyMap (attached.project old) family.family.projection (Map.identityMap _)

variable {attached old}

def DisplayAt.model (data : DisplayAt attached old) : Model attached := ⟨⟨old, data.family⟩, data.name⟩

variable (X Y : DisplayAt attached old)
  (f : FamilyMap X.family.family.projection Y.family.family.projection (Map.identityMap _))

abbrev Reads := X.name.value.thenMap f.value = Y.name.value

def arrow (reads : Reads X Y f) : Arrow X.model Y.model where
  display := ⟨P.models.id old, ⟨f.value, fun point => (f.over point).trans
    (congrArg (fun map => map.apply (X.family.family.projection.apply point)) (arity.change_id old)).symm⟩⟩
  reads := reads.trans (congrArg (fun map => map.thenMap Y.name.value) (attached.map_id old)).symm

private def nameMatching (reads : Reads X Y f) : Map Y.family.family.total (matchingTarget (arrow X Y f reads).display) where
  apply point := ⟨(point, Y.family.family.projection.apply point),
    congrArg (fun map => map.apply (Y.family.family.projection.apply point)) (arity.change_id old)⟩
  natural point sub := Subtype.ext (Prod.ext rfl (Y.family.family.projection.natural point sub))

theorem arrowMarked (reads : Reads X Y f) (uniform : UniformFillers (over := f.value) Cofibrations.original) :
    Marked attached (arrow X Y f reads) :=
  ⟨P.identityMarked old, ⟨UniformFillers.retract (larger := f.value)
    { intoDomain := Map.identityMap _
      backDomain := Map.identityMap _
      intoBase := (arity.change (P.models.id old)).pullbackProjection Y.family.family.projection
      backBase := nameMatching X Y f reads
      intoSquare _ := rfl
      backSquare point := Subtype.ext (Prod.ext rfl (f.over point).symm)
      domainCancel _ := rfl
      baseCancel point := Subtype.ext (Prod.ext rfl (point.property.symm.trans
        (congrArg (fun map => map.apply point.val.2) (arity.change_id old)))) } uniform⟩⟩

private def middle : DisplayAt attached old := ⟨triples f, X.name.thenFamily (graph f)⟩

private def enter : Arrow X.model (middle X Y f).model := arrow X (middle X Y f) (graph f) rfl

private theorem leftReads : Reads (middle X Y f) X (first f) :=
  congrArg X.name.value.thenMap (congrArg FamilyMap.value (graph_first f))

private def leave : Arrow (middle X Y f).model X.model := arrow (middle X Y f) X (first f) (leftReads X Y f)

private theorem rightReads (reads : Reads X Y f) : Reads (middle X Y f) Y (last f) :=
  (congrArg X.name.value.thenMap (congrArg FamilyMap.value (graph_last f))).trans reads

private def finish (reads : Reads X Y f) : Arrow (middle X Y f).model Y.model :=
  arrow (middle X Y f) Y (last f) (rightReads X Y f reads)

private theorem enter_leave : (enter X Y f).thenDo (leave X Y f) = Arrow.id X.model :=
  Arrow.ext (P.models.id_then _) (congrArg FamilyMap.value (graph_first f))

private theorem enter_finish (reads : Reads X Y f) : (enter X Y f).thenDo (finish X Y f reads) = arrow X Y f reads :=
  Arrow.ext (P.models.id_then _) (congrArg FamilyMap.value (graph_last f))

variable (reads : Reads X Y f) (inverse : FamilyMap Y.family.family.projection X.family.family.projection (Map.identityMap _))
  (split : inverse.value.thenMap f.value = Map.identityMap Y.family.family.total)
  (path : RelativeMapHomotopy X.family.family.projection X.family.family.projection)
  (lower : (path.atEnd false).value = f.value.thenMap inverse.value) (upper : (path.atEnd true).value = Map.identityMap _)

/-- Keep the actual graph and its marked projections available for
    transporting the inversion into a strict comma. -/
def markedFactor : Localization.MarkedFactor (C := category attached) (fun {_ _} f => Marked attached f) (arrow X Y f reads) :=
  ⟨(middle X Y f).model, enter X Y f, leave X Y f, finish X Y f reads,
    enter_leave X Y f, enter_finish X Y f reads, arrowMarked _ _ _ _ (firstUniform f),
    arrowMarked _ _ _ _ (lastUniform f inverse split path lower upper)⟩

/-- A native map with a split relative homotopy inverse is invertible
    at the original marks, through the actual small mapping path with
    its original named attachment retained. -/
def invert : Inverse ((includeMaps attached).map (arrow X Y f reads)) :=
  (markedFactor X Y f reads inverse split path lower upper).inverse

section Seeded

variable {seed : P.models.Obj} (route : P.models.Hom seed old)

private abbrev atRoute (data : DisplayAt attached old) : Seeded attached seed := ⟨data.model, route⟩

def seededArrow : Move (atRoute route X) (atRoute route Y) := ⟨arrow X Y f reads, P.models.then_id route⟩

def invertSeeded : Inverse
    ((SignatureNativeSmallAttachmentRelativeInitiality.includeMaps attached seed).map (seededArrow X Y f reads route)) :=
  let entered : Move (atRoute route X) (atRoute route (middle X Y f)) := ⟨enter X Y f, P.models.then_id route⟩
  let left : Move (atRoute route (middle X Y f)) (atRoute route X) := ⟨leave X Y f, P.models.then_id route⟩
  let right : Move (atRoute route (middle X Y f)) (atRoute route Y) := ⟨finish X Y f reads, P.models.then_id route⟩
  invertFactor (C := SignatureNativeSmallAttachmentRelativeInitiality.category attached seed)
    (fun {_ _} map => SignatureNativeSmallAttachmentRelativeInitiality.mark attached seed map)
    (seededArrow X Y f reads route) entered left right (Subtype.ext (enter_leave X Y f)) (Subtype.ext (enter_finish X Y f reads))
    (arrowMarked _ _ _ _ (firstUniform f)) (arrowMarked _ _ _ _ (lastUniform f inverse split path lower upper))

end Seeded
end
end NatCubical.Glue.Sections.SignatureNativeSmallAttachmentSplitEquivalence
