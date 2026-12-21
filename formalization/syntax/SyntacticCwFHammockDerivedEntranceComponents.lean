import SyntacticCwFHammockDerivedRoofEntrance
import SyntacticCwFHammockLocalizationReadback
import CubicalSignatureRoofComponentFractions

namespace SyntacticCwF.Hammock.DerivedEntranceComponents

open NatCubical.Glue.Sections
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation Inverse)
open RoofNerves
open GuardedCarrierReflection
open GuardedCarrierReflection.LocalizedEquivalence (compose reverse postcomp)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialKanHomotopyCategory renaming unit → completionUnit
open SignatureSimplicialFunctorialHornCompletion (completeStrict_reads)
open SignatureSimplicialFibrantReduction (nativeRealization)
open SignatureSimplicialNamedHomotopyFibre (targetInverse)
open SignatureRoofLocalizedRepresentable (roofs)
open SignatureRoofComponentFractions (L Q represented)
open DerivedRoofEntrance (hammockDiagram completed Entrance)
open Components (mapClasses PointTypes simplicialComponents)

universe u
noncomputable section

variable {C : SortCategory.{u,u}} (M : Marking C) (source : C.Obj)

private abbrev raw := (hammockDiagram M source).comp simplicialComponents
private abbrev done := (completed M source).comp simplicialComponents
private abbrev roof := (roofs M source).comp simplicialComponents

private theorem map_read {C D : SortCategory} {F G : Functor C D} (same : F = G)
    {A B : C.Obj} (f : C.Hom A B) : HEq (F.map f) (G.map f) := by cases same; rfl

private theorem reads_forward {Y Z : C.Obj} (f : C.Hom Y Z) :
    (Components.toWords M).map ((Components.inclusion M).map f) = (Q M).map f :=
  eq_of_heq (map_read (Components.toWords_graph M) f)

private def unitTransformation : Transformation (hammockDiagram M source) (completed M source) :=
  ⟨fun _ => completionUnit _, fun f => (completeStrict_reads ((hammockDiagram M source).map f)).symm⟩

private abbrev componentUnit := postcomp (unitTransformation M source) simplicialComponents

private def componentUnitInverse (Y : C.Obj) : Inverse ((componentUnit M source).component Y) :=
  Components.classesInverse _ targetInverse

private def toWords : Transformation (raw M source) ((Q M).comp (represented M source)) where
  component _ := (Components.toWords M).map
  natural f := funext fun s => Quot.inductionOn s fun a =>
    ((Components.toWords M).map_comp (Components.classOf a) ((Components.inclusion M).map f)).trans
      (congrArg ((L M).thenDo ((Components.toWords M).map (Components.classOf a))) (reads_forward M f))

private def toWordsInverse (Y : C.Obj) : Inverse ((toWords M source).component Y) :=
  ⟨(Components.fromWords M).map,
    funext fun f => eq_of_heq (map_read (Components.toWords_fromWords M) f),
    funext fun f => eq_of_heq (map_read (Components.fromWords_toWords M) f)⟩

/-- Read original hammock components after their strict completion.
    This is natural in all actual target arrows. -/
def readHammock : Transformation (done M source) ((Q M).comp (represented M source)) :=
  compose (reverse (componentUnit M source) (componentUnitInverse M source)) (toWords M source)

def readHammockInverse (Y : C.Obj) : Inverse ((readHammock M source).component Y) := by
  let change := componentUnitInverse M source Y
  let backwards : Inverse change.inv := ⟨(componentUnit M source).component Y, change.inv_forward, change.forward_inv⟩
  change Inverse (E := PointTypes) (PointTypes.thenDo change.inv ((toWords M source).component Y))
  exact composeInverse (D := PointTypes) backwards (toWordsInverse M source Y)

private theorem read_identity :
    (readHammock M source).component source
      (Components.classOf ((completionUnit (mappingSpace M source source)).apply ((SyntacticCwF.Hammock.unit M source).apply PUnit.unit))) =
      (L M).id source := by
  let identity := Components.classOf ((SyntacticCwF.Hammock.unit M source).apply (n := 0) PUnit.unit)
  let U := componentUnitInverse M source source
  have readUnit : U.inv ((componentUnit M source).component source identity) = identity :=
    congrArg (fun m => m identity) U.forward_inv
  change (Components.toWords M).map (U.inv ((componentUnit M source).component source identity)) = _
  exact (congrArg (Components.toWords M).map readUnit).trans ((Components.toWords M).map_id source)

variable (d : Entrance M source)

private def actionOfEntrance : Transformation (roof M source) (done M source) :=
  postcomp (d.maps M source) simplicialComponents

private def readThroughEntrance : Transformation (roof M source) ((Q M).comp (represented M source)) :=
  compose (actionOfEntrance M source d) (readHammock M source)

private theorem originalIdentity : (readThroughEntrance M source d).component source
    (SignatureRoofComponentFractions.ofRoof M source (SignatureRoofComponentFractions.graphRoof M source (C.id source))) =
    (L M).id source :=
  (congrArg ((readHammock M source).component source) (d.identity_component M source)).trans (read_identity M source)

variable (locality : ∀ {A B} (f : C.Hom A B), M.weak f →
  Inverse (nativeRealization.functor.map ((roofs M source).map f)))

private def readLocalized : Transformation (SignatureRoofComponentFractions.action M source locality) (represented M source) :=
  Localization.transformation M.weak (readThroughEntrance M source d).component
    (readThroughEntrance M source d).natural

include locality in
/-- Every coherent entrance, evaluated on the component of an
    original roof, reads precisely its original fraction. -/
theorem reads_fraction (Y : C.Obj) (v : Components.Points (Simplicial.nerve
    (OperationalHypercovers.Cocycle.category M.weak source Y))) :
    (readHammock M source).component Y (mapClasses ((d.maps M source).component Y) v) =
      SignatureRoofComponentFractions.read M source Y v := by
  let f := SignatureRoofComponentFractions.read M source Y v
  let origin := SignatureRoofComponentFractions.ofRoof M source (SignatureRoofComponentFractions.graphRoof M source (C.id source))
  have actual : SignatureRoofComponentFractions.name M source locality f = v :=
    SignatureRoofComponentFractions.name_read M source locality v
  change (readThroughEntrance M source d).component Y v = f
  exact (congrArg ((readThroughEntrance M source d).component Y) actual.symm).trans
    ((congrArg (fun m => m origin) ((readLocalized M source d locality).natural f)).trans
      ((congrArg (fun a => (L M).thenDo a f) (originalIdentity M source d)).trans ((L M).id_then f)))

/-- The actual derived entrance is a bijection of components. The
    two readback isomorphisms identify this exact map, even when
    original refinements are not marked in the hammock. -/
def entranceInverse (Y : C.Obj) : Inverse (E := PointTypes)
    (mapClasses ((d.maps M source).component Y)) := by
  let left := SignatureRoofComponentFractions.read M source Y
  let right := (readHammock M source).component Y
  let actual := mapClasses ((d.maps M source).component Y)
  have reads : PointTypes.thenDo actual right = PointTypes.thenDo (PointTypes.id _) left :=
    funext (reads_fraction M source d locality Y)
  exact InvertibleSquare.top reads ⟨id, rfl, rfl⟩ (readHammockInverse M source Y)
    (SignatureRoofComponentFractions.readInverse M source locality Y)

end
end SyntacticCwF.Hammock.DerivedEntranceComponents
