import CubicalSignatureSimplicialSequentialFibrationExtension
import CubicalSignatureSimplicialFibrantReduction

namespace NatCubical.Glue.Sections.SignatureSimplicialCompletedPullback

open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Inverse)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialDependentSections (pullback left right baseChangeKan hornUnitPullbackLifts)
open SignatureSimplicialTrivialExtension (Extension)
open SignatureSimplicialSequentialFibrationExtension (extendToHornCompletion)
open SignatureSimplicialKanHomotopyCategory (complete completeMap completeMap_reads unit)
open SignatureSimplicialFibrantReduction (nativeRealization)
open SignatureSimplicialFibrantTests (inverseFromLifts)
open SignatureSimplicialHornGridAttachment (basicProducts)

universe u
noncomputable section

variable {A B C D E : Simplicial.{u}}
variable (p : Simplicial.Map E A) (f : Simplicial.Map C A)
variable {i : Simplicial.Map A B} (extended : Extension i p)
variable (change : Simplicial.Map C D) (moved : Simplicial.Map D B)
variable (commutes : f.thenMap i = change.thenMap moved)

private abbrev Restricted := pullback (right extended.projection moved) change

include commutes in
private theorem namesSquare {n} (c : C.grade n) :
    i.apply (f.apply c) = moved.apply (change.apply c) :=
  congrArg (fun g : Simplicial.Map C B => g.apply c) commutes

private theorem originalName {n} (e : E.grade n) : (extended.into.apply e).val.1 = p.apply e :=
  congrArg (fun g : Simplicial.Map E A => g.apply e) extended.reads

include commutes in
/-- Compare the original pullback with the restriction of the enlarged
    pullback to the original source of the other leg. Both coordinates
    come from the original extension isomorphism. -/
def intoRestriction : Simplicial.Map (pullback p f) (Restricted p extended change moved) where
  apply point :=
    let e := extended.into.apply point.val.1
    let c := point.val.2
    have fits : extended.projection.apply e.val.2 = moved.apply (change.apply c) :=
      e.property.symm.trans ((congrArg i.apply ((originalName p extended point.val.1).trans point.property)).trans
        (namesSquare f change moved commutes c))
    ⟨(⟨(e.val.2, change.apply c), fits⟩, c), rfl⟩
  natural shape point := Subtype.ext (Prod.ext (Subtype.ext (Prod.ext
    (congrArg (fun x => x.val.2) (extended.into.natural shape point.val.1)) (change.natural shape point.val.2))) rfl)

include commutes in
private def restrictedName : Simplicial.Map (Restricted p extended change moved) (pullback i extended.projection) where
  apply point :=
    ⟨(f.apply point.val.2, point.val.1.val.1), (namesSquare f change moved commutes point.val.2).trans
      ((congrArg moved.apply point.property).symm.trans point.val.1.property.symm)⟩
  natural shape point := Subtype.ext (Prod.ext (f.natural shape point.val.2) rfl)

private def fromRestriction : Simplicial.Map (Restricted p extended change moved) (pullback p f) := by
  let read := (restrictedName p f extended change moved commutes).thenMap extended.onto.inv
  have exactFirst {n} (point : (Restricted p extended change moved).grade n) : p.apply (read.apply point) = f.apply point.val.2 :=
    (originalName p extended (read.apply point)).symm.trans
      (congrArg (fun map : Simplicial.Map (pullback i extended.projection) (pullback i extended.projection) =>
        (map.apply ((restrictedName p f extended change moved commutes).apply point)).val.1) extended.onto.inv_forward)
  exact ⟨fun point => ⟨(read.apply point, point.val.2), exactFirst point⟩,
    fun shape point => Subtype.ext (Prod.ext (read.natural shape point) rfl)⟩

def intoRestrictionInverse :
    Inverse (E := Simplicial.category) (intoRestriction p f extended change moved commutes) where
  inv := fromRestriction p f extended change moved commutes
  forward_inv := Simplicial.Map.ext fun {n} point => by
    have names : (restrictedName p f extended change moved commutes).apply
        ((intoRestriction p f extended change moved commutes).apply point) = extended.into.apply point.val.1 :=
      Subtype.ext (Prod.ext ((originalName p extended point.val.1).trans point.property).symm rfl)
    apply Subtype.ext
    exact Prod.ext ((congrArg extended.onto.inv.apply names).trans
      (congrArg (fun g : Simplicial.Map E E => g.apply point.val.1) extended.onto.forward_inv)) rfl
  inv_forward := Simplicial.Map.ext fun {n} point => by
    let old := (restrictedName p f extended change moved commutes).apply point
    have reads : extended.into.apply (extended.onto.inv.apply old) = old :=
      congrArg (fun g : Simplicial.Map (pullback i extended.projection) (pullback i extended.projection) =>
        g.apply old) extended.onto.inv_forward
    exact Subtype.ext (Prod.ext (Subtype.ext (Prod.ext (congrArg (fun y => y.val.2) reads) point.property.symm)) rfl)

variable (kan : SignatureSimplicialHorn.Kan p)

abbrev completedFibration := extendToHornCompletion (Simplicial.point A) p kan

/-- A Kan fibration can be extended to the completed base. Use the
    completed other leg and take the actual simplicial pullback there. -/
abbrev completedPullback := pullback (completedFibration p kan).projection (completeMap f)

/-- The strict completed pullback is itself a Kan complex. -/
def completedPullbackKan : SignatureSimplicialHorn.Kan (Simplicial.point (completedPullback p f kan)) :=
  SignatureSimplicialFibrantTests.composeKan
    (right (completedFibration p kan).projection (completeMap f)) (Simplicial.point (complete C).val)
    (baseChangeKan (completedFibration p kan).projection (completeMap f) (completedFibration p kan).kan)
    (Classical.choice (complete C).property)

/-- The original strict pullback along a Kan fibration realizes as the
    strict pullback of the extended fibration over the completed bases.
    The comparison is the original two-coordinate inclusion. -/
def realizedCompletedPullback :
    Inverse (nativeRealization.functor.map
      ((intoRestriction p f (completedFibration p kan) (unit C) (completeMap f) (completeMap_reads f).symm).thenMap
        (left (right (completedFibration p kan).projection (completeMap f)) (unit C)))) := by
  let extended := completedFibration p kan
  let q := right extended.projection (completeMap f)
  have fibrant : SignatureSimplicialHorn.Kan q := baseChangeKan extended.projection (completeMap f) extended.kan
  let exactRead := intoRestrictionInverse p f extended (unit C) (completeMap f) (completeMap_reads f).symm
  have baseChange := inverseFromLifts basicProducts (left q (unit C))
    (fun test isKan => hornUnitPullbackLifts (Simplicial.point C) q fibrant test (Classical.choice isKan.1))
  exact nativeRealization.composed
    (nativeRealization.strictInverse _ exactRead.inv exactRead.forward_inv exactRead.inv_forward) baseChange

end
end NatCubical.Glue.Sections.SignatureSimplicialCompletedPullback
