import SyntacticCwFHammockMovingCutRestriction

namespace SyntacticCwF.Hammock.MovingCutLift

open NatCubical.Glue.Sections
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Transformation Inverse)
open RoofNerves
open GuardedCarrierReflection.LocalizedEquivalence (compose)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialDiagramMapping
  (pre namePoint namePoint_pre namePoint_atPoint atPoint atPoint_namePoint)
open SignatureSimplicialDiagramCompletion (kan completeInverse)
open SignatureSimplicialDiagramCompletion renaming completed → Q, unit → eta, map → completeMap
open SignatureSimplicialDiagramPathNames (nameFactor nameFactor_right nameFactor_pre preNameMotion preNameMotion_reads)
open SignatureSimplicialFibrantReduction (nativeRealization)
open SignatureRoofLocalizedRepresentable (roofs graph)
open CoherentSection (testProjection testDiagram testTarget graphMotion graphLift)
open DerivedRoofEntrance (Entrance)
open MovingCutDiagram

universe u
noncomputable section

variable {C : SortCategory.{u,u}} (M : Marking C) (X : C.Obj) (d : Entrance M X)

private abbrev R := nativeRealization.functor
private abbrev H := DerivedRoofEntrance.completed M X
private abbrev E := roofs M X
private abbrev change := completeMap (d.maps M X)

/-- The original graph lift read at the cut when the backward tail
    is literally the identity. -/
abbrev identityTailLower := compose (compose (cutRead M X) (graph M X)) (eta (E M X))

private abbrev overTarget := compose (toHammock M X) (testTarget M X)

variable (locality : ∀ {Y Z} (f : C.Hom Y Z), M.weak f → Inverse (R.map ((E M X).map f)))

private structure LowerChoice where
  maps : Transformation (cospanBar M X) (Q (E M X))
  restricts : compose (includeIdentity M X) maps = identityTailLower M X

private def lowerChoice : LowerChoice M X := by
  let p := pre (G := Q (E M X)) (includeIdentity M X)
  have trivial : SignatureSimplicialTrivialExtension.Trivial p :=
    MovingCutRestriction.preIdentityTrivial M X (Q (E M X)) (kan (E M X))
      (fun f marked => completeInverse _ (locality f marked))
  let sectionMap := SignatureSimplicialTrivialInversion.sectionMap p trivial
  let desired := namePoint (identityTailLower M X)
  let chosen := desired.thenMap sectionMap.val
  have name : namePoint (compose (includeIdentity M X) (atPoint chosen)) = desired :=
    (namePoint_pre (includeIdentity M X) (atPoint chosen)).symm.trans
      ((congrArg (fun q => q.thenMap p) (namePoint_atPoint chosen)).trans
        (congrArg desired.thenMap sectionMap.property))
  exact ⟨atPoint chosen, (atPoint_namePoint _).symm.trans ((congrArg atPoint name).trans (atPoint_namePoint _))⟩

private abbrev prescribedUpper := compose (compose (cutRead M X) (RepresentableWeight.forwardGraph M X)) (testTarget M X)

private theorem readUpper : compose (includeIdentity M X) (overTarget M X) = prescribedUpper M X :=
  congrArg (fun t => compose t (testTarget M X)) (includeIdentity_hammock M X)

private def prescribedMotion :
    Simplicial.Homotopy (namePoint (compose (identityTailLower M X) (change M X d)))
      (namePoint (prescribedUpper M X)) :=
  preNameMotion (cutRead M X) (graphMotion M X d)

private def fullMotion (b : LowerChoice M X) :
    { result : Simplicial.Homotopy (namePoint (compose b.maps (change M X d))) (namePoint (overTarget M X)) //
      ∀ {n} (time : Nerve.OrdinalMap n 1),
        (pre (includeIdentity M X)).apply (result.value PUnit.unit time) =
          (prescribedMotion M X d).value PUnit.unit time } := by
  let G := Q (H M X)
  let p := pre (G := G) (includeIdentity M X)
  have trivial : SignatureSimplicialTrivialExtension.Trivial p :=
    MovingCutRestriction.preIdentityTrivial M X G (kan (H M X))
      (fun f marked => completeInverse _ (DerivedRoofEntrance.markedTarget M X f marked))
  have lower : (namePoint (compose b.maps (change M X d))).thenMap p =
      namePoint (compose (identityTailLower M X) (change M X d)) :=
    (namePoint_pre (includeIdentity M X) (compose b.maps (change M X d))).trans
      (congrArg (fun t => namePoint (compose t (change M X d))) b.restricts)
  have upper : (namePoint (overTarget M X)).thenMap p = namePoint (prescribedUpper M X) :=
    (namePoint_pre _ _).trans (congrArg namePoint (readUpper M X))
  exact SignatureSimplicialEdgeBoundary.liftPointMotion p trivial (prescribedMotion M X d) lower upper

/-- The literal moving-cut chart has a strict lift in every grade.
    Its target is the original moving ladder, and its entire
    identity-tail chart reads the prescribed forward graph lift. -/
structure Lift where
  map : Transformation (cospanBar M X) (testDiagram M X d)
  reads : compose map (testProjection M X d) = overTarget M X
  identityTail : compose (includeIdentity M X) map = compose (cutRead M X) (graphLift M X d)

def lift : Lift M X d := by
  let b := lowerChoice M X locality
  let chosen := fullMotion M X d b
  let lifted := nameFactor (change M X d) chosen.val
  refine ⟨lifted, nameFactor_right (change M X d) chosen.val, ?_⟩
  exact (nameFactor_pre (includeIdentity M X) (change M X d) chosen.val (prescribedMotion M X d)
    b.restricts (readUpper M X) (fun a => (chosen.property a).symm)).trans
    (nameFactor_pre (cutRead M X) (change M X d) (graphMotion M X d) (prescribedMotion M X d)
      rfl rfl (preNameMotion_reads (cutRead M X) (graphMotion M X d))).symm

end
end SyntacticCwF.Hammock.MovingCutLift
