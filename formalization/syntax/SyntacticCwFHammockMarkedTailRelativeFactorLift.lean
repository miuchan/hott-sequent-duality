import SyntacticCwFHammockMarkedTailRelative
import CubicalSignatureSimplicialEdgeBoundary

namespace SyntacticCwF.Hammock.MarkedTailRelativeFactorLift

open NatCubical.Glue.Sections
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation Inverse)
open GuardedCarrierReflection.LocalizedEquivalence (compose)
open RoofNerves
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialDiagramMapping (Diagram pre namePoint namePoint_pre atPoint namePoint_atPoint atPoint_namePoint)
open SignatureSimplicialDiagramPathFactor (factor left right)
open SignatureSimplicialDiagramPathNames (nameFactor nameFactor_right nameFactor_pre readFactor nameFactor_readFactor)
open SignatureSimplicialTrivialExtension (Trivial)
open SignatureSimplicialFibrantReduction (nativeRealization)

universe u
noncomputable section

section Generic

variable {C : SortCategory.{u,u}} {B A F G : Diagram.{u,u} C}
  (view : Transformation B A) (move : Transformation F G)
  (target : Transformation A G) (boundary : Transformation B (factor move))
  (rightReads : compose boundary (right move) = compose view target)
  (lowerLifts : Trivial (pre (G := F) view)) (clockLifts : Trivial (pre (G := G) view))

private abbrev oldLower := compose boundary (left move)
private abbrev oldRight := compose boundary (right move)

/-- The given source diagram map extends strictly before any
    choices of a homotopy are made. -/
private def lowerChoice : { r : Transformation A F // compose view r = oldLower move boundary } := by
  let p := pre (G := F) view
  let s := SignatureSimplicialTrivialInversion.sectionMap p lowerLifts
  let desired := namePoint (oldLower move boundary)
  let picked := desired.thenMap s.val
  have name : namePoint (compose view (atPoint picked)) = desired :=
    (namePoint_pre view (atPoint picked)).symm.trans
      ((congrArg (fun t => t.thenMap p) (namePoint_atPoint picked)).trans
        (congrArg desired.thenMap s.property))
  exact ⟨atPoint picked, (atPoint_namePoint _).symm.trans ((congrArg atPoint name).trans (atPoint_namePoint _))⟩

private def extendClock (lower : Transformation A F)
    (lowerReads : compose view lower = oldLower move boundary) :
    { h : Simplicial.Homotopy (namePoint (compose lower move)) (namePoint target) //
      ∀ {n} (time : Nerve.OrdinalMap n 1),
        (pre view).apply (h.value PUnit.unit time) = (readFactor move boundary).value PUnit.unit time } :=
  let low := (namePoint_pre view (compose lower move)).trans
    (congrArg (fun x => namePoint (compose x move)) lowerReads)
  let high := (namePoint_pre view target).trans (congrArg namePoint rightReads.symm)
  SignatureSimplicialEdgeBoundary.liftPointMotion (pre view) clockLifts (readFactor move boundary) low high

/-- An extension to a strict factor preserves the entire boundary
    map and the prescribed whole right target. -/
structure Extension where
  map : Transformation A (factor move)
  restricts : compose view map = boundary
  projects : compose map (right move) = target

/-- Extend the chosen boundary factor by lifting its actual lower
    map and then its actual full clock. -/
def extendOfReadback
    (readback : nameFactor move (readFactor move boundary) = boundary) :
    Extension view move target boundary := by
  let source := lowerChoice view move boundary lowerLifts
  let motion := extendClock view move target boundary rightReads clockLifts source.val source.property
  exact ⟨nameFactor move motion.val,
    (nameFactor_pre view move motion.val (readFactor move boundary) source.property rightReads.symm
      (fun time => (motion.property time).symm)).trans readback,
    nameFactor_right move motion.val⟩

/-- Extend a boundary map into the actual mapping-path factor,
    preserving its source, target and full path on the boundary. -/
def extend : Extension view move target boundary :=
  extendOfReadback view move target boundary rightReads lowerLifts clockLifts
    (nameFactor_readFactor move boundary)

end Generic

open SignatureSimplicialBoundaryProduct (Subobject)
open MarkedTailRelative (ContainsIdentity Stable inclusion tailOn restrictionTrivial)

section RelativeTail

variable {J C : SortCategory.{u,u}} (M : Marking C) (P : Functor J C)
  (preserves : ∀ {a b} (f : J.Hom a b), M.weak (P.map f))
  (S : Subobject (Simplicial.nerve (MarkedTail.category M P)))
  (hasIdentity : ContainsIdentity M P preserves S) (stable : Stable M P preserves S)
  {F G : Diagram.{u,u} C}
  (move : Transformation F G) (target : Transformation (MarkedTail.tailBar M P) G)
  (boundary : Transformation (tailOn M P S) (factor move))
  (rightReads : compose boundary (right move) = compose (inclusion M P S) target)

private abbrev R := nativeRealization.functor

variable (kanF : ∀ i, SignatureSimplicialHorn.Kan (Simplicial.point (F.obj i)))
  (kanG : ∀ i, SignatureSimplicialHorn.Kan (Simplicial.point (G.obj i)))
  (localF : ∀ {a b} (f : C.Hom a b), M.weak f → Inverse (R.map (F.map f)))
  (localG : ∀ {a b} (f : C.Hom a b), M.weak f → Inverse (R.map (G.map f)))

/-- Relative extension along the actual invariant last-backward shape
    boundary, preserving both original lift components and its clock. -/
def extendTailOfReadback (readback : nameFactor move (readFactor move boundary) = boundary) :
    Extension (inclusion M P S) move target boundary :=
  extendOfReadback (inclusion M P S) move target boundary rightReads
    (restrictionTrivial M P preserves S hasIdentity stable F kanF localF)
    (restrictionTrivial M P preserves S hasIdentity stable G kanG localG) readback

/-- The invariant last-backward boundary supplies the strict
    extension into the actual factor with the given entire right leg. -/
def extendTail : Extension (inclusion M P S) move target boundary :=
  extendTailOfReadback M P preserves S hasIdentity stable move target boundary rightReads kanF kanG localF localG
    (nameFactor_readFactor move boundary)

end RelativeTail
end
end SyntacticCwF.Hammock.MarkedTailRelativeFactorLift
