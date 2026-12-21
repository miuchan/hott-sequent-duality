import CubicalSignatureLocalizationTransformations

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedCarrierReflection.MarkedRestrictionComparison

open PrincipalMatching (SortCategory)
open RoofLocalization (Functor Transformation Inverse)

universe u v w x

noncomputable section

variable {C : SortCategory.{u,v}} {D : SortCategory.{w,x}}
  (cMarks : ∀ {X Y}, C.Hom X Y → Prop) (dMarks : ∀ {X Y}, D.Hom X Y → Prop)
  (extend : Functor C D) (restrict : Functor D C) (replace : Functor D D)
  (restrictsMarks : ∀ {X Y} (f : D.Hom X Y), dMarks f → cMarks (restrict.map f))

private abbrev qA := Localization.includeMaps cMarks
private abbrev qD := Localization.includeMaps dMarks
private abbrev extension := extend.comp (qD dMarks)

def restriction : Functor (Localization.category dMarks) (Localization.category cMarks) :=
  Localization.descend dMarks (restrict.comp (qA cMarks))
    (fun f proof => Localization.inverts cMarks (restrict.map f) (restrictsMarks f proof))

variable (unit : Transformation (RoofNerves.Nerve.identity C) (extend.comp restrict))
  (completionUnit : Transformation (RoofNerves.Nerve.identity D) replace)
  (evaluate : Transformation (restrict.comp extend) replace)
  (unitInverse : ∀ X, Inverse ((qA cMarks).map (unit.component X)))
  (completionInverse : ∀ Y, Inverse ((qD dMarks).map (completionUnit.component Y)))
  (evaluateInverse : ∀ Y, Inverse ((qD dMarks).map (evaluate.component Y)))
  (liftMarks : (∀ {X Y} (f : D.Hom X Y), dMarks f → Inverse ((extension dMarks extend).map (restrict.map f))) →
    ∀ {X Y} (f : C.Hom X Y), cMarks f → Inverse ((extension dMarks extend).map f))

private def replacementInverts {X Y : D.Obj} (f : D.Hom X Y) (marked : dMarks f) :
    Inverse ((qD dMarks).map (replace.map f)) :=
  let Q := qD dMarks
  let agrees := ((Q.map_comp _ _).symm.trans (congrArg Q.map (completionUnit.natural f))).trans (Q.map_comp _ _)
  InvertibleSquare.bottom agrees (completionInverse X) (completionInverse Y) (Localization.inverts dMarks f marked)

private def restrictionInverts {X Y : D.Obj} (f : D.Hom X Y) (marked : dMarks f) :
    Inverse ((extension dMarks extend).map (restrict.map f)) :=
  let Q := qD dMarks
  let agrees := ((Q.map_comp _ _).symm.trans (congrArg Q.map (evaluate.natural f))).trans (Q.map_comp _ _)
  InvertibleSquare.top agrees (evaluateInverse X) (evaluateInverse Y) (replacementInverts dMarks replace completionUnit completionInverse f marked)

def localizedExtension : Functor (Localization.category cMarks) (Localization.category dMarks) :=
  Localization.descend cMarks (extension dMarks extend)
    (liftMarks (restrictionInverts dMarks extend restrict replace completionUnit evaluate completionInverse evaluateInverse))

private abbrev replaced := Localization.descend dMarks (replace.comp (qD dMarks))
  (replacementInverts dMarks replace completionUnit completionInverse)

private abbrev longExtension := localizedExtension cMarks dMarks extend restrict replace completionUnit evaluate completionInverse evaluateInverse liftMarks

private def leftUnit : Transformation (RoofNerves.Nerve.identity (Localization.category cMarks))
    ((longExtension cMarks dMarks extend restrict replace completionUnit evaluate completionInverse evaluateInverse liftMarks).comp
      (restriction cMarks dMarks restrict restrictsMarks)) :=
  Localization.transformation cMarks (fun X => (qA cMarks).map (unit.component X)) fun f =>
    ((((qA cMarks).map_comp _ _).symm.trans (congrArg (qA cMarks).map (unit.natural f))).trans ((qA cMarks).map_comp _ _))

private def completionUnitLocalized : Transformation (RoofNerves.Nerve.identity (Localization.category dMarks))
    (replaced dMarks replace completionUnit completionInverse) :=
  Localization.transformation dMarks (fun X => (qD dMarks).map (completionUnit.component X)) fun f =>
    ((((qD dMarks).map_comp _ _).symm.trans (congrArg (qD dMarks).map (completionUnit.natural f))).trans ((qD dMarks).map_comp _ _))

private def evaluateLocalized : Transformation ((restriction cMarks dMarks restrict restrictsMarks).comp
    (longExtension cMarks dMarks extend restrict replace completionUnit evaluate completionInverse evaluateInverse liftMarks))
    (replaced dMarks replace completionUnit completionInverse) :=
  Localization.transformation dMarks (fun X => (qD dMarks).map (evaluate.component X)) fun f =>
    ((((qD dMarks).map_comp _ _).symm.trans (congrArg (qD dMarks).map (evaluate.natural f))).trans ((qD dMarks).map_comp _ _))

/-- The comparison uses only strict units and evaluation, their
    witnessed local inverses, and lifting of the actual marked arrows. -/
def equivalence : LocalizedEquivalence.Data (Localization.category cMarks) (Localization.category dMarks) where
  forward := longExtension cMarks dMarks extend restrict replace completionUnit evaluate completionInverse evaluateInverse liftMarks
  backward := restriction cMarks dMarks restrict restrictsMarks
  unit := leftUnit cMarks dMarks extend restrict replace restrictsMarks unit completionUnit evaluate completionInverse evaluateInverse liftMarks
  counit := LocalizedEquivalence.compose
    (evaluateLocalized cMarks dMarks extend restrict replace restrictsMarks completionUnit evaluate completionInverse evaluateInverse liftMarks)
    (LocalizedEquivalence.reverse (completionUnitLocalized dMarks replace completionUnit completionInverse) completionInverse)
  unitInverse := unitInverse
  counitInverse Y := composeInverse (evaluateInverse Y)
    ⟨(qD dMarks).map (completionUnit.component Y), (completionInverse Y).inv_forward, (completionInverse Y).forward_inv⟩

end
end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedCarrierReflection.MarkedRestrictionComparison
