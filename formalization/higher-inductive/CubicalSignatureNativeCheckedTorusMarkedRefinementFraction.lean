import CubicalSignatureNativeCheckedTorusConnectorLift
import CubicalSignatureLocalizedCocyclePresentation

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusMarkedRefinementFraction

open SignatureNativeCheckedTorusConnectorLift (ReselectedConnector)
open SignatureNativeCheckedTorusFifthStrict (Diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel RecordedArrow models)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)
open GuardedCarrierReflection

universe u v w

noncomputable section

variable {C : SortCategory.{v,w}} (D : Diagram.{u,v,w} C)
  (marks : ∀ {A B : C.Obj}, C.Hom A B → Prop)
  (weak : ∀ {A B : (models D).Obj}, (models D).Hom A B → Prop)
  (reads : ∀ {A B : (models D).Obj} (f : (models D).Hom A B), weak f ↔ marks f.old)
  {X Y : RecordedModel D} (first next : Cocycle (D := models D) weak X Y)
  (compose : ∀ {A B Z} {a : C.Hom A B} {b : C.Hom B Z}, marks a → marks b → marks (C.thenDo a b))
  {W : C.Obj} {f : C.Hom W first.apex.old} {g : C.Hom W next.apex.old}
  (connector : ReselectedConnector D marks (A := first.apex) (B := next.apex) f g)
  (onLeft : C.thenDo f first.left.old = C.thenDo g next.left.old)
  (onRight : C.thenDo f first.right.old = C.thenDo g next.right.old)

include reads compose connector onLeft onRight in
/-- A native selected connector with two exact endpoint triangles
    identifies the fractions with their literal source marking. -/
theorem fraction_eq :
    Localization.fraction weak first = Localization.fraction weak next := by
  rcases connector with ⟨model, oldReads, toFirst, toNext, firstOld, nextOld, marked⟩
  subst W
  cases eq_of_heq firstOld
  cases eq_of_heq nextOld
  let shared : Cocycle (D := models D) weak X Y :=
    ⟨model, toFirst.thenMap first.left, toFirst.thenMap first.right,
      (reads _).mpr (compose marked ((reads first.left).mp first.cover))⟩
  have a : Cocycle.Refinement weak shared first := ⟨toFirst, rfl, rfl⟩
  have b : Cocycle.Refinement weak shared next := ⟨toNext, RecordedArrow.ext onLeft.symm, RecordedArrow.ext onRight.symm⟩
  exact (Localization.fraction_refines weak a).symm.trans (Localization.fraction_refines weak b)

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusMarkedRefinementFraction
