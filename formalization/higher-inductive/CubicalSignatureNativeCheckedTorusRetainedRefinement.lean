import CubicalSignatureNativeCheckedTorusRecordedArrows
import CubicalSignatureLocalizedCocyclePresentation

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusRetainedRefinement

open SignatureNativeCheckedTorusFifthStrict (Diagram)
open SignatureNativeCheckedTorusRecordedArrows
  (RecordedModel RecordedArrow WithHorns models presentFunctor introduce retain retainBetween introduceMap
   introduce_retain introduce_retain_map retain_introduce_map)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)
open GuardedCarrierReflection

universe u v w

noncomputable section

variable {C : SortCategory.{v,w}} (D : Diagram.{u,v,w} C)
  (marks : ∀ {X Y}, C.Hom X Y → Prop)

abbrev selectedMarks {X Y : (WithHorns D).Obj} (f : (WithHorns D).Hom X Y) : Prop :=
  marks f.val.old.val

abbrev recordedMarks {X Y : (models D).Obj} (f : (models D).Hom X Y) : Prop :=
  marks f.old

variable {X Y : (WithHorns D).Obj}

def recordRoof (roof : Cocycle (selectedMarks D marks) X Y) :
    Cocycle (recordedMarks D marks) (introduce D X) (introduce D Y) where
  apex := introduce D roof.apex
  left := introduceMap D roof.left
  right := introduceMap D roof.right
  cover := roof.cover

variable (roof : Cocycle (recordedMarks D marks) (introduce D X) (introduce D Y))

private abbrev source_eq := (introduce_retain D roof.apex).symm

private def retag {Z : (WithHorns D).Obj} (leg : RecordedArrow D roof.apex (introduce D Z)) :
    RecordedArrow D (introduce D (retain D roof.apex)) (introduce D Z) :=
  MarkedComma.castArrow (A := models D) (source_eq D marks roof) rfl leg

private def retainLeg {Z : (WithHorns D).Obj} (leg : RecordedArrow D roof.apex (introduce D Z)) :
    (WithHorns D).Hom (retain D roof.apex) Z :=
  retainBetween D (retag D marks roof leg)

private theorem retag_marked {A A' B : RecordedModel D} (same : A = A') (leg : RecordedArrow D A B)
    (cover : recordedMarks D marks leg) :
    recordedMarks D marks (MarkedComma.castArrow (A := models D) same rfl leg) := by
  cases same
  exact cover

/-- A recorded roof between actual fifth names reads back to an
    actual roof with the same inherited prefix mark. -/
def retainRoof : Cocycle (selectedMarks D marks) X Y where
  apex := retain D roof.apex
  left := retainLeg D marks roof roof.left
  right := retainLeg D marks roof roof.right
  cover := retag_marked D marks (source_eq D marks roof) roof.left roof.cover

private theorem record_leg {Z : (WithHorns D).Obj} (leg : RecordedArrow D roof.apex (introduce D Z)) :
    (presentFunctor D).map (retainLeg D marks roof leg) = retag D marks roof leg :=
  introduce_retain_map D (retag D marks roof leg)

private theorem retag_comp {A A' B Z : RecordedModel D} (same : A = A')
    (first : RecordedArrow D A B) (next : RecordedArrow D B Z) :
    (RecordedArrow.thenMap (MarkedComma.castArrow (A := models D) same rfl first) next) =
      MarkedComma.castArrow (A := models D) same rfl (RecordedArrow.thenMap first next) := by
  cases same
  rfl

private theorem faithful {A B : (WithHorns D).Obj} {f g : (WithHorns D).Hom A B}
    (agrees : (presentFunctor D).map f = (presentFunctor D).map g) : f = g :=
  (retain_introduce_map D f).symm.trans ((congrArg (retainBetween D) agrees).trans (retain_introduce_map D g))

private theorem triangle {A B : (WithHorns D).Obj} (first : RecordedArrow D roof.apex (introduce D A))
    (next : (WithHorns D).Hom A B) (target : RecordedArrow D roof.apex (introduce D B))
    (exact : RecordedArrow.thenMap first (introduceMap D next) = target) :
    (WithHorns D).thenDo (retainLeg D marks roof first) next = retainLeg D marks roof target := by
  apply faithful D
  let read := presentFunctor D
  exact (read.map_comp _ _).trans ((congrArg (fun f => RecordedArrow.thenMap f (introduceMap D next))
      (record_leg D marks roof first)).trans
    ((retag_comp D (source_eq D marks roof) first (introduceMap D next)).trans
      ((congrArg (retag D marks roof) exact).trans (record_leg D marks roof target).symm)))

/-- A strict recorded refinement with a retained apex gives a strict
    refinement of the actual native roofs, with both triangles. -/
def retainRefinement (target : Cocycle (selectedMarks D marks) X Y)
    (refinement : Cocycle.Refinement (recordedMarks D marks) roof (recordRoof D marks target)) :
    Cocycle.Refinement (selectedMarks D marks) (retainRoof D marks roof) target where
  value := retainLeg D marks roof refinement.value
  left := triangle D marks roof refinement.value target.left roof.left refinement.left
  right := triangle D marks roof refinement.value target.right roof.right refinement.right

/-- A common recorded refinement gives equality of the actual native
    fractions in the localization at the inherited marks. -/
theorem equal_fractions (first next : Cocycle (selectedMarks D marks) X Y)
    (toFirst : Cocycle.Refinement (recordedMarks D marks) roof (recordRoof D marks first))
    (toNext : Cocycle.Refinement (recordedMarks D marks) roof (recordRoof D marks next)) :
    Localization.fraction (selectedMarks D marks) first = Localization.fraction (selectedMarks D marks) next :=
  (Localization.fraction_refines _ (retainRefinement D marks roof first toFirst)).symm.trans
    (Localization.fraction_refines _ (retainRefinement D marks roof next toNext))

section CompositeTriangles

/-- Read equality of the original native fractions directly from the
    two earlier triangles of a reselected marked connector. -/
theorem equal_fractions_of_triangles
    (first next : Cocycle (selectedMarks D marks) X Y)
    (compose : ∀ {A B Z} {a : C.Hom A B} {b : C.Hom B Z}, marks a → marks b → marks (C.thenDo a b))
    {apex : RecordedModel D}
    (toFirst : RecordedArrow D apex (introduce D first.apex))
    (toNext : RecordedArrow D apex (introduce D next.apex)) (marked : marks toFirst.old)
    (left : C.thenDo toFirst.old first.left.val.old.val = C.thenDo toNext.old next.left.val.old.val)
    (right : C.thenDo toFirst.old first.right.val.old.val = C.thenDo toNext.old next.right.val.old.val) :
    Localization.fraction (selectedMarks D marks) first = Localization.fraction (selectedMarks D marks) next := by
  let recordedFirst := recordRoof D marks first
  let recordedNext := recordRoof D marks next
  let common : Cocycle (recordedMarks D marks) (introduce D X) (introduce D Y) :=
    ⟨apex, toFirst.thenMap recordedFirst.left, toFirst.thenMap recordedFirst.right, compose marked first.cover⟩
  have firstRefinement : Cocycle.Refinement (recordedMarks D marks) common recordedFirst :=
    ⟨toFirst, rfl, rfl⟩
  have nextRefinement : Cocycle.Refinement (recordedMarks D marks) common recordedNext :=
    ⟨toNext, RecordedArrow.ext left.symm, RecordedArrow.ext right.symm⟩
  exact equal_fractions D marks common first next firstRefinement nextRefinement

end CompositeTriangles

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusRetainedRefinement
