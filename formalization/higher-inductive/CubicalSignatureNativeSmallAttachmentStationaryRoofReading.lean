import CubicalSignatureNativeSmallAttachmentMovingRoofs
import CubicalSignatureNativeSmallAttachmentPhysicalRefinement
import CubicalSignatureLocalizedRoofWordDescent
import CubicalSignatureLocalizedRoofAnchors

namespace NatCubical.Glue.Sections.SignatureNativeSmallAttachmentStationaryRoofReading

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Attachment Marked category)
open SignatureNativeSmallAttachmentHypercovers (hypercovers)
open SignatureNativeSmallAttachmentMovingRoofs (StationaryRefinement refined_motion roof)
open SignatureNativeSmallAttachmentPhysicalRefinement (ReifiedMotion)
open SignatureLocalizedRoofWordDescent (postcompose)
open SignatureLocalizedRoofRefinements (StrictLift mapRoof)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)
open RoofLocalization (Functor)
open GuardedCarrierReflection

universe u v w

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {arity : Shape P.paths}
  {attached : Attachment arity} {S : SortCategory.{v,w}} (select : Functor S (category attached))
  (weak : ∀ {X Y}, S.Hom X Y → Prop)
  (agrees : ∀ {X Y} (f : S.Hom X Y), Marked attached (select.map f) ↔ weak f)

abbrev GeometricRoof (X Y : S.Obj) :=
  Cocycle (D := category attached) (Marked attached) (select.obj X) (select.obj Y)

def originalImage {X Y : S.Obj} (source : Cocycle weak X Y) : GeometricRoof select X Y :=
  ⟨select.obj source.apex, select.map source.left, select.map source.right, (agrees source.left).mpr source.cover⟩

variable (strict : StrictLift select)

include strict in
theorem lift_inherited {X Y : S.Obj} (geometric : GeometricRoof select X Y)
    (chosen : S.Obj) (same : geometric.apex = select.obj chosen) :
    ∃ source : Cocycle weak X Y, originalImage select weak agrees source = geometric :=
  SignatureLocalizedRoofAnchors.lift_inherited select (Marked attached) weak agrees strict geometric chosen same

variable {X Y : S.Obj} {original : GeometricRoof select X Y}

private abbrev upper (motion : StationaryRefinement select original) :=
  roof motion.left motion.right motion.cover true

/-- Lift a geometric roof with an already selected apex using the two
    literal strict legs and its original left mark. -/
def chooseOfUpper (geometric : GeometricRoof select X Y) (apex : S.Obj)
    (reads : geometric.apex = select.obj apex) : Cocycle weak X Y :=
  Classical.choose (lift_inherited select weak agrees strict geometric apex reads)

theorem chooseOfUpper_image (geometric : GeometricRoof select X Y) (apex : S.Obj)
    (reads : geometric.apex = select.obj apex) :
    originalImage select weak agrees (chooseOfUpper select weak agrees strict geometric apex reads) = geometric :=
  Classical.choose_spec (lift_inherited select weak agrees strict geometric apex reads)

/-- Read the actual upper roof using the original source mark, retaining
    both strict legs and its complete named apex. -/
def chosenRoof (motion : StationaryRefinement select original) : Cocycle weak X Y :=
  chooseOfUpper select weak agrees strict (upper select motion) motion.apex motion.reads

theorem chosen_image (motion : StationaryRefinement select original) :
    originalImage select weak agrees (chosenRoof select weak agrees strict motion) = upper select motion :=
  chooseOfUpper_image select weak agrees strict (upper select motion) motion.apex motion.reads

theorem upper_fraction (motion : StationaryRefinement select original) :
    Localization.fraction (D := category attached) (Marked attached) (upper select motion) =
      Localization.fraction (D := category attached) (Marked attached) original :=
  ((Localization.fraction_eq_iff (D := category attached) (Marked attached) (hypercovers attached) original
    (upper select motion)).mpr (refined_motion motion.left motion.right motion.cover original motion.graph)).symm

theorem chosen_fraction (motion : StationaryRefinement select original) :
    Localization.fraction (D := category attached) (Marked attached)
        (originalImage select weak agrees (chosenRoof select weak agrees strict motion)) =
      Localization.fraction (D := category attached) (Marked attached) original :=
  (congrArg (Localization.fraction (D := category attached) (Marked attached))
    (chosen_image select weak agrees strict motion)).trans (upper_fraction select motion)

private abbrev LeftPreserves (r : GeometricRoof select X Y) :=
  r.left.display.value.Preserves r.apex.family.kan (select.obj X).family.kan

private abbrev RightPreserves (r : GeometricRoof select X Y) :=
  r.right.display.value.Preserves r.apex.family.kan (select.obj Y).family.kan

section Preserves

variable {cell : Context.{u}} {selectPhysical : Functor S (category (SignatureNativeSmallAttachmentProducts.attachment arity cell))}

/-- For the canonical physical reading, both strict chosen legs
    preserve the actual chosen Kan operations. -/
theorem chosen_preserves
    {X Y : S.Obj} {original : GeometricRoof selectPhysical X Y}
    (compatible : ∀ {A B} (f : S.Hom A B),
      Marked (SignatureNativeSmallAttachmentProducts.attachment arity cell) (selectPhysical.map f) ↔ weak f)
    (lift : StrictLift selectPhysical) (move : StationaryRefinement selectPhysical original)
    (M : ReifiedMotion arity cell original) (whole : M.upper = upper selectPhysical move) :
    let r := originalImage selectPhysical weak compatible (chosenRoof selectPhysical weak compatible lift move)
    LeftPreserves selectPhysical r ∧ RightPreserves selectPhysical r := by
  dsimp only
  have same := (chosen_image selectPhysical weak compatible lift move).trans whole.symm
  rw [same]
  exact ⟨M.upper_left_preserves, M.upper_right_preserves⟩

/-- The left comparison required by the forward action remains
    chosen-Kan-preserving after an arbitrary strict arrow is appended
    to the right of the canonical roof. -/
theorem chosen_post_left_preserves
    {X Y Z : S.Obj} {original : GeometricRoof selectPhysical X Y}
    (compatible : ∀ {A B} (f : S.Hom A B),
      Marked (SignatureNativeSmallAttachmentProducts.attachment arity cell) (selectPhysical.map f) ↔ weak f)
    (lift : StrictLift selectPhysical) (move : StationaryRefinement selectPhysical original)
    (M : ReifiedMotion arity cell original) (whole : M.upper = upper selectPhysical move)
    (arrow : S.Hom Y Z) :
    LeftPreserves selectPhysical (postcompose selectPhysical (Marked (SignatureNativeSmallAttachmentProducts.attachment arity cell))
      (originalImage selectPhysical weak compatible (chosenRoof selectPhysical weak compatible lift move)) arrow) :=
  (chosen_preserves weak compatible lift move M whole).1

end Preserves

include strict in
private theorem reflects_map {A B : S.Obj} {f g : S.Hom A B} (h : select.map f = select.map g) : f = g :=
  (strict.recovers f).symm.trans ((congrArg strict.lift h).trans (strict.recovers g))

/-- Lift both triangles of an ambient refinement of selected roofs
    through the strict presentation. -/
def lift_refinement {first next : Cocycle weak X Y}
    (step : Cocycle.Refinement (D := category attached) (Marked attached)
      (originalImage select weak agrees first) (originalImage select weak agrees next)) :
    Cocycle.Refinement weak first next where
  value := strict.lift step.value
  left := reflects_map select strict ((select.map_comp _ _).trans
    ((congrArg (fun f => (category attached).thenDo f (select.map next.left)) (strict.reads step.value)).trans step.left))
  right := reflects_map select strict ((select.map_comp _ _).trans
    ((congrArg (fun f => (category attached).thenDo f (select.map next.right)) (strict.reads step.value)).trans step.right))

/-- A geometric common refinement whose apex is another selected object
    identifies the two moved roofs in the actual original localization. -/
theorem shared_selected_apex {next : GeometricRoof select X Y}
    (firstMove : StationaryRefinement select original) (nextMove : StationaryRefinement select next)
    (shared : GeometricRoof select X Y) (chosen : S.Obj) (same : shared.apex = select.obj chosen)
    (before : Cocycle.Refinement (D := category attached) (Marked attached) shared (upper select firstMove))
    (after : Cocycle.Refinement (D := category attached) (Marked attached) shared (upper select nextMove)) :
    Localization.fraction weak (chosenRoof select weak agrees strict firstMove) =
      Localization.fraction weak (chosenRoof select weak agrees strict nextMove) := by
  obtain ⟨r, rImage⟩ := lift_inherited select weak agrees strict shared chosen same
  have before' : Cocycle.Refinement (D := category attached) (Marked attached) (originalImage select weak agrees r)
      (originalImage select weak agrees (chosenRoof select weak agrees strict firstMove)) := by
    rw [rImage, chosen_image]
    exact before
  have after' : Cocycle.Refinement (D := category attached) (Marked attached) (originalImage select weak agrees r)
      (originalImage select weak agrees (chosenRoof select weak agrees strict nextMove)) := by
    rw [rImage, chosen_image]
    exact after
  exact (Localization.fraction_refines weak (lift_refinement select weak agrees strict before')).symm.trans
    (Localization.fraction_refines weak (lift_refinement select weak agrees strict after'))

end
end NatCubical.Glue.Sections.SignatureNativeSmallAttachmentStationaryRoofReading
