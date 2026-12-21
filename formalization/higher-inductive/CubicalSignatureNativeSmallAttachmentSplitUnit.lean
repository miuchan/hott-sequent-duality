import CubicalSignatureNativeJointPathRightMark
import CubicalSignatureNativeSmallAttachmentPhysicalRefinement
import CubicalSignatureNativeSmallAttachmentStationaryRoofReading
import CubicalSignatureLocalizedRoofSplitUnit

namespace NatCubical.Glue.Sections.SignatureNativeSmallAttachmentSplitUnit

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentModels (Model Marked category)
open SignatureNativeSmallAttachmentHypercovers (hypercovers)
open SignatureNativeSmallAttachmentMovingRoofs (StationaryRefinement StationaryReplacement roof)
open SignatureNativeSmallAttachmentRoofConnector (Roof)
open SignatureNativeSmallAttachmentPhysicalRefinement (ReifiedMotion)
open SignatureNativeSmallAttachmentRoofConnectorModels (normalRight normalRoof)
open SignatureNativeCheckedTorusShapeKanBridge (nameArrow_marked)
open SignatureNativeJointPathRightMark (rightUniform)
open SignatureNativeSmallAttachmentStationaryRoofReading (chosenRoof chosen_image chosen_fraction originalImage)
open SignatureLocalizedRoofRefinements (StrictLift)
open SignatureLocalizedRoofSplitUnit (invertible_fraction normalize post_of_chosen)
open SignatureHypercoverSpanComposition (graph)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Inverse)
open GuardedCarrierReflection

universe u v w

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {arity : Shape P.paths} {cell : Context.{u}}
  {X Y : Model (attachment arity cell)} {R : Roof arity cell (X := X) (Y := Y)}
  (M : ReifiedMotion arity cell R)

/-- The right marking is retained by the whole stationary motion,
    since it only depends on the displayed map of its upper right leg. -/
theorem right_marked (right : Marked (attachment arity cell) R.right) :
    Marked (attachment arity cell) M.upper.right := by
  rw [← M.upper_eq]
  change Marked (attachment arity cell) (normalRight arity cell M.physicalLine M.small)
  unfold normalRight
  exact nameArrow_marked _ _ _ _ _ _ _ _ _ _ right.1
    (rightUniform R.right.display.value (Classical.choice right.2) Y.family.kan)

section Readback

variable {S : SortCategory.{v,w}} (select : Functor S (category (attachment arity cell)))
  (weak : ∀ {X Y}, S.Hom X Y → Prop)
  (agrees : ∀ {X Y} (f : S.Hom X Y), Marked (attachment arity cell) (select.map f) ↔ weak f)
  (strict : StrictLift select)
  {A B : S.Obj} {R : Roof arity cell (X := select.obj A) (Y := select.obj B)}
  (motion : StationaryRefinement select R) (M : ReifiedMotion arity cell R)
  (same : M.upper = roof motion.left motion.right motion.cover true)

/-- If the original right leg is marked, the literal source reading of
    the stationary normalized roof is invertible. -/
def read_inverse (right : Marked (attachment arity cell) R.right) :
    Inverse (Localization.fraction weak (chosenRoof select weak agrees strict motion)) := by
  let chosen := chosenRoof select weak agrees strict motion
  have image : Marked (attachment arity cell) (select.map chosen.right) := by
    change Marked (attachment arity cell) (originalImage select weak agrees chosen).right
    have upper : originalImage select weak agrees chosen = M.upper :=
      (chosen_image select weak agrees strict motion).trans same.symm
    exact upper.symm ▸ right_marked M right
  exact invertible_fraction weak chosen ((agrees chosen.right).mp image)

/-- For the original identity roof both legs are identities. Therefore
    a reified stationary reading always supplies the split unit needed
    by the word criterion, without comparing the two chosen Kan operations
    on the normalized apex. -/
def identity_inverse {A : S.Obj}
    (motion : StationaryRefinement select
      (graph (hypercovers (attachment arity cell)) ((category (attachment arity cell)).id (select.obj A))))
    (M : ReifiedMotion arity cell
      (graph (hypercovers (attachment arity cell)) ((category (attachment arity cell)).id (select.obj A))))
    (same : M.upper = roof motion.left motion.right motion.cover true) :
    Inverse (Localization.fraction weak (chosenRoof select weak agrees strict motion)) :=
  read_inverse select weak agrees strict motion M same ((hypercovers (attachment arity cell)).identities _)

end Readback

section Action

open OperationalHypercovers (Cocycle)
open SignatureLocalizedRoofWordDescent (Normalization postcompose)

variable {S : SortCategory.{v,w}} (select : Functor S (category (attachment arity cell)))
  (weak : ∀ {X Y}, S.Hom X Y → Prop)
  (agrees : ∀ {X Y : S.Obj} (f : S.Hom X Y), Marked (attachment arity cell) (select.map f) ↔ weak f)
  (strict : StrictLift select)
  (replace : StationaryReplacement select)

private abbrev geometric (A B : S.Obj) := Roof arity cell (X := select.obj A) (Y := select.obj B)

private abbrev choice {A B : S.Obj} (r : geometric select A B) :=
  chosenRoof select weak agrees strict (replace r)

abbrev selectedRead {A B : S.Obj} (r : geometric select A B) :=
  Localization.fraction weak (choice select weak agrees strict replace r)

private abbrev identityRoof (A : S.Obj) :=
  graph (hypercovers (attachment arity cell)) ((category (attachment arity cell)).id (select.obj A))

/-- The normalization acquires a strict unit from the inverted actual
    right leg of the identity roof. The forward action only has to be
    tested on the chosen upper roofs of this replacement. -/
def fromCanonicalStationary
    (unitMotion : ∀ A : S.Obj, ReifiedMotion arity cell (identityRoof select A))
    (unitReads : ∀ A : S.Obj, let m := replace (identityRoof select A)
      (unitMotion A).upper = roof m.left m.right m.cover true)
    (refine : ∀ {A B : S.Obj} {before after : geometric select A B},
      Cocycle.Refinement (D := category (attachment arity cell)) (Marked (attachment arity cell)) before after →
        selectedRead select weak agrees strict replace before = selectedRead select weak agrees strict replace after)
    (post : ∀ {A B C : S.Obj} (before : geometric select A B) (arrow : S.Hom B C),
      selectedRead select weak agrees strict replace
        (postcompose select (Marked (attachment arity cell))
          (originalImage select weak agrees (choice select weak agrees strict replace before)) arrow) =
      (Localization.category weak).thenDo
        (selectedRead select weak agrees strict replace
          (originalImage select weak agrees (choice select weak agrees strict replace before)))
        ((Localization.includeMaps weak).map arrow)) :
    Normalization select (Marked (attachment arity cell)) (hypercovers (attachment arity cell)) weak :=
  let geomMark := @Marked K P arity (attachment arity cell)
  let system := hypercovers (attachment arity cell)
  let invertUnit A := identity_inverse select weak agrees strict (replace (identityRoof select A)) (unitMotion A) (unitReads A)
  normalize select (@geomMark) system weak (selectedRead select weak agrees strict replace)
    (fun edge => refine edge)
    (post_of_chosen select (@geomMark) system weak (selectedRead select weak agrees strict replace)
      (fun edge => refine edge)
      (choice select weak agrees strict replace) (originalImage select weak agrees)
      (fun before => chosen_fraction select weak agrees strict (replace before))
      (fun before arrow => post before arrow))
    (fun A => (invertUnit A).inv) (fun A => (invertUnit A).inv_forward)

/-- The same construction when the action test is stated on all
    actual source roofs. -/
def fromStationary
    (unitMotion : ∀ A : S.Obj, ReifiedMotion arity cell (identityRoof select A))
    (unitReads : ∀ A : S.Obj, let m := replace (identityRoof select A)
      (unitMotion A).upper = roof m.left m.right m.cover true)
    (refine : ∀ {A B : S.Obj} {before after : geometric select A B},
      Cocycle.Refinement (D := category (attachment arity cell)) (Marked (attachment arity cell)) before after →
        selectedRead select weak agrees strict replace before = selectedRead select weak agrees strict replace after)
    (post : ∀ {A B C : S.Obj} (before : Cocycle weak A B) (arrow : S.Hom B C),
      selectedRead select weak agrees strict replace
        (postcompose select (Marked (attachment arity cell)) (originalImage select weak agrees before) arrow) =
      (Localization.category weak).thenDo
        (selectedRead select weak agrees strict replace (originalImage select weak agrees before))
        ((Localization.includeMaps weak).map arrow)) :
    Normalization select (Marked (attachment arity cell)) (hypercovers (attachment arity cell)) weak :=
  fromCanonicalStationary select weak agrees strict replace unitMotion unitReads refine
    (fun before arrow => post (choice select weak agrees strict replace before) arrow)

end Action
end
end NatCubical.Glue.Sections.SignatureNativeSmallAttachmentSplitUnit
