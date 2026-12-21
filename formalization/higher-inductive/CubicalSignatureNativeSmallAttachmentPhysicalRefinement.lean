import CubicalSignatureNativeSmallAttachmentPhysicalMotion

namespace NatCubical.Glue.Sections.SignatureNativeSmallAttachmentPhysicalRefinement

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Model Marked)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentRoofConnector
  (Marks Roof Normalization physical geometricName normalProject towardLeft towardRight)
open SignatureNativeSmallAttachmentPhysicalMotion
  (reified reifiedMotion fromStationary physical_start upper_roof)
open SignatureNativeSmallAttachmentMovingNaturality (Motion Move)
open SignatureNativeSmallAttachmentMovingRoofs (fixed roof)
open SignatureNativeSmallAttachmentRoofConnectorModels
  (common refineFirst refineNext normalLeft_preserves normalRight_preserves)
open SignatureNativeSmallKanDisplay (decode)
open SignatureNativeRelativeKanSmallness (Small)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers (Cocycle)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} (arity : Shape P.paths) (cell : Context.{u})
  {X Y : Model (attachment arity cell)}

/-- A stationary motion on the reified path display whose displayed
    legs are the two literal evaluations of the original path apex. -/
structure ReifiedMotion (R : Roof arity cell (X := X) (Y := Y)) where
  small : Small.{u} (physical arity cell R)
  line : RelativeMapHomotopy ((attachment arity cell).project (reified arity cell R small).old)
    (reified arity cell R small).project
  starts : (line.atEnd false).value = (reified arity cell R small).name.value
  left : Move (reifiedMotion arity cell R small line starts) (fixed X)
  right : Move (reifiedMotion arity cell R small line starts) (fixed Y)
  left_map : left.start.value = (decode (normalProject arity cell R) small).value.thenMap
    (towardLeft arity cell R).value
  right_map : right.start.value = (decode (normalProject arity cell R) small).value.thenMap
    (towardRight arity cell R).value
  left_old : left.start.old = R.left.old
  right_old : right.start.old = R.right.old
  mark : Marked (attachment arity cell) left.start

namespace ReifiedMotion

variable {arity cell} {R : Roof arity cell (X := X) (Y := Y)} (M : ReifiedMotion arity cell R)

abbrev physicalLine : Normalization arity cell R :=
  fromStationary arity cell R M.small M.line M.starts M.left M.right M.left_map M.right_map

theorem physicalStarts : (M.physicalLine.atEnd false).value = geometricName arity cell R :=
  physical_start arity cell R M.small M.line _ _ M.starts

def upper : Roof arity cell (X := X) (Y := Y) := roof M.left M.right M.mark true

theorem upper_eq :
    SignatureNativeSmallAttachmentRoofConnectorModels.normalRoof arity cell M.physicalLine M.small = M.upper :=
  upper_roof arity cell R M.small M.line M.starts M.left M.right M.left_map M.right_map M.left_old M.right_old M.mark

/-- Changing the name of the path apex keeps its exact chosen Kan
    operation and both chosen-preserving endpoint legs. -/
theorem upper_left_preserves :
    M.upper.left.display.value.Preserves M.upper.apex.family.kan X.family.kan := by
  rw [← M.upper_eq]
  exact normalLeft_preserves arity cell M.physicalLine M.small

theorem upper_right_preserves :
    M.upper.right.display.value.Preserves M.upper.apex.family.kan Y.family.kan := by
  rw [← M.upper_eq]
  exact normalRight_preserves arity cell M.physicalLine M.small

variable {R : Roof arity cell (X := X) (Y := Y)} (small : Small.{u} (physical arity cell R))

/-- Reidentify a stationary motion starting at a copy of the physical
    path display, retaining the exact upper roof. -/
def read (motion : Motion (attachment arity cell)) (start : motion.start = reified arity cell R small)
    (left : Move motion (fixed X)) (right : Move motion (fixed Y))
    (leftMap : HEq left.start.value ((decode (normalProject arity cell R) small).value.thenMap
      (towardLeft arity cell R).value))
    (rightMap : HEq right.start.value ((decode (normalProject arity cell R) small).value.thenMap
      (towardRight arity cell R).value))
    (leftOld : HEq left.start.old R.left.old) (rightOld : HEq right.start.old R.right.old)
    (mark : Marked (attachment arity cell) left.start) :
    { M : ReifiedMotion arity cell R // M.upper = roof left right mark true } := by
  cases motion with
  | mk initial line starts =>
    dsimp at start
    subst initial
    exact ⟨⟨small, line, starts, left, right, eq_of_heq leftMap, eq_of_heq rightMap,
      eq_of_heq leftOld, eq_of_heq rightOld, mark⟩, rfl⟩

end ReifiedMotion

variable {R T : Roof arity cell (X := X) (Y := Y)}
  (e : Cocycle.Refinement (@Marks K P arity cell) R T)
  (first : ReifiedMotion arity cell R) (next : ReifiedMotion arity cell T)

abbrev commonUpper : Roof arity cell (X := X) (Y := Y) :=
  common arity cell R T e first.physicalLine next.physicalLine first.physicalStarts next.physicalStarts first.small next.small

/-- A strict refinement of the original roofs gives a common marked
    geometric roof under the two actual stationary upper roofs. -/
def toFirst : Cocycle.Refinement (@Marks K P arity cell)
    (commonUpper arity cell e first next) first.upper :=
  first.upper_eq ▸ refineFirst arity cell R T e first.physicalLine next.physicalLine
    first.physicalStarts next.physicalStarts first.small next.small

def toNext : Cocycle.Refinement (@Marks K P arity cell)
    (commonUpper arity cell e first next) next.upper :=
  next.upper_eq ▸ refineNext arity cell R T e first.physicalLine next.physicalLine
    first.physicalStarts next.physicalStarts first.small next.small

end
end NatCubical.Glue.Sections.SignatureNativeSmallAttachmentPhysicalRefinement
