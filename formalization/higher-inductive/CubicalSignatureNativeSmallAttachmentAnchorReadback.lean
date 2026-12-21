import CubicalSignatureNativeSmallAttachmentAnchorConnector
import CubicalSignatureNativeSmallAttachmentSelectedPath
import CubicalSignatureNativeSmallAttachmentStationaryRoofReading

namespace NatCubical.Glue.Sections.SignatureNativeSmallAttachmentAnchorReadback

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Attachment Model Arrow Marked category)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentRoofConnector (Roof)
open SignatureNativeSmallAttachmentPhysicalRefinement (ReifiedMotion)
open SignatureNativeSmallAttachmentRoofConnectorModels (normalRoof)
open SignatureNativeSmallAttachmentStationaryRoofReading (originalImage)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeSmallAttachmentHomotopy (FixesAttachment)
open SignatureNativeSmallAttachmentHypercovers (hypercovers)
open SignatureLocalizedRoofRefinements (StrictLift)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)
open RoofLocalization (Functor)
open GuardedCarrierReflection

universe u v w

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {arity : Shape P.paths} {attached : Attachment arity}
  {S : SortCategory.{v,w}} (present : Functor S (category attached)) (strict : StrictLift present)
  (weak : ∀ {X Y : S.Obj}, S.Hom X Y → Prop)
  (agrees : ∀ {X Y : S.Obj} (f : S.Hom X Y), Marked attached (present.map f) ↔ weak f)

section Comparison

variable {A B C pathB : S.Obj} (old new : Cocycle weak A B)
  (pathChart : present.obj pathB =
    SignatureNativeSmallAttachmentPointwisePath.model attached (present.obj B))
  (toOld : Arrow (present.obj C) (present.obj old.apex))
  (toNew : Arrow (present.obj C) (present.obj new.apex))
  (markedNew : Marked attached toNew)
  (leftAgrees : toNew.thenDo (present.map new.left) = toOld.thenDo (present.map old.left))

private abbrev left := toOld.thenDo (present.map old.left)
private abbrev oldRight := toOld.thenDo (present.map old.right)
private abbrev newRight := toNew.thenDo (present.map new.right)

variable (baseAgrees : (newRight present weak new toNew).old = (oldRight present weak old toOld).old)
  (line : RelativeMapHomotopy
    ((present.obj C).project.thenMap (arity.change (oldRight present weak old toOld).old)) (present.obj B).project)
  (fixed : FixesAttachment attached (present.obj B) (oldRight present weak old toOld).old line)
  (lower : (line.atEnd false).value = (oldRight present weak old toOld).value)
  (upper : (line.atEnd true).value = (newRight present weak new toNew).value)

include strict agrees pathChart markedNew leftAgrees baseAgrees fixed lower upper in
/-- A selected representative of the auxiliary connector compares the
    two source fractions. It suffices that its leg to the normalized apex
    is marked and its other leg has a stationary right homotopy and an
    exact left triangle. -/
theorem anchor_selected :
    Localization.fraction weak old = Localization.fraction weak new := by
  let q := strict.lift toOld
  let p := strict.lift toNew
  have mapped {T U V : S.Obj} (a : S.Hom T U) (b : S.Hom U V)
      (raw : Arrow (present.obj T) (present.obj U)) (read : present.map a = raw) :
      present.map (S.thenDo a b) = raw.thenDo (present.map b) :=
    (present.map_comp a b).trans (congrArg (fun f => f.thenDo (present.map b)) read)
  have q_left := mapped q old.left toOld (strict.reads toOld)
  have p_left := mapped p new.left toNew (strict.reads toNew)
  have q_right := mapped q old.right toOld (strict.reads toOld)
  have p_right := mapped p new.right toNew (strict.reads toNew)
  have mark : weak (S.thenDo q old.left) := by
    apply (agrees _).mp
    rw [q_left, ← leftAgrees]
    exact (hypercovers attached).composition markedNew ((agrees new.left).mpr new.cover)
  let bridge : Cocycle weak A B :=
    ⟨C, S.thenDo q old.left, S.thenDo q old.right, mark⟩
  have intoOld : Cocycle.Refinement weak bridge old := ⟨q, rfl, rfl⟩
  have intoNew : S.thenDo p new.left = bridge.left :=
    let equal := p_left.trans (leftAgrees.trans q_left.symm)
    (strict.recovers _).symm.trans ((congrArg strict.lift equal).trans (strict.recovers _))
  have compare : Localization.fraction weak bridge = Localization.fraction weak new :=
    SignatureNativeSmallAttachmentSelectedPath.fraction_equal present strict weak agrees pathChart p intoNew
      (oldRight present weak old toOld).old line fixed (congrArg Arrow.old q_right)
      ((congrArg Arrow.old p_right).trans baseAgrees)
      ((congrArg Arrow.value q_right).trans lower.symm)
      ((congrArg Arrow.value p_right).trans upper.symm)
  exact (Localization.fraction_refines weak intoOld).symm.trans compare


end Comparison

section Geometry

variable (cell : Context.{u}) {X Y : Model (attachment arity cell)}

/-- A marked comparison to the new apex, with the old left triangle
    and a right homotopy stationary on the actual entire name. -/
structure GeometricComparison (candidate : Model (attachment arity cell))
    (old new : Roof arity cell (X := X) (Y := Y)) where
  toOld : Arrow candidate old.apex
  toNew : Arrow candidate new.apex
  markedNew : Marked (attachment arity cell) toNew
  leftAgrees : toNew.thenDo new.left = toOld.thenDo old.left
  baseAgrees : (toNew.thenDo new.right).old = (toOld.thenDo old.right).old
  line : RelativeMapHomotopy (candidate.project.thenMap (arity.change (toOld.thenDo old.right).old)) Y.project
  fixed : FixesAttachment (attachment arity cell) Y (toOld.thenDo old.right).old line
  lower : (line.atEnd false).value = (toOld.thenDo old.right).value
  upper : (line.atEnd true).value = (toNew.thenDo new.right).value

open SignatureNativeSmallAttachmentAnchorConnector
  (apex toOld toNew toNew_marked left_triangle same_earlier compare stationary compare_lower_reads compare_upper_reads)

def physical {old : Roof arity cell (X := X) (Y := Y)}
    (M : ReifiedMotion arity cell old) (smallOld : Small.{u} old.apex.total) (smallRight : Small.{u} Y.total) :
    GeometricComparison cell (apex arity cell M smallOld smallRight) old
      (normalRoof arity cell M.physicalLine M.small) where
  toOld := toOld arity cell M smallOld smallRight
  toNew := toNew arity cell M smallOld smallRight
  markedNew := toNew_marked arity cell M smallOld smallRight
  leftAgrees := left_triangle arity cell M smallOld smallRight
  baseAgrees := (same_earlier arity cell M smallOld smallRight).symm
  line := compare arity cell M smallOld smallRight
  fixed := stationary arity cell M smallOld smallRight
  lower := compare_lower_reads arity cell M smallOld smallRight
  upper := compare_upper_reads arity cell M smallOld smallRight

open SignatureNativeSmallAttachmentAnchorConnector
  (coherentApex coherentOld coherentNew coherentNew_marked coherent_left)

/-- The same complete relative comparison on the alternate Kan
    choices sharing both prescribed apex projections. -/
def coherentPhysical {old : Roof arity cell (X := X) (Y := Y)}
    (M : ReifiedMotion arity cell old) (smallOld : Small.{u} old.apex.total) (smallRight : Small.{u} Y.total)
    (keep : old.left.display.value.Preserves old.apex.family.kan X.family.kan) :
    GeometricComparison cell (coherentApex arity cell M smallOld smallRight keep) old
      (normalRoof arity cell M.physicalLine M.small) where
  toOld := coherentOld arity cell M smallOld smallRight keep
  toNew := coherentNew arity cell M smallOld smallRight keep
  markedNew := coherentNew_marked arity cell M smallOld smallRight keep
  leftAgrees := coherent_left arity cell M smallOld smallRight keep
  baseAgrees := (same_earlier arity cell M smallOld smallRight).symm
  line := compare arity cell M smallOld smallRight
  fixed := stationary arity cell M smallOld smallRight
  lower := compare_lower_reads arity cell M smallOld smallRight
  upper := compare_upper_reads arity cell M smallOld smallRight

end Geometry

section SelectedPhysical

open SignatureNativeSmallAttachmentAnchorConnector (apex)

variable {cell : Context.{u}} (select : Functor S (category (attachment arity cell)))
  (lift : StrictLift select)
  (marks : ∀ {X Y}, S.Hom X Y → Prop)
  (exactMarks : ∀ {X Y : S.Obj} (f : S.Hom X Y), Marked (attachment arity cell) (select.map f) ↔ marks f)
  {A B C pathB : S.Obj} (old new : Cocycle marks A B)
  (readsPath : select.obj pathB =
    SignatureNativeSmallAttachmentPointwisePath.model (attachment arity cell) (select.obj B))
  (M : ReifiedMotion arity cell (originalImage select marks exactMarks old))
  (smallOld : Small.{u} (select.obj old.apex).total) (smallRight : Small.{u} (select.obj B).total)
  (newReads : originalImage select marks exactMarks new = M.upper)
  (connectorReads : select.obj C = apex arity cell M smallOld smallRight)

include lift readsPath newReads connectorReads in
/-- A single selected representation of the auxiliary physical
    connector anchors the normalized fraction to its original selected
    fraction, without a lifting assumption on the original name map. -/
theorem physical_anchor :
    Localization.fraction marks old = Localization.fraction marks new := by
  have normalized : originalImage select marks exactMarks new = normalRoof arity cell M.physicalLine M.small :=
    newReads.trans M.upper_eq.symm
  have base : GeometricComparison cell (apex arity cell M smallOld smallRight)
      (originalImage select marks exactMarks old) (normalRoof arity cell M.physicalLine M.small) :=
    physical cell M smallOld smallRight
  have comparison : GeometricComparison cell (select.obj C)
      (originalImage select marks exactMarks old) (originalImage select marks exactMarks new) :=
    connectorReads.symm ▸ normalized.symm ▸ base
  exact anchor_selected select lift marks exactMarks old new readsPath comparison.toOld comparison.toNew
    comparison.markedNew comparison.leftAgrees comparison.baseAgrees comparison.line comparison.fixed comparison.lower comparison.upper

end SelectedPhysical
end
end NatCubical.Glue.Sections.SignatureNativeSmallAttachmentAnchorReadback
