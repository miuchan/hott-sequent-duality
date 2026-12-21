import CubicalSignatureNativeSmallAttachmentAnchorReadback
import CubicalSignatureNativeUniformNameMotion
import CubicalSignatureAlgebraMapPathComposition

namespace NatCubical.Glue.Sections.SignatureNativeSmallAttachmentAnchorRepair

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Attachment Model Arrow Marked category)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentRoofConnector (Roof)
open SignatureNativeSmallAttachmentAnchorReadback (GeometricComparison anchor_selected)
open SignatureNativeSmallAttachmentStationaryRoofReading (originalImage)
open SignatureNativeSmallAttachmentHypercovers (hypercovers)
open SignatureNativeUniformNameMotion (LiftsUniform trajectory endpointRequest change_restriction)
open SignatureLocalizedRoofRefinements (StrictLift)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths constant)
open BrownMappingPathFibration (RelativeEnds relativeEndsMap relativeEnds)
open OperationalHypercovers (Cocycle)
open RoofLocalization (Functor)
open GuardedCarrierReflection

universe u v w

noncomputable section

section Projection

variable {S A E B Q : Context.{u}} {source : Map S Q} {overA : Map A Q}
  {parameter : Map A B} {over : Map E B}
  (initial : RelativeMapHomotopy parameter over)
  (begin : Map S A) (move : RelativeMapHomotopy source overA)

private theorem trajectory_request : (trajectory initial).thenMap (relativeEndsMap over) = endpointRequest initial :=
  Map.equal_of_apply_eq fun point => RelativeEnds.ext over (initial.lineAt point) rfl

variable (held : ∀ {d} (point : S.At d),
  (endpointRequest initial).apply (move.line point) =
    (relativeEnds over).restrict ((begin.thenMap (endpointRequest initial)).apply point) CubeSub.weaken)

/-- A motion of the full name projects to a motion of its right
    paths over the same complete two-endpoint request. -/
def projectMotion : RelativeMapHomotopy (begin.thenMap (endpointRequest initial)) (relativeEndsMap over) where
  line point := (trajectory initial).apply (move.line point)
  lineAt point := (congrArg (fun map => map.apply (move.line point)) (trajectory_request initial)).trans (held point)
  natural point sub := ((trajectory initial).natural (move.line point) sub.lift).trans
    (congrArg (trajectory initial).apply (move.natural point sub))

theorem project_end (side : Bool) :
    ((projectMotion initial begin move held).atEnd side).value = (move.atEnd side).value.thenMap (trajectory initial) :=
  Map.equal_of_apply_eq fun point => (trajectory initial).natural (move.line point) (CubeSub.close side)

end Projection

section Repair

variable {K : Context.{u}} {P : Prefix K} {arity : Shape P.paths} {cell : Context.{u}}
  {X Y W : Model (attachment arity cell)} {old new : Roof arity cell (X := X) (Y := Y)}

/-- The strict legs and the expressed right homotopy before enforcing
    its stationarity on the full name. -/
structure ComparisonData (W : Model (attachment arity cell))
    (old new : Roof arity cell (X := X) (Y := Y)) where
  toOld : Arrow W old.apex
  toNew : Arrow W new.apex
  markedNew : Marked (attachment arity cell) toNew
  leftAgrees : toNew.thenDo new.left = toOld.thenDo old.left
  baseAgrees : (toNew.thenDo new.right).old = (toOld.thenDo old.right).old
  line : RelativeMapHomotopy (W.project.thenMap (arity.change (toOld.thenDo old.right).old)) Y.project
  lower : (line.atEnd false).value = (toOld.thenDo old.right).value
  upper : (line.atEnd true).value = (toNew.thenDo new.right).value

variable (comparison : ComparisonData W old new)

abbrev constantTarget : Map ((attachment arity cell).total W.old) (paths Y.total) :=
  (((attachment arity cell).map (comparison.toOld.thenDo old.right).old).value.thenMap Y.name.value).thenMap
    (constant Y.total)

variable (lifting : LiftsUniform W.name.value)
  (motion : RelativeMapHomotopy (W.name.value.thenMap (endpointRequest comparison.line)) (relativeEndsMap Y.project))
  (starts : (motion.atEnd false).value = W.name.value.thenMap (trajectory comparison.line))
  (finishes : (motion.atEnd true).value = constantTarget comparison)

/-- A specified relative null motion on the full name suffices after
    lifting against uniform maps, without stationary chosen horn
    readings in the initial right comparison. -/
def repair : GeometricComparison cell W old new := by
  let repaired := change_restriction W.name.value comparison.line motion starts lifting Y.family.kan
  let line := Classical.choose repaired
  have reads := Classical.choose_spec repaired
  refine ⟨comparison.toOld, comparison.toNew, comparison.markedNew, comparison.leftAgrees, comparison.baseAgrees,
    line, ?_, (reads.1 false).trans comparison.lower, (reads.1 true).trans comparison.upper⟩
  intro d point
  exact congrArg (fun map => map.apply point) (reads.2.trans finishes)

end Repair

section Cover

variable {K : Context.{u}} {P : Prefix K} {arity : Shape P.paths} {cell : Context.{u}}
  {X Y W V : Model (attachment arity cell)} {old new : Roof arity cell (X := X) (Y := Y)}
  (comparison : ComparisonData W old new)
  (cover : Arrow V W) (covers : Marked (attachment arity cell) cover)

private abbrev oldRight := comparison.toOld.thenDo old.right
private abbrev pullOld := (cover.thenDo comparison.toOld).thenDo old.left
private abbrev pullRight := (cover.thenDo comparison.toOld).thenDo old.right
private abbrev pullNewRight := (cover.thenDo comparison.toNew).thenDo new.right

private theorem pull_left :
    (cover.thenDo comparison.toNew).thenDo new.left = pullOld comparison cover :=
  ((category (attachment arity cell)).assoc cover comparison.toNew new.left).trans
    ((congrArg cover.thenDo comparison.leftAgrees).trans ((category (attachment arity cell)).assoc cover comparison.toOld old.left).symm)

private theorem pull_old :
    (cover.thenDo (oldRight comparison)).old = (pullRight comparison cover).old :=
  congrArg Arrow.old ((category (attachment arity cell)).assoc cover comparison.toOld old.right).symm

private theorem pull_earlier :
    (pullNewRight comparison cover).old = (pullRight comparison cover).old :=
  (congrArg Arrow.old ((category (attachment arity cell)).assoc cover comparison.toNew new.right)).trans
    ((congrArg (P.models.thenDo cover.old) comparison.baseAgrees).trans (pull_old comparison cover))

private theorem parameter_pull :
    cover.value.thenMap (W.project.thenMap (arity.change (oldRight comparison).old)) =
      V.project.thenMap (arity.change (pullRight comparison cover).old) :=
  Map.equal_of_apply_eq fun point =>
    (congrArg (arity.change (oldRight comparison).old).apply (cover.display.value.over point)).trans
      ((congrArg (fun map => map.apply (V.project.apply point)) (arity.change_comp cover.old (oldRight comparison).old).symm).trans
        (congrArg (fun f => (arity.change f).apply (V.project.apply point)) (pull_old comparison cover)))

private abbrev linePull : RelativeMapHomotopy
    (V.project.thenMap (arity.change (pullRight comparison cover).old)) Y.project where
  line point := comparison.line.line (cover.value.apply point)
  lineAt point := (comparison.line.lineAt (cover.value.apply point)).trans
    (congrArg (fun map : Map V.total (arity.space Y.old) => (arity.space Y.old).restrict (map.apply point) BoundSides.CubeSub.weaken)
      (parameter_pull comparison cover))
  natural point sub := (comparison.line.natural (cover.value.apply point) sub).trans
    (congrArg comparison.line.line (cover.value.natural point sub))

/-- A marked cover retains the right comparison and both exact earlier
    reads. Rectification can be carried out after this replacement. -/
def pullComparison : ComparisonData V old new where
  toOld := cover.thenDo comparison.toOld
  toNew := cover.thenDo comparison.toNew
  markedNew := (hypercovers (attachment arity cell)).composition covers comparison.markedNew
  leftAgrees := pull_left comparison cover
  baseAgrees := pull_earlier comparison cover
  line := linePull comparison cover
  lower := congrArg cover.value.thenMap comparison.lower
  upper := congrArg cover.value.thenMap comparison.upper

private abbrev nameChange := ((attachment arity cell).map cover.old).value
private abbrev pulled := pullComparison comparison cover covers

private theorem request_pull :
    endpointRequest (pulled comparison cover covers).line =
      cover.value.thenMap (endpointRequest comparison.line) :=
  Map.equal_of_apply_eq fun point => RelativeEnds.ext _
    (congrArg (fun map : Map V.total (arity.space Y.old) => (arity.space Y.old).restrict (map.apply point) BoundSides.CubeSub.weaken)
      (parameter_pull comparison cover).symm) (funext fun _ => rfl)

private theorem restriction_pull :
    V.name.value.thenMap (endpointRequest (pulled comparison cover covers).line) =
      (nameChange cover).thenMap (W.name.value.thenMap (endpointRequest comparison.line)) :=
  (congrArg V.name.value.thenMap (request_pull comparison cover covers)).trans
    (congrArg (fun map => map.thenMap (endpointRequest comparison.line)) cover.reads)

variable (motion : RelativeMapHomotopy (W.name.value.thenMap (endpointRequest comparison.line)) (relativeEndsMap Y.project))

/-- Pull a relative correction of the whole named restriction through
    the marked cover, preserving both endpoints. -/
def pullMotion : RelativeMapHomotopy (V.name.value.thenMap (endpointRequest (pulled comparison cover covers).line))
    (relativeEndsMap Y.project) where
  line point := motion.line ((nameChange cover).apply point)
  lineAt point := (motion.lineAt ((nameChange cover).apply point)).trans
    (congrArg (fun map => (relativeEnds Y.project).restrict (map.apply point) BoundSides.CubeSub.weaken)
      (restriction_pull comparison cover covers).symm)
  natural point sub := (motion.natural ((nameChange cover).apply point) sub).trans (congrArg motion.line ((nameChange cover).natural point sub))

variable (starts : (motion.atEnd false).value = W.name.value.thenMap (trajectory comparison.line))
  (finishes : (motion.atEnd true).value = constantTarget comparison)

include starts in
theorem pullMotion_starts :
    ((pullMotion comparison cover covers motion).atEnd false).value =
      V.name.value.thenMap (trajectory (pulled comparison cover covers).line) :=
  (congrArg (nameChange cover).thenMap starts).trans
    (congrArg (fun map => map.thenMap (trajectory comparison.line)) cover.reads.symm)

include finishes in
theorem pullMotion_finishes :
    ((pullMotion comparison cover covers motion).atEnd true).value = constantTarget (pulled comparison cover covers) :=
  (congrArg (nameChange cover).thenMap finishes).trans
    (congrArg (fun map => map.thenMap (Y.name.value.thenMap (constant Y.total)))
      (((attachment arity cell).map_comp cover.old (oldRight comparison).old).symm.trans
        (congrArg (fun old => ((attachment arity cell).map old).value) (pull_old comparison cover))))

end Cover

section Fractions

variable {K : Context.{u}} {P : Prefix K} {arity : Shape P.paths} {cell : Context.{u}}
  {S : SortCategory.{v,w}} (select : Functor S (category (attachment arity cell))) (strict : StrictLift select)
  (weak : ∀ {A B}, S.Hom A B → Prop) (agrees : ∀ {A B : S.Obj}, ∀ (f : S.Hom A B), Marked (attachment arity cell) (select.map f) ↔ weak f)
  {X Y W pathY : S.Obj} (old new : Cocycle weak X Y)
  (pathChart : select.obj pathY = SignatureNativeSmallAttachmentPointwisePath.model (attachment arity cell) (select.obj Y))
  (comparison : ComparisonData (select.obj W) (originalImage select weak agrees old) (originalImage select weak agrees new))
  (lifting : LiftsUniform (select.obj W).name.value)
  (motion : RelativeMapHomotopy ((select.obj W).name.value.thenMap (endpointRequest comparison.line))
    (relativeEndsMap (select.obj Y).project))
  (starts : (motion.atEnd false).value = (select.obj W).name.value.thenMap (trajectory comparison.line))
  (finishes : (motion.atEnd true).value = constantTarget comparison)

include strict pathChart lifting starts finishes in
/-- A repaired right motion gives the same actual selected fraction.
    The auxiliary apex may be a further selected marked refinement. -/
theorem anchor_after_repair :
    Localization.fraction weak old = Localization.fraction weak new :=
  let repaired := repair comparison lifting motion starts finishes
  anchor_selected select strict weak agrees old new pathChart repaired.toOld repaired.toNew
    repaired.markedNew repaired.leftAgrees repaired.baseAgrees repaired.line repaired.fixed repaired.lower repaired.upper


section SelectedCover

variable {candidate : Model (attachment arity cell)} {V : S.Obj}
  (initial : ComparisonData candidate (originalImage select weak agrees old) (originalImage select weak agrees new))
  (cover : Arrow (select.obj V) candidate) (covers : Marked (attachment arity cell) cover)
  (nameLifts : LiftsUniform (select.obj V).name.value)
  (namedMotion : RelativeMapHomotopy (candidate.name.value.thenMap (endpointRequest initial.line))
    (relativeEndsMap (select.obj Y).project))
  (begins : (namedMotion.atEnd false).value = candidate.name.value.thenMap (trajectory initial.line))
  (ends : (namedMotion.atEnd true).value = constantTarget initial)

include strict pathChart cover covers nameLifts begins ends in
/-- A marked selected cover with a lifting name suffices to anchor
    the roofs, when a named correction of the original right path
    is given relative to both exact endpoints. -/
theorem anchor_after_cover :
    Localization.fraction weak old = Localization.fraction weak new :=
  anchor_after_repair select strict weak agrees old new pathChart (pullComparison initial cover covers) nameLifts
    (pullMotion initial cover covers namedMotion) (pullMotion_starts initial cover covers namedMotion begins)
    (pullMotion_finishes initial cover covers namedMotion ends)

end SelectedCover

end Fractions
end
end NatCubical.Glue.Sections.SignatureNativeSmallAttachmentAnchorRepair
