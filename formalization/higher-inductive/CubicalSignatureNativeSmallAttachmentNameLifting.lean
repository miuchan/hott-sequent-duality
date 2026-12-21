import CubicalSignatureNativeSmallAttachmentSelectedPath
import CubicalSignatureNativeKanLeftLifting
import CubicalSignatureNativeGuardedCellFilling
import CubicalSignatureMixedFramePullbacks

namespace NatCubical.Glue.Sections.SignatureNativeSmallAttachmentNameLifting

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Attachment Model Arrow Marked category)
open SignatureNativeSmallAttachmentHomotopy (FixesAttachment)
open SignatureNativePrefixUniverseModels (matchingMap matchingTarget)
open SignatureNativeKanLeftLifting (Lifts)
open SignatureNativeGuardedCellFilling (pathRequest)
open SignatureMixedFramePullbacks (constantLine)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths constant)
open BrownMappingPathFibration (RelativeEnds relativeEnds relativeEndsMap relativeEndsKan)
open PrincipalMatching (SortCategory)
open RoofLocalization (Functor)
open OperationalHypercovers (Cocycle)
open SignatureLocalizedRoofRefinements (StrictLift)
open GuardedCarrierReflection

universe u v w

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {arity : Shape P.paths} {attached : Attachment arity}

section Factor

variable {earlier later target : Model attached} (markedLeg : Arrow earlier target) (other : Arrow later target)
  (base : P.models.Hom later.old earlier.old) (composes : P.models.thenDo base markedLeg.old = other.old)

private abbrev values := (attached.map base).value.thenMap earlier.name.value
private abbrev earlierProjection := later.project.thenMap (arity.change base)

include composes in
private theorem lifted_base {d : Nat} (point : later.total.At d) :
    (arity.change markedLeg.old).apply ((earlierProjection (arity := arity) base).apply point) =
      target.project.apply (other.value.apply point) :=
  (congrArg (fun map => map.apply (later.project.apply point)) (arity.change_comp base markedLeg.old).symm).trans
    ((congrArg (fun arrow => (arity.change arrow).apply (later.project.apply point)) composes).trans
      (other.display.value.over point).symm)

private def matching : Map later.total (matchingTarget markedLeg.display) where
  apply point := ⟨(other.value.apply point, (earlierProjection (arity := arity) base).apply point),
    lifted_base markedLeg other base composes point⟩
  natural point sub := Subtype.ext (Prod.ext (other.value.natural point sub) ((earlierProjection (arity := arity) base).natural point sub))

include composes in
private theorem reads_left :
    (values (attached := attached) base).thenMap markedLeg.value = later.name.value.thenMap other.value :=
  (congrArg ((attached.map base).value.thenMap) markedLeg.reads).trans
    ((congrArg (fun map => map.thenMap target.name.value) (attached.map_comp base markedLeg.old).symm).trans
      ((congrArg (fun arrow => (attached.map arrow).value.thenMap target.name.value) composes).trans other.reads.symm))

private theorem reads_projection :
    (values (attached := attached) base).thenMap earlier.project =
      later.name.value.thenMap (earlierProjection (arity := arity) base) :=
  Map.equal_of_apply_eq fun point =>
    (earlier.name.over ((attached.map base).value.apply point)).trans
      (((attached.map base).over point).trans (congrArg (arity.change base).apply (later.name.over point)).symm)

private theorem matching_seed :
    (values (attached := attached) base).thenMap (matchingMap markedLeg.display) =
      later.name.value.thenMap (matching markedLeg other base composes) :=
  Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext
    (congrArg (fun map => map.apply point) (reads_left markedLeg other base composes))
    (congrArg (fun map => map.apply point) (reads_projection (attached := attached) base)))

include composes in
/-- If the new apex name lifts against the original relative Kan
    maps, factor its left leg through the prescribed marked leg by
    an actual strict name-preserving arrow. -/
theorem factor_marked_left (nameLifts : Lifts later.name.value) (marked : Marked attached markedLeg) :
    ∃ through : Arrow later earlier, through.old = base ∧ through.thenDo markedLeg = other := by
  obtain ⟨lifted, names, found⟩ := nameLifts (matchingMap markedLeg.display)
    (Classical.choice marked.2).kan (values (attached := attached) base) (matching markedLeg other base composes)
    (matching_seed markedLeg other base composes)
  let through : Arrow later earlier := ⟨⟨base, ⟨lifted, fun point =>
    congrArg (fun map => (map.apply point).val.2) found⟩⟩, names⟩
  refine ⟨through, rfl, Arrow.ext composes (Map.equal_of_apply_eq fun point => ?_)⟩
  exact congrArg (fun map => (map.apply point).val.1) found

end Factor

section Right

variable {source target : Model attached} (first next : Arrow source target)
  (base : P.models.Hom source.old target.old) (firstOld : first.old = base) (nextOld : next.old = base)

private abbrev ends (side : Bool) := if side then next.value else first.value
private abbrev projection := source.project.thenMap (arity.change base)
private abbrev requested := (attached.map base).value.thenMap target.name.value

include firstOld nextOld in
private theorem fits (side : Bool) :
    (ends first next side).thenMap target.project = projection (arity := arity) (source := source) base := by
  cases side with
  | false => exact (Map.equal_of_apply_eq first.display.value.over).trans (congrArg (fun f => source.project.thenMap (arity.change f)) firstOld)
  | true => exact (Map.equal_of_apply_eq next.display.value.over).trans (congrArg (fun f => source.project.thenMap (arity.change f)) nextOld)

include firstOld nextOld in
private theorem same_name (side : Bool) :
    source.name.value.thenMap (ends first next side) = requested (attached := attached) (target := target) base := by
  cases side with
  | false => exact first.reads.trans (congrArg (fun f => (attached.map f).value.thenMap target.name.value) firstOld)
  | true => exact next.reads.trans (congrArg (fun f => (attached.map f).value.thenMap target.name.value) nextOld)

private abbrev goal := pathRequest target.project (constantLine (projection (arity := arity) (source := source) base))
  (ends first next) (fits first next base firstOld nextOld)

private abbrev still := (requested (attached := attached) (target := target) base).thenMap (constant target.total)

private theorem seed_reads :
    (still (attached := attached) (target := target) base).thenMap (relativeEndsMap target.project) =
      source.name.value.thenMap (goal first next base firstOld nextOld) := by
  apply Map.equal_of_apply_eq
  intro d point
  apply RelativeEnds.ext target.project
  · let member := (requested (attached := attached) (target := target) base).apply point
    exact (target.project.natural member CubeSub.weaken).symm.trans
      (congrArg (fun param => (arity.space target.old).restrict param CubeSub.weaken)
        ((target.name.over ((attached.map base).value.apply point)).trans
          (((attached.map base).over point).trans (congrArg (arity.change base).apply (source.name.over point)).symm)))
  · funext side
    exact (restrict_weaken_close target.total ((requested (attached := attached) (target := target) base).apply point) side).trans
      (congrArg (fun map => map.apply point) (same_name first next base firstOld nextOld side)).symm

include firstOld nextOld in
/-- A lifting name forces two strict maps to have a relative homotopy
    with the whole name stationary, as soon as their earlier arrows
    agree. It suffices to lift the constant name against the path
    comparison with both endpoints imposed. -/
theorem stationary (nameLifts : Lifts source.name.value) :
    ∃ line : RelativeMapHomotopy (projection (arity := arity) (source := source) base) target.project,
      FixesAttachment attached target base line ∧ (line.atEnd false).value = first.value ∧ (line.atEnd true).value = next.value := by
  obtain ⟨chosen, onName, over⟩ := nameLifts (relativeEndsMap target.project)
    (relativeEndsKan target.project target.family.kan) (still (attached := attached) (target := target) base)
    (goal first next base firstOld nextOld) (seed_reads first next base firstOld nextOld)
  let line : RelativeMapHomotopy (projection (arity := arity) (source := source) base) target.project :=
    ⟨chosen.apply, fun point => congrArg (fun map => (map.apply point).named) over, chosen.natural⟩
  refine ⟨line, fun point => congrArg (fun map => map.apply point) onName, ?_, ?_⟩
  · exact Map.equal_of_apply_eq fun point => congrArg (fun map => (map.apply point).point false) over
  · exact Map.equal_of_apply_eq fun point => congrArg (fun map => (map.apply point).point true) over

end Right

section Anchoring

variable {S : SortCategory.{v,w}} (present : Functor S (category attached)) (strict : StrictLift present)
  (weak : ∀ {X Y : S.Obj}, S.Hom X Y → Prop)
  (agrees : ∀ {X Y : S.Obj} (f : S.Hom X Y), Marked attached (present.map f) ↔ weak f)
  {X Y pathY : S.Obj} (pathChart : present.obj pathY =
    SignatureNativeSmallAttachmentPointwisePath.model attached (present.obj Y))
  (new old : Cocycle weak X Y)
  (base : P.models.Hom (present.obj new.apex).old (present.obj old.apex).old)

include strict agrees pathChart in
/-- A normalized roof whose actual name lifts through Kan maps has the
    same selected fraction as its original selected roof. Both earlier
    triangle equations are part of the data. -/
theorem selected_anchor
    (leftOld : P.models.thenDo base (present.map old.left).old = (present.map new.left).old)
    (rightOld : P.models.thenDo base (present.map old.right).old = (present.map new.right).old)
    (lifts : Lifts (present.obj new.apex).name.value) :
    Localization.fraction weak new = Localization.fraction weak old := by
  obtain ⟨raw, exactBase, exactLeft⟩ :=
    factor_marked_left (present.map old.left) (present.map new.left) base leftOld lifts ((agrees old.left).mpr old.cover)
  let compare := strict.lift raw
  have readCompare : present.map compare = raw := strict.reads raw
  have throughLeft : present.map (S.thenDo compare old.left) = present.map new.left :=
    (present.map_comp compare old.left).trans
      ((congrArg (fun g => g.thenDo (present.map old.left)) readCompare).trans exactLeft)
  have left : S.thenDo compare old.left = new.left :=
    (strict.recovers _).symm.trans ((congrArg strict.lift throughLeft).trans (strict.recovers _))
  let before := present.map new.right
  let after := present.map (S.thenDo compare old.right)
  have baseEq : after.old = before.old :=
    (congrArg Arrow.old (present.map_comp compare old.right)).trans
      ((congrArg (fun g : P.models.Hom (present.obj new.apex).old (present.obj old.apex).old =>
        P.models.thenDo g (present.map old.right).old) (congrArg Arrow.old readCompare)).trans
        ((congrArg (fun earlier => P.models.thenDo earlier (present.map old.right).old) exactBase).trans rightOld))
  obtain ⟨line, fixed, lower, upper⟩ := stationary before after before.old rfl baseEq lifts
  exact SignatureNativeSmallAttachmentSelectedPath.fraction_equal present strict weak agrees pathChart compare left
    before.old line fixed rfl baseEq lower.symm upper.symm

end Anchoring

end
end NatCubical.Glue.Sections.SignatureNativeSmallAttachmentNameLifting
