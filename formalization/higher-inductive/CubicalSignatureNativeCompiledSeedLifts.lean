import CubicalSignatureNativeCompiledDependentLifts

namespace NatCubical.Glue.Sections.SignatureNativeCompiledSeedLifts

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixGuardedEndpoints (Rule)
open SignatureNativePrefixRecursiveCellTower (Algebra Signature StageMap)
open SignatureNativePrefixRecursiveCellTower.Ordinal.FromStage (history)
open SignatureNativeCompiledAttachmentTower (FirstStageChart rawSeed rawCell rawAttached rawInclusion rawBoundary)
open SignatureNativeCompiledAttachmentTower.FirstStageChart (AttachmentCube AttachmentCubes)
open SignatureNativeCompiledDependentLifts
  (AttachmentLifts Lifts attachmentPost liftIso restriction_seed)
open SignatureNativePrefixRelativeMapSpaces (Space)
open SignatureNativeRecursiveAlgebraMapSpaces (Arrow StrictMaps post)
open SignatureNativeGuardRelativeAlgebraMaps (GuardedAction pre)
open SignatureNativeGuardedAlgebraCotensor (algebra)
open SignatureNativeRawCotensor (name read_name)
open SignatureNativeEnrichedRelativeAlgebra (readStage)
open SignatureNativePrefixCellAttachmentCubes (relativeIso CubeBoundary)
open SignatureNativeGuardedCellCorners (onePoint)
open PrincipalMatching (SortCategory OrdinalShape)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {D : Shape P} {entry : Endpoint D} {motion : Motions entry} {rule : Rule entry motion} {X : C.Obj}
  {theory : Signature (D.space X)}
  (chart : FirstStageChart rule X theory) (action : GuardedAction theory) (target : Algebra theory)

abbrev OriginalSeedMaps := Space (rawSeed (entry := entry) X).project target.carrier.project

private theorem fits :
    (rawBoundary rule X).val.thenMap (rawSeed (entry := entry) X).project =
      (rawInclusion rule X).val.thenMap (rawCell rule X).project :=
  (rawBoundary rule X).property.trans (rawInclusion rule X).property.symm

private abbrev split := relativeIso (rawInclusion rule X).val (rawBoundary rule X).val
  (rawSeed (entry := entry) X).project (rawCell rule X).project (fits (rule := rule) (X := X)) target.carrier.project

/-- Both original legs are determined by the seed map: the cell
    equation determines the new leg, so pushout uniqueness applies. -/
theorem attachment_ext {d : Nat} {first next : (AttachmentCubes chart action target).At d}
    (same : first.before = next.before) : first = next := by
  apply AttachmentCube.ext same
  let reads := split (rule := rule) (X := X) target
  have both : reads.forward.apply first.after = reads.forward.apply next.after :=
    CubeBoundary.ext (rawInclusion rule X).val (rawBoundary rule X).val
      (first.seed.trans (same.trans next.seed.symm))
      (first.cell.trans ((congrArg _ same).trans next.cell.symm))
  exact (reads.backward_forward first.after).symm.trans
    ((congrArg reads.backward.apply both).trans (reads.backward_forward next.after))

/-- Evaluate the actual first stage against the cotensored target and
    read that partial map on the original compiled attachment. -/
def nameAttachment {d : Nat} (seed : (OriginalSeedMaps (entry := entry) (X := X) target).At d) :
    (AttachmentCubes chart action target).At d :=
  (chart.stageCubeIso action target).forward.apply
    (readStage action chart.stage target (StageMap.firstMap (algebra action target d) (name d target.carrier seed)))

theorem nameAttachment_seed {d : Nat} (seed : (OriginalSeedMaps (entry := entry) (X := X) target).At d) :
    (nameAttachment chart action target seed).before = seed :=
  read_name d target.carrier seed

/-- Any original seed cube supplies the full compatible compiled
    attachment cube, in every exterior rank. -/
def attachmentSeedIso :
    Iso (AttachmentCubes chart action target) (OriginalSeedMaps (entry := entry) (X := X) target) where
  forward := ⟨AttachmentCube.before, fun _ _ => rfl⟩
  backward := ⟨nameAttachment chart action target, fun seed sub => by
    apply attachment_ext chart action target
    exact (congrArg (fun cube => (OriginalSeedMaps (entry := entry) (X := X) target).restrict cube sub)
      (nameAttachment_seed chart action target seed)).trans
        (nameAttachment_seed chart action target _).symm⟩
  backward_forward cube := attachment_ext chart action target (nameAttachment_seed chart action target cube.before)
  forward_backward := nameAttachment_seed chart action target

section Lifts

variable {total base : Algebra theory} (projection : Arrow total base)
  {O : OrdinalShape.{u}} {start : O.Index} (least : ∀ i, O.atOrBefore start i)
  (complete : (history (O := O) theory chart.stage start).Complete)
  {K : Context.{u}} (request : Map K (StrictMaps action.input complete.algebra base))

abbrev SeedLifts :=
  (post projection.val : Map (OriginalSeedMaps (entry := entry) (X := X) total)
    (OriginalSeedMaps (entry := entry) (X := X) base)).pullback
    ((request.thenMap (chart.completionIso action base least complete).forward).thenMap
      (attachmentSeedIso chart action base).forward)

private def restrictSeed : Map (AttachmentLifts chart action least complete projection request)
    (SeedLifts chart action projection least complete request) where
  apply point := ⟨(point.val.1, point.val.2.before), congrArg AttachmentCube.before point.property⟩
  natural _ _ := rfl

private def extendSeed : Map (SeedLifts chart action projection least complete request)
    (AttachmentLifts chart action least complete projection request) where
  apply point :=
    let named := nameAttachment chart action total point.val.2
    ⟨(point.val.1, named), attachment_ext chart action base
      ((congrArg (post projection.val).apply (nameAttachment_seed chart action total point.val.2)).trans point.property)⟩
  natural point sub := Subtype.ext (Prod.ext rfl
    ((attachmentSeedIso chart action total).backward.natural point.val.2 sub))

private def seedIso : Iso (AttachmentLifts chart action least complete projection request)
    (SeedLifts chart action projection least complete request) :=
  ⟨restrictSeed chart action projection least complete request, extendSeed chart action projection least complete request,
    fun point => Subtype.ext (Prod.ext rfl ((attachmentSeedIso chart action total).backward_forward point.val.2)),
    fun point => Subtype.ext (Prod.ext rfl ((attachmentSeedIso chart action total).forward_backward point.val.2))⟩

def attachmentLift : Map (SeedLifts chart action projection least complete request)
    (AttachmentLifts chart action least complete projection request) :=
  (seedIso chart action projection least complete request).backward

/-- An exact dependent lift of the old seed determines a unique whole
    strict lift of the completed compiled algebra over the requested
    family. Identity requests yield strict dependent sections. -/
def dependentSeedIso : Iso (Lifts chart action complete projection request)
    (SeedLifts chart action projection least complete request) :=
  let first := liftIso chart action least complete projection request
  let second := seedIso chart action projection least complete request
  ⟨first.forward.thenMap second.forward, second.backward.thenMap first.backward,
    fun point => (congrArg first.backward.apply (second.backward_forward (first.forward.apply point))).trans
      (first.backward_forward point),
    fun point => (congrArg second.forward.apply (first.forward_backward (second.backward.apply point))).trans
      (second.forward_backward point)⟩

theorem dependentSeedIso_reads {d : Nat} (lift : (Lifts chart action complete projection request).At d) :
    ((dependentSeedIso chart action projection least complete request).forward.apply lift).val.2 =
      (pre (chart.seedUnit least complete)).apply lift.val.2.val :=
  restriction_seed chart action least complete total lift.val.2

theorem dependentSeedIso_name {d : Nat} (lift : (SeedLifts chart action projection least complete request).At d) :
    (dependentSeedIso chart action projection least complete request).backward.apply lift =
      (liftIso chart action least complete projection request).backward.apply
        ((attachmentLift chart action projection least complete request).apply lift) := rfl

end Lifts

section Sections

variable {O : OrdinalShape.{u}} {start : O.Index} (least : ∀ i, O.atOrBefore start i)
  (complete : (history (O := O) theory chart.stage start).Complete)
  {total : Algebra theory} (projection : Arrow total complete.algebra)

def identityRequest : Map onePoint.{u+1} (StrictMaps action.input complete.algebra complete.algebra) where
  apply {d} _ := SignatureNativeRecursiveAlgebraMapSpaces.identity action.input complete.algebra d
  natural _ _ := rfl

/-- Dependent sections over the identity of the original completed
    algebra are exactly lifts of its original seed unit. -/
def sectionIso :
    Iso (Lifts chart action complete projection (identityRequest chart action complete))
      (SeedLifts chart action projection least complete (identityRequest chart action complete)) :=
  dependentSeedIso chart action projection least complete (identityRequest chart action complete)

end Sections
end
end NatCubical.Glue.Sections.SignatureNativeCompiledSeedLifts
