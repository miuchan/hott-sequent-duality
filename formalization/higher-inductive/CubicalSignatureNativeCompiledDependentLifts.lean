import CubicalSignatureNativeCompiledAttachmentTower
import CubicalSignatureNativeCompiledGuardedAttachments

namespace NatCubical.Glue.Sections.SignatureNativeCompiledDependentLifts

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixGuardedEndpoints (Rule)
open SignatureNativePrefixRecursiveCellTower (Algebra Signature Move)
open SignatureNativePrefixRecursiveCellTower.Ordinal.FromStage (history)
open SignatureNativePrefixRecursiveCellTower.Ordinal.FromStage.Relative (baseMap)
open SignatureNativeCompiledAttachmentTower
  (FirstStageChart rawSeed rawCell rawAttached rawInclusion rawBoundary seedLeg cellLeg)
open SignatureNativeCompiledAttachmentTower.FirstStageChart (AttachmentCube AttachmentCubes cellEvaluation)
open SignatureNativePrefixRelativeMapSpaces (Space)
open SignatureNativeRecursiveAlgebraMapSpaces
  (Arrow StrictMaps post composeCube constantCube compose nameConstant compose_restrict)
open SignatureNativeGuardRelativeAlgebraMaps (GuardedAction pre)
open SignatureNativeGuardedAlgebraCotensor (nameStrict)
open SignatureNativeRawCotensor (name read read_then read_name)
open PrincipalMatching (SortCategory OrdinalShape)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u x y v

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {D : Shape P} {entry : Endpoint D} {motion : Motions entry} {rule : Rule entry motion} {X : C.Obj}
  {theory : Signature (D.space X)}
  (chart : FirstStageChart rule X theory) (action : GuardedAction theory)

section OriginalOperations

variable {source total base : Algebra theory} (projection : Arrow total base)

/-- An actual strict projection acts on whole strict maps without
    changing their common generalized parameter. -/
def strictPost : Map (StrictMaps action.input source total) (StrictMaps action.input source base) where
  apply {d} cube := compose action.input cube (nameConstant action.input total base d projection)
  natural cube sub := compose_restrict action.input cube (nameConstant action.input total base _ projection) sub

theorem strictPost_reads {d : Nat} (cube : (StrictMaps action.input source total).At d) :
    ((strictPost action projection).apply cube).val = (post projection.val).apply cube.val := rfl

theorem evaluation_post {d : Nat} (cube : (Space (rawSeed (entry := entry) X).project total.carrier.project).At d) :
    (post projection.val).apply ((cellEvaluation chart action total).apply cube) =
      (cellEvaluation chart action base).apply ((post projection.val).apply cube) := by
  have reads : (post projection.val).apply cube = composeCube cube (constantCube d projection.val) := rfl
  change (post projection.val).apply ((pre chart.cellMove).apply
      ((post total.operation).apply (action.input.apply.apply cube))) =
    (pre chart.cellMove).apply ((post base.operation).apply
      (action.input.apply.apply ((post projection.val).apply cube)))
  rw [reads, action.input.compose, action.input.constant]
  apply Subtype.ext
  apply Map.equal_of_apply_eq
  intro e point
  let received := (action.input.apply.apply cube).val.apply (chart.cellMove.val.apply point.1, point.2)
  exact congrArg (fun map => map.apply received) projection.property

/-- Postcomposition transports the original whole seed and attached
    cell equations by the actual target operation law. -/
def attachmentPost : Map (AttachmentCubes chart action total) (AttachmentCubes chart action base) where
  apply cube :=
    ⟨(post projection.val).apply cube.before, (post projection.val).apply cube.after,
      congrArg (post projection.val).apply cube.seed,
      (congrArg (post projection.val).apply cube.cell).trans (evaluation_post chart action projection cube.before)⟩
  natural _ _ := AttachmentCube.ext rfl rfl

theorem computes_guard {d : Nat} (cube : (AttachmentCubes chart action total).At d) :
    (pre (rawInclusion rule X)).apply ((cellEvaluation chart action total).apply cube.before) =
      (pre (rawBoundary rule X)).apply cube.before := by
  have glues : (rawInclusion rule X).thenDo (cellLeg rule X) =
      (rawBoundary rule X).thenDo (seedLeg rule X) :=
    Subtype.ext (SignatureNativePrefixCellAttachment.glue (rawInclusion rule X).val (rawBoundary rule X).val).symm
  exact (congrArg (pre (rawInclusion rule X)).apply cube.cell.symm).trans
    ((congrArg (fun move => (pre move).apply cube.after) glues).trans
      (congrArg (pre (rawBoundary rule X)).apply cube.seed))

/-- Any original face read by the actual compiled attachment gives the
    same whole equation after extending to the indicated algebra. -/
theorem computes_face {S : Context.{u}} (intoCell : Map S (rawCell rule X).total)
    (prescribed : Map S (rawSeed (entry := entry) X).total)
    (face : intoCell.thenMap (cellLeg rule X).val = prescribed.thenMap (seedLeg rule X).val)
    {d : Nat} (cube : (AttachmentCubes chart action total).At d) :
    (SignatureNativePrefixRelativeMapSpaces.parameterInclusion intoCell d).thenMap
        ((cellEvaluation chart action total).apply cube.before).val =
      (SignatureNativePrefixRelativeMapSpaces.parameterInclusion prescribed d).thenMap cube.before.val := by
  exact (congrArg (fun (map : (Space (rawCell rule X).project total.carrier.project).At d) =>
    (SignatureNativePrefixRelativeMapSpaces.parameterInclusion intoCell d).thenMap map.val) cube.cell.symm).trans
    ((congrArg (fun leg => (SignatureNativePrefixRelativeMapSpaces.parameterInclusion leg d).thenMap cube.after.val)
      face).trans
      (congrArg (fun (map : (Space (rawSeed (entry := entry) X).project total.carrier.project).At d) =>
        (SignatureNativePrefixRelativeMapSpaces.parameterInclusion prescribed d).thenMap map.val)
        cube.seed))

end OriginalOperations

section Completion

variable {O : OrdinalShape.{u}} {start : O.Index} (least : ∀ i, O.atOrBefore start i)
  (complete : (history (O := O) theory chart.stage start).Complete)

variable (target : Algebra theory)

theorem restriction_seed {d : Nat} (cube : (StrictMaps action.input complete.algebra target).At d) :
    ((chart.completionIso action target least complete).forward.apply cube).before =
      (pre (chart.seedUnit least complete)).apply cube.val := by
  let unit := (baseMap least complete).before
  change read d target.carrier (unit.thenDo (nameStrict action target d complete.algebra cube).val) =
    (pre unit).apply cube.val
  exact (read_then d target.carrier unit _).trans
    (congrArg (pre unit).apply (read_name d target.carrier cube.val))

theorem restriction_attachment {d : Nat} (cube : (StrictMaps action.input complete.algebra target).At d) :
    ((chart.completionIso action target least complete).forward.apply cube).after =
      (pre (chart.attachmentUnit least complete)).apply cube.val := by
  let unit := (baseMap least complete).after
  change (pre chart.enter).apply (read d target.carrier (unit.thenDo (nameStrict action target d complete.algebra cube).val)) =
    (pre (chart.enter.thenDo unit)).apply cube.val
  exact congrArg (pre chart.enter).apply ((read_then d target.carrier unit _).trans
    (congrArg (pre unit).apply (read_name d target.carrier cube.val)))

variable {total base : Algebra theory} (projection : Arrow total base)

/-- The whole strict mapping comparison commutes with an actual
    dependent algebra's strict projection. -/
theorem comparison_natural :
    (strictPost (source := complete.algebra) action projection).thenMap
        (chart.completionIso action base least complete).forward =
      (chart.completionIso action total least complete).forward.thenMap (attachmentPost chart action projection) := by
  apply Map.equal_of_apply_eq
  intro d cube
  apply AttachmentCube.ext
  · exact (restriction_seed chart action least complete base ((strictPost action projection).apply cube)).trans
      (congrArg (post projection.val).apply (restriction_seed chart action least complete total cube)).symm
  · exact (restriction_attachment chart action least complete base ((strictPost action projection).apply cube)).trans
      (congrArg (post projection.val).apply (restriction_attachment chart action least complete total cube)).symm

variable {K : Context.{u}} (requested : Map K (StrictMaps action.input complete.algebra base))

/-- The whole strict extensions into the total algebra that project
    to a prescribed family of base algebra maps. -/
abbrev Lifts := (strictPost (source := complete.algebra) action projection).pullback requested

/-- The corresponding lifts of the original compiled attachment,
    carrying both the seed and the entire original cell equation. -/
abbrev AttachmentLifts := (attachmentPost chart action projection).pullback
  (requested.thenMap (chart.completionIso action base least complete).forward)

private def forward : Map (Lifts chart action complete projection requested)
    (AttachmentLifts chart action least complete projection requested) where
  apply point :=
    let totalRead := (chart.completionIso action total least complete).forward
    let baseRead := (chart.completionIso action base least complete).forward
    ⟨(point.val.1, totalRead.apply point.val.2),
      (congrArg (fun map => map.apply point.val.2) (comparison_natural chart action least complete projection)).symm.trans
        (congrArg baseRead.apply point.property)⟩
  natural point sub := Subtype.ext (Prod.ext rfl
    ((chart.completionIso action total least complete).forward.natural point.val.2 sub))

private def backward : Map (AttachmentLifts chart action least complete projection requested)
    (Lifts chart action complete projection requested) where
  apply point := by
    let totalIso := chart.completionIso action total least complete
    let baseIso := chart.completionIso action base least complete
    let lifted := totalIso.backward.apply point.val.2
    have reads : baseIso.forward.apply ((strictPost action projection).apply lifted) =
        baseIso.forward.apply (requested.apply point.val.1) :=
      (congrArg (fun map => map.apply lifted) (comparison_natural chart action least complete projection)).trans
        ((congrArg (attachmentPost chart action projection).apply (totalIso.forward_backward point.val.2)).trans
          point.property)
    exact ⟨(point.val.1, lifted), (baseIso.backward_forward _).symm.trans
      ((congrArg baseIso.backward.apply reads).trans (baseIso.backward_forward _))⟩
  natural point sub := by
    let readBack := (chart.completionIso action total least complete).backward
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change (StrictMaps action.input complete.algebra total).restrict (readBack.apply point.val.2) sub =
        readBack.apply ((AttachmentCubes chart action total).restrict point.val.2 sub)
      exact readBack.natural point.val.2 sub

/-- Dependent strict maps of the actual completed compiled algebra
    are equivalent, over every parameter, to dependent lifts of its
    original attachment. This compares whole maps rather than vertices. -/
def liftIso : Iso (Lifts chart action complete projection requested)
    (AttachmentLifts chart action least complete projection requested) where
  forward := forward chart action least complete projection requested
  backward := backward chart action least complete projection requested
  backward_forward point := Subtype.ext (Prod.ext rfl
    ((chart.completionIso action total least complete).backward_forward point.val.2))
  forward_backward point := Subtype.ext (Prod.ext rfl
    ((chart.completionIso action total least complete).forward_backward point.val.2))

theorem liftIso_parameter {d : Nat} (point : (Lifts chart action complete projection requested).At d) :
    ((liftIso chart action least complete projection requested).forward.apply point).val.1 = point.val.1 := rfl

theorem liftIso_attachment {d : Nat}
    (lift : (AttachmentLifts chart action least complete projection requested).At d) :
    (pre (chart.attachmentUnit least complete)).apply
        ((liftIso chart action least complete projection requested).backward.apply lift).val.2.val = lift.val.2.after :=
  (restriction_attachment chart action least complete total _).symm.trans
    (congrArg AttachmentCube.after ((chart.completionIso action total least complete).forward_backward lift.val.2))

theorem liftIso_seed {d : Nat}
    (lift : (AttachmentLifts chart action least complete projection requested).At d) :
    (pre (chart.seedUnit least complete)).apply
        ((liftIso chart action least complete projection requested).backward.apply lift).val.2.val = lift.val.2.before :=
  (restriction_seed chart action least complete total _).symm.trans
    (congrArg AttachmentCube.before ((chart.completionIso action total least complete).forward_backward lift.val.2))

theorem liftIso_cell {d : Nat}
    (lift : (AttachmentLifts chart action least complete projection requested).At d) :
    (pre (cellLeg rule X)).apply ((pre (chart.attachmentUnit least complete)).apply
        ((liftIso chart action least complete projection requested).backward.apply lift).val.2.val) =
      (cellEvaluation chart action total).apply lift.val.2.before :=
  (congrArg (pre (cellLeg rule X)).apply (liftIso_attachment chart action least complete projection requested lift)).trans
    lift.val.2.cell

end Completion

section CheckedFaces

open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixCheckedEndpointBoundaries (Target)
open SignatureNativePrefixResolutionDescent (Guard enter)
open SignatureNativeCompiledBoundaryComparison (Presentation)
open SignatureNativeCompiledGuardedAttachments (compiled_face_cell)
open SignatureNativePrefixRelativeMapSpaces (parameterInclusion)

variable {B₀ : Context.{u}} {prior : Prefix B₀} {shape : Shape prior.paths}
  {output : Endpoint shape} {paths : Motions output}
  {host : Host.{u}} {scope : Scope.{u}} {site : Site prior.paths scope} {declared : RawTerm}
  {checked : Target output host site declared} {full : Guard scope.base} {I : Type v}
  (presentation : Presentation (motion := paths) checked full I) (X : prior.models.Obj)
  {signature : Signature (shape.space X)}
  (first : FirstStageChart presentation.rule X signature) (acts : GuardedAction signature)
  {total base : Algebra signature} (over : Arrow total base)
  {O : OrdinalShape.{u}} {start : O.Index} (least : ∀ i, O.atOrBefore start i)
  (completed : (history (O := O) signature first.stage start).Complete)
  {K : Context.{u}} (request : Map K (StrictMaps acts.input completed.algebra base))

/-- The strict lifted map out of the completed tower reads each
    independently checked native face through the lifted old seed,
    on the entire generalized face probe and its exterior parameter. -/
theorem lift_reads_checked_face (i : I) {d : Nat}
    (lift : (AttachmentLifts first acts least completed over request).At d) :
    (parameterInclusion (((enter site.parameter presentation.cover i).map X).thenMap
        (rawInclusion presentation.rule X).val) d).thenMap
      ((pre (cellLeg presentation.rule X)).apply ((pre (first.attachmentUnit least completed)).apply
        ((liftIso first acts least completed over request).backward.apply lift).val.2.val)).val =
      (parameterInclusion ((presentation.clauses i).read.native.map X) d).thenMap lift.val.2.before.val := by
  let originalFace := ((enter site.parameter presentation.cover i).map X).thenMap
    (rawInclusion presentation.rule X).val
  have computes := computes_face first acts originalFace ((presentation.clauses i).read.native.map X)
    (compiled_face_cell presentation X i) lift.val.2
  exact (congrArg (fun (cube : (Space (rawCell presentation.rule X).project total.carrier.project).At d) =>
    (parameterInclusion originalFace d).thenMap cube.val) (liftIso_cell first acts least completed over request lift)).trans computes

end CheckedFaces
end
end NatCubical.Glue.Sections.SignatureNativeCompiledDependentLifts
