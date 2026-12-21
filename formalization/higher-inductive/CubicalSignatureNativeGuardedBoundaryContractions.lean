import CubicalSignatureNativeGuardedCompatibleContractions
import CubicalSignatureNativeGuardedCellFilling

namespace NatCubical.Glue.Sections.SignatureNativeGuardedBoundaryContractions

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixCartesianAttachmentBaseChange (Span SpanMap)
open SignatureNativeGuardedCellModelsPullbacks (TotalPullback)
open SignatureNativeGuardedCompatibleContractions (Compatible)
open SignatureNativeGuardedCellFilling (faceContext inclusion pathRequest extend extend_over extend_on_face
  extendPath extendPath_over extendPath_on_face)
open ConstructorIdentityIntegration (NamedLine)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (ContractedFibres UniformFillers)
open BrownMappingPaths (paths applyPaths constant endpoint)
open BrownMappingPathFibration (relativeEnds relativeEndsMap RelativeEnds)
open CubicalMaps (Iso)

universe u

noncomputable section

variable {A B : Context.{u}} {base : Map A B} {S : Span A} {T : Span B} (move : SpanMap base S T)

/-- The attaching domain is the actual truth locus of a chosen
    original cofibrant face on the cell. -/
structure FaceChart {A : Context.{u}} (span : Span A) where
  face : CofibrantParameterFace Cofibrations.original span.cell
  chart : Iso span.guard (faceContext face)
  reads : chart.forward.thenMap (inclusion face) = span.includeGuard

namespace FaceChart

variable {A : Context.{u}} {span : Span A} (chart : FaceChart span)

theorem backward_reads : chart.chart.backward.thenMap span.includeGuard = inclusion chart.face :=
  (congrArg chart.chart.backward.thenMap chart.reads.symm).trans
    (Map.equal_of_apply_eq fun point => congrArg (inclusion chart.face).apply (chart.chart.forward_backward point))

end FaceChart

/-- The boundary square can transport the seed's contraction exactly
    onto the guard. Cell uniformity then extends that prescribed choice. -/
structure Setup where
  seed : ContractedFibres move.seed
  cell : UniformFillers (over := move.cell) Cofibrations.original
  boundary : TotalPullback move.seed T.boundary S.boundary move.guard
  sourceFace : FaceChart S
  targetFace : FaceChart T

namespace Setup
variable {move} (data : Setup move)

private def guardCentre : Map T.guard S.guard :=
  data.boundary.lift (T.boundary.thenMap data.seed.centre) (Map.identityMap T.guard)
    (Map.equal_of_apply_eq fun point => data.seed.sectionAt (T.boundary.apply point))

private theorem guardCentre_seed : data.guardCentre.thenMap S.boundary = T.boundary.thenMap data.seed.centre :=
  data.boundary.lift_left _ _ _

private theorem guardCentre_guard : data.guardCentre.thenMap move.guard = Map.identityMap T.guard :=
  data.boundary.lift_right _ _ _

private def guardRequest : Map S.guard (paths (T.boundary.pullback move.seed)) where
  apply point := ⟨(data.seed.line (S.boundary.apply point),
    T.guard.restrict (move.guard.apply point) CubeSub.weaken),
    (T.boundary.natural (move.guard.apply point) CubeSub.weaken).symm.trans
      ((congrArg (fun value => T.seed.restrict value CubeSub.weaken)
        (congrArg (fun map => map.apply point) move.boundary).symm).trans
          (data.seed.overLine (S.boundary.apply point)).symm)⟩
  natural point sub := Subtype.ext (Prod.ext
    ((data.seed.natural (S.boundary.apply point) sub).trans
      (congrArg data.seed.line (S.boundary.natural point sub)))
    ((restrict_weaken_lift T.guard _ sub).trans
      (congrArg (fun value => T.guard.restrict value CubeSub.weaken) (move.guard.natural point sub))))

private def guardLine : Map S.guard (paths S.guard) :=
  data.guardRequest.thenMap (applyPaths data.boundary.unpack)

private theorem guardLine_seed : data.guardLine.thenMap (applyPaths S.boundary) = S.boundary.thenMap ⟨data.seed.line, data.seed.natural⟩ :=
  Map.equal_of_apply_eq fun point =>
    congrArg (fun map => map.apply (data.guardRequest.apply point)) data.boundary.unpack_left

private theorem guardLine_guard : data.guardLine.thenMap (applyPaths move.guard) = move.guard.thenMap (constant T.guard) :=
  Map.equal_of_apply_eq fun point =>
    congrArg (fun map => map.apply (data.guardRequest.apply point)) data.boundary.unpack_right

private theorem guardLine_end {d : Nat} (point : S.guard.At d) (side : Bool) :
    S.guard.restrict (data.guardLine.apply point) (CubeSub.close side) =
      if side then point else data.guardCentre.apply (move.guard.apply point) := by
  apply data.boundary.ext_at
  · have same := (S.boundary.natural (data.guardLine.apply point) (CubeSub.close side)).symm.trans
      (congrArg (fun value => S.seed.restrict value (CubeSub.close side))
        (congrArg (fun map => map.apply point) data.guardLine_seed))
    cases side
    · exact same.trans ((data.seed.lower (S.boundary.apply point)).trans
        ((congrArg data.seed.centre.apply (congrArg (fun map => map.apply point) move.boundary)).trans
          (congrArg (fun map => map.apply (move.guard.apply point)) data.guardCentre_seed).symm))
    · exact same.trans (data.seed.upper (S.boundary.apply point))
  · have same := (move.guard.natural (data.guardLine.apply point) (CubeSub.close side)).symm.trans
      ((congrArg (fun value => T.guard.restrict value (CubeSub.close side))
        (congrArg (fun map => map.apply point) data.guardLine_guard)).trans
          (restrict_weaken_close T.guard (move.guard.apply point) side))
    cases side
    · exact same.trans (congrArg (fun map => map.apply (move.guard.apply point)) data.guardCentre_guard).symm
    · exact same

private def guardContract : ContractedFibres move.guard where
  centre := data.guardCentre
  sectionAt point := congrArg (fun map => map.apply point) data.guardCentre_guard
  line := data.guardLine.apply
  overLine point := congrArg (fun map => map.apply point) data.guardLine_guard
  lower point := data.guardLine_end point false
  upper point := data.guardLine_end point true
  natural := data.guardLine.natural

private abbrev targetBoundary := (data.targetFace.chart.backward.thenMap data.guardCentre).thenMap S.includeGuard

private theorem centre_agrees : data.targetBoundary.thenMap move.cell = inclusion data.targetFace.face :=
  (congrArg (data.targetFace.chart.backward.thenMap data.guardCentre).thenMap move.includes).trans
    ((congrArg (fun map => (data.targetFace.chart.backward.thenMap map).thenMap T.includeGuard) data.guardCentre_guard).trans
      data.targetFace.backward_reads)

private def cellCentre : Map T.cell S.cell :=
  extend data.targetFace.face data.cell (Map.identityMap _) data.targetBoundary data.centre_agrees

private theorem cellCentre_over : data.cellCentre.thenMap move.cell = Map.identityMap T.cell :=
  extend_over data.targetFace.face data.cell (Map.identityMap _) data.targetBoundary data.centre_agrees

private theorem cellCentre_guard : T.includeGuard.thenMap data.cellCentre = data.guardCentre.thenMap S.includeGuard := by
  have read : data.targetFace.chart.forward.thenMap data.targetBoundary = data.guardCentre.thenMap S.includeGuard :=
    Map.equal_of_apply_eq fun point =>
      congrArg (fun value => S.includeGuard.apply (data.guardCentre.apply value)) (data.targetFace.chart.backward_forward point)
  exact (congrArg (fun map => map.thenMap data.cellCentre) data.targetFace.reads.symm).trans
    ((congrArg data.targetFace.chart.forward.thenMap
      (extend_on_face data.targetFace.face data.cell (Map.identityMap _) data.targetBoundary data.centre_agrees)).trans read)

private def baseLine (move : SpanMap base S T) : NamedLine S.cell T.cell where
  value point := T.cell.restrict (move.cell.apply point) CubeSub.weaken
  natural := (move.cell.thenMap (constant T.cell)).natural
  endpoint _ := move.cell
  end_at point side := restrict_weaken_close T.cell (move.cell.apply point) side

private def ends (side : Bool) : Map S.cell S.cell :=
  if side then Map.identityMap _ else move.cell.thenMap data.cellCentre

private theorem ends_over (side : Bool) : (data.ends side).thenMap move.cell = (baseLine move).endpoint side := by
  cases side
  · exact congrArg move.cell.thenMap data.cellCentre_over
  · rfl

private abbrev wall := (data.sourceFace.chart.backward.thenMap data.guardLine).thenMap (applyPaths S.includeGuard)

private theorem line_agrees :
    data.wall.thenMap (relativeEndsMap move.cell) = (inclusion data.sourceFace.face).thenMap
      (pathRequest move.cell (baseLine move) data.ends data.ends_over) := by
  apply Map.equal_of_apply_eq
  intro d point
  let guard := data.sourceFace.chart.backward.apply point
  have includes : S.includeGuard.apply guard = point.val :=
    congrArg (fun map => map.apply point) data.sourceFace.backward_reads
  have through {e : Nat} (g : S.guard.At e) : move.cell.apply (S.includeGuard.apply g) =
      T.includeGuard.apply (move.guard.apply g) :=
    congrArg (fun map => map.apply g) move.includes
  apply RelativeEnds.ext
  · exact (through (data.guardLine.apply guard)).trans
      ((congrArg T.includeGuard.apply (data.guardContract.overLine guard)).trans
        (((T.includeGuard.natural (move.guard.apply guard) CubeSub.weaken).symm).trans
          (congrArg (fun name => T.cell.restrict name CubeSub.weaken)
            ((through guard).symm.trans (congrArg move.cell.apply includes)))))
  · funext side
    have same := ((S.includeGuard.natural (data.guardLine.apply guard) (CubeSub.close side))).trans
      (congrArg S.includeGuard.apply (data.guardLine_end guard side))
    cases side
    · exact same.trans
        ((congrArg (fun map => map.apply (move.guard.apply guard)) data.cellCentre_guard).symm.trans
          (congrArg data.cellCentre.apply ((through guard).symm.trans (congrArg move.cell.apply includes))))
    · exact same.trans includes

private def cellLine : Map S.cell (paths S.cell) :=
  extendPath move.cell (baseLine move) data.ends data.ends_over data.sourceFace.face data.cell data.wall data.line_agrees

private theorem cellLine_project : data.cellLine.thenMap (relativeEndsMap move.cell) =
    pathRequest move.cell (baseLine move) data.ends data.ends_over :=
  extendPath_over move.cell (baseLine move) data.ends data.ends_over data.sourceFace.face data.cell data.wall data.line_agrees

private theorem cellLine_guard : S.includeGuard.thenMap data.cellLine = data.guardLine.thenMap (applyPaths S.includeGuard) := by
  have read : data.sourceFace.chart.forward.thenMap data.wall = data.guardLine.thenMap (applyPaths S.includeGuard) :=
    Map.equal_of_apply_eq fun point =>
      congrArg (fun value => S.includeGuard.apply (data.guardLine.apply value)) (data.sourceFace.chart.backward_forward point)
  exact (congrArg (fun map => map.thenMap data.cellLine) data.sourceFace.reads.symm).trans
    ((congrArg data.sourceFace.chart.forward.thenMap
      (extendPath_on_face move.cell (baseLine move) data.ends data.ends_over data.sourceFace.face data.cell data.wall data.line_agrees)).trans read)

private def cellContract : ContractedFibres move.cell where
  centre := data.cellCentre
  sectionAt point := congrArg (fun map => map.apply point) data.cellCentre_over
  line := data.cellLine.apply
  overLine point := congrArg (fun map => (map.apply point).named) data.cellLine_project
  lower point := congrArg (fun map => (map.apply point).point false) data.cellLine_project
  upper point := congrArg (fun map => (map.apply point).point true) data.cellLine_project
  natural := data.cellLine.natural

/-- The same guarded boundary determines compatible centres and whole
    fibre paths whenever it is Cartesian into the old seed. -/
def compatible : Compatible move where
  seed := data.seed
  cell := data.cellContract
  guard := data.guardContract
  centre_seed := data.guardCentre_seed.symm
  centre_cell := data.cellCentre_guard
  line_seed := data.guardLine_seed.symm
  line_cell := data.cellLine_guard

end Setup
end
end NatCubical.Glue.Sections.SignatureNativeGuardedBoundaryContractions
