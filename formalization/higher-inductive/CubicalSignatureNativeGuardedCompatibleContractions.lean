import CubicalSignatureNativeGuardedMatchingContraction

namespace NatCubical.Glue.Sections.SignatureNativeGuardedCompatibleContractions

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixCartesianAttachmentBaseChange (Span SpanMap)
open SignatureNativePrefixCellAttachment (seed cell descend glue)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (ContractedFibres)
open BrownMappingPaths (paths endpoint applyPaths constant)

universe u

noncomputable section

variable {A B : Context.{u}} {base : Map A B} {S : Span A} {T : Span B} (move : SpanMap base S T)

private def whole {U V : Context.{u}} {map : Map U V} (fibres : ContractedFibres map) : Map U (paths U) :=
  ⟨fibres.line, fibres.natural⟩

/-- Centres and full fibre paths agree on the original attaching maps.
    The two contractions may each have several members in a fibre. -/
structure Compatible where
  seed : ContractedFibres move.seed
  cell : ContractedFibres move.cell
  guard : ContractedFibres move.guard
  centre_seed : T.boundary.thenMap seed.centre = guard.centre.thenMap S.boundary
  centre_cell : T.includeGuard.thenMap cell.centre = guard.centre.thenMap S.includeGuard
  line_seed : S.boundary.thenMap (whole seed) = (whole guard).thenMap (applyPaths S.boundary)
  line_cell : S.includeGuard.thenMap (whole cell) = (whole guard).thenMap (applyPaths S.includeGuard)

variable (data : Compatible move)

private abbrev onOld := seed S.includeGuard S.boundary
private abbrev onNew := cell S.includeGuard S.boundary

def centre : Map T.attached S.attached :=
  descend T.includeGuard T.boundary (data.seed.centre.thenMap (onOld (S := S))) (data.cell.centre.thenMap (onNew (S := S)))
    ((congrArg (fun map => map.thenMap (onOld (S := S))) data.centre_seed).trans
      ((congrArg data.guard.centre.thenMap (glue S.includeGuard S.boundary)).trans
        (congrArg (fun map => map.thenMap (onNew (S := S))) data.centre_cell.symm)))

def line : Map S.attached (paths S.attached) :=
  descend S.includeGuard S.boundary ((whole data.seed).thenMap (applyPaths (onOld (S := S))))
    ((whole data.cell).thenMap (applyPaths (onNew (S := S))))
    ((congrArg (fun map => map.thenMap (applyPaths (onOld (S := S)))) data.line_seed).trans
      ((congrArg (whole data.guard).thenMap (congrArg applyPaths (glue S.includeGuard S.boundary))).trans
        (congrArg (fun map => map.thenMap (applyPaths (onNew (S := S)))) data.line_cell.symm)))

private theorem section_map : (centre move data).thenMap move.map = Map.identityMap T.attached := by
  apply SignatureNativePrefixCellAttachment.ext T.includeGuard T.boundary
  · exact Map.equal_of_apply_eq fun point =>
      congrArg (seed T.includeGuard T.boundary).apply (data.seed.sectionAt point)
  · exact Map.equal_of_apply_eq fun point =>
      congrArg (cell T.includeGuard T.boundary).apply (data.cell.sectionAt point)

private theorem line_over : (line move data).thenMap (applyPaths move.map) = move.map.thenMap (constant T.attached) := by
  apply SignatureNativePrefixCellAttachment.ext S.includeGuard S.boundary
  · exact Map.equal_of_apply_eq fun point =>
      (congrArg (seed T.includeGuard T.boundary).apply (data.seed.overLine point)).trans
        (((seed T.includeGuard T.boundary).natural (move.seed.apply point) CubeSub.weaken).symm)
  · exact Map.equal_of_apply_eq fun point =>
      (congrArg (cell T.includeGuard T.boundary).apply (data.cell.overLine point)).trans
        (((cell T.includeGuard T.boundary).natural (move.cell.apply point) CubeSub.weaken).symm)

private theorem line_lower : (line move data).thenMap (endpoint S.attached false) =
    move.map.thenMap (centre move data) := by
  apply SignatureNativePrefixCellAttachment.ext S.includeGuard S.boundary
  · exact Map.equal_of_apply_eq fun point => ((onOld (S := S)).natural (data.seed.line point) (CubeSub.close false)).trans
      (congrArg (onOld (S := S)).apply (data.seed.lower point))
  · exact Map.equal_of_apply_eq fun point => ((onNew (S := S)).natural (data.cell.line point) (CubeSub.close false)).trans
      (congrArg (onNew (S := S)).apply (data.cell.lower point))

private theorem line_upper : (line move data).thenMap (endpoint S.attached true) = Map.identityMap S.attached := by
  apply SignatureNativePrefixCellAttachment.ext S.includeGuard S.boundary
  · exact Map.equal_of_apply_eq fun point => ((onOld (S := S)).natural (data.seed.line point) (CubeSub.close true)).trans
      (congrArg (onOld (S := S)).apply (data.seed.upper point))
  · exact Map.equal_of_apply_eq fun point => ((onNew (S := S)).natural (data.cell.line point) (CubeSub.close true)).trans
      (congrArg (onNew (S := S)).apply (data.cell.upper point))

/-- The original quotient pushout inherits a strict section and a
    natural contraction in each fibre of its actual comparison map. -/
def contracted : ContractedFibres move.map where
  centre := centre move data
  sectionAt point := congrArg (fun map => map.apply point) (section_map move data)
  line := (line move data).apply
  overLine point := congrArg (fun map => map.apply point) (line_over move data)
  lower point := congrArg (fun map => map.apply point) (line_lower move data)
  upper point := congrArg (fun map => map.apply point) (line_upper move data)
  natural := (line move data).natural

section Chart

open CubicalMaps (Iso)

/-- Read the same contracted comparison after an exact target chart. -/
def readTarget {E F G : Context.{u}} (map : Map E F) (chart : Iso F G) (before : ContractedFibres map) :
    ContractedFibres (map.thenMap chart.forward) where
  centre := chart.backward.thenMap before.centre
  sectionAt point := (congrArg chart.forward.apply (before.sectionAt (chart.backward.apply point))).trans
    (chart.forward_backward point)
  line := before.line
  overLine point := (congrArg chart.forward.apply (before.overLine point)).trans
    (chart.forward.natural (map.apply point) CubeSub.weaken).symm
  lower point := (before.lower point).trans
    (congrArg before.centre.apply (chart.backward_forward (map.apply point))).symm
  upper := before.upper
  natural := before.natural

end Chart
end
end NatCubical.Glue.Sections.SignatureNativeGuardedCompatibleContractions
