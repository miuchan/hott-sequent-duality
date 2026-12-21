import CubicalSignatureNativePrefixCartesianAttachmentBaseChange
import CubicalSignatureBrownDenominatorComparison

namespace NatCubical.Glue.Sections.SignatureNativeGuardedPushoutContraction

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixCartesianAttachmentBaseChange (Span SpanMap)
open SignatureNativeGuardedCellModelsPullbacks (TotalPullback)
open SignatureNativePrefixCellAttachment (seed cell descend glue)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (ContractedFibres)
open BrownMappingPaths (paths applyPaths endpoint constant constant_endpoint)
open CubicalMaps (Iso)

universe u

noncomputable section

variable {A B : Context.{u}} {base : Map A B} {S T : Span.{u} A}
  (move : SpanMap (Map.identityMap A) S T)
  (seedChart : Iso S.seed T.seed) (seedReads : seedChart.forward = move.seed)
  (guardSquare : TotalPullback move.cell T.includeGuard S.includeGuard move.guard)
  (contract : ContractedFibres move.cell)

include seedReads in
private theorem seed_injective {d : Nat} {first next : S.seed.At d}
    (same : move.seed.apply first = move.seed.apply next) : first = next :=
  (seedChart.backward_forward first).symm.trans
    ((congrArg seedChart.backward.apply
      ((congrArg (fun map => map.apply first) seedReads).trans
        (same.trans (congrArg (fun map => map.apply next) seedReads).symm))).trans
      (seedChart.backward_forward next))

include seedReads in
private theorem seed_section : seedChart.backward.thenMap move.seed = Map.identityMap T.seed :=
  (congrArg seedChart.backward.thenMap seedReads.symm).trans
    (Map.equal_of_apply_eq seedChart.forward_backward)

private theorem cell_section : contract.centre.thenMap move.cell = Map.identityMap T.cell :=
  Map.equal_of_apply_eq contract.sectionAt

private def guardCentre : Map T.guard S.guard :=
  guardSquare.lift (T.includeGuard.thenMap contract.centre) (Map.identityMap T.guard)
    (congrArg T.includeGuard.thenMap (cell_section move contract))

private theorem guardCentre_cell :
    (guardCentre move guardSquare contract).thenMap S.includeGuard = T.includeGuard.thenMap contract.centre :=
  guardSquare.lift_left _ _ _

private theorem guardCentre_guard :
    (guardCentre move guardSquare contract).thenMap move.guard = Map.identityMap T.guard :=
  guardSquare.lift_right _ _ _

include seedReads in
private theorem guardCentre_seed :
    T.boundary.thenMap seedChart.backward = (guardCentre move guardSquare contract).thenMap S.boundary := by
  apply Map.equal_of_apply_eq
  intro d point
  apply seed_injective move seedChart seedReads
  exact (congrArg (fun map => map.apply (T.boundary.apply point)) (seed_section move seedChart seedReads)).trans
    ((congrArg (fun map => map.apply ((guardCentre move guardSquare contract).apply point)) move.boundary).trans
      (congrArg T.boundary.apply (congrArg (fun map => map.apply point) (guardCentre_guard move guardSquare contract)))).symm

/-- A split lift through the original guarded pushout, at each entire
    named cell, including where it is identified with the old seed. -/
def centre : Map T.attached S.attached :=
  descend T.includeGuard T.boundary
    (seedChart.backward.thenMap (seed S.includeGuard S.boundary))
    (contract.centre.thenMap (cell S.includeGuard S.boundary))
    ((congrArg (fun map => map.thenMap (seed S.includeGuard S.boundary))
        (guardCentre_seed move seedChart seedReads guardSquare contract)).trans
      ((congrArg (guardCentre move guardSquare contract).thenMap (glue S.includeGuard S.boundary)).trans
        (congrArg (fun map => map.thenMap (cell S.includeGuard S.boundary))
          (guardCentre_cell move guardSquare contract))))

theorem section_map : (centre move seedChart seedReads guardSquare contract).thenMap move.map = Map.identityMap T.attached := by
  apply SignatureNativePrefixCellAttachment.ext T.includeGuard T.boundary
  · exact congrArg (fun map => map.thenMap (seed T.includeGuard T.boundary)) (seed_section move seedChart seedReads)
  · exact congrArg (fun map => map.thenMap (cell T.includeGuard T.boundary)) (cell_section move contract)

private def cellLine : Map S.cell (paths S.cell) := ⟨contract.line, contract.natural⟩

private def guardRequest : Map S.guard (paths (T.includeGuard.pullback move.cell)) where
  apply point := ⟨(contract.line (S.includeGuard.apply point), T.guard.restrict (move.guard.apply point) CubeSub.weaken),
    (T.includeGuard.natural (move.guard.apply point) CubeSub.weaken).symm.trans
      ((congrArg (fun name => T.cell.restrict name CubeSub.weaken)
        (congrArg (fun map => map.apply point) move.includes).symm).trans
          (contract.overLine (S.includeGuard.apply point)).symm)⟩
  natural point sub := Subtype.ext (Prod.ext
    ((contract.natural (S.includeGuard.apply point) sub).trans
      (congrArg contract.line (S.includeGuard.natural point sub)))
    ((restrict_weaken_lift T.guard _ sub).trans
      (congrArg (fun name => T.guard.restrict name CubeSub.weaken) (move.guard.natural point sub))))

private def guardLine : Map S.guard (paths S.guard) :=
  (guardRequest move contract).thenMap (applyPaths guardSquare.unpack)

private theorem guardLine_cell : (guardLine move guardSquare contract).thenMap (applyPaths S.includeGuard) =
    S.includeGuard.thenMap (cellLine move contract) :=
  Map.equal_of_apply_eq fun point =>
    congrArg (fun map => map.apply ((guardRequest move contract).apply point)) guardSquare.unpack_left

private theorem guardLine_guard : (guardLine move guardSquare contract).thenMap (applyPaths move.guard) =
    move.guard.thenMap (constant T.guard) :=
  Map.equal_of_apply_eq fun point =>
    congrArg (fun map => map.apply ((guardRequest move contract).apply point)) guardSquare.unpack_right

include seedReads in
private theorem guardLine_seed :
    (guardLine move guardSquare contract).thenMap (applyPaths S.boundary) = S.boundary.thenMap (constant S.seed) := by
  apply Map.equal_of_apply_eq
  intro d point
  apply seed_injective move seedChart seedReads
  exact (congrArg (fun map => map.apply ((guardLine move guardSquare contract).apply point)) move.boundary).trans
    ((congrArg T.boundary.apply (congrArg (fun map => map.apply point) (guardLine_guard move guardSquare contract))).trans
      ((T.boundary.natural (move.guard.apply point) CubeSub.weaken).symm.trans
        ((congrArg (fun value => T.seed.restrict value CubeSub.weaken) (congrArg (fun map => map.apply point) move.boundary).symm).trans
          (move.seed.natural (S.boundary.apply point) CubeSub.weaken))))

private theorem constant_natural {E F : Context.{u}} (f : Map E F) :
    (constant E).thenMap (applyPaths f) = f.thenMap (constant F) :=
  Map.equal_of_apply_eq fun point => (f.natural point CubeSub.weaken).symm

private theorem endpoint_natural {E F : Context.{u}} (f : Map E F) (side : Bool) :
    (applyPaths f).thenMap (endpoint F side) = (endpoint E side).thenMap f :=
  Map.equal_of_apply_eq fun point => f.natural point (CubeSub.close side)

/-- A contraction along the cell map is stationary on the old seed
    and remains in the same original raw attachment fibre. -/
def line : Map S.attached (paths S.attached) :=
  descend S.includeGuard S.boundary
    ((seed S.includeGuard S.boundary).thenMap (constant S.attached))
    ((cellLine move contract).thenMap (applyPaths (cell S.includeGuard S.boundary)))
    (by
      rw [← constant_natural (seed S.includeGuard S.boundary)]
      exact (congrArg (fun map => map.thenMap (applyPaths (seed S.includeGuard S.boundary)))
          (guardLine_seed move seedChart seedReads guardSquare contract).symm).trans
        ((congrArg (guardLine move guardSquare contract).thenMap (congrArg applyPaths
          (glue S.includeGuard S.boundary))).trans
            (congrArg (fun map => map.thenMap (applyPaths (cell S.includeGuard S.boundary)))
              (guardLine_cell move guardSquare contract))))

theorem line_over :
    (line move seedChart seedReads guardSquare contract).thenMap (applyPaths move.map) =
      move.map.thenMap (constant T.attached) := by
  apply SignatureNativePrefixCellAttachment.ext S.includeGuard S.boundary
  · exact Map.equal_of_apply_eq fun point => (move.map.natural ((seed S.includeGuard S.boundary).apply point)
      CubeSub.weaken).symm
  · apply Map.equal_of_apply_eq
    intro d point
    change (cell T.includeGuard T.boundary).apply (move.cell.apply (contract.line point)) =
      T.attached.restrict ((cell T.includeGuard T.boundary).apply (move.cell.apply point)) CubeSub.weaken
    exact (congrArg (cell T.includeGuard T.boundary).apply (contract.overLine point)).trans
      (((cell T.includeGuard T.boundary).natural (move.cell.apply point) CubeSub.weaken).symm)

private theorem line_lower :
    (line move seedChart seedReads guardSquare contract).thenMap (endpoint S.attached false) =
      move.map.thenMap (centre move seedChart seedReads guardSquare contract) := by
  apply SignatureNativePrefixCellAttachment.ext S.includeGuard S.boundary
  · apply Map.equal_of_apply_eq
    intro d point
    let seedPoint := (seed S.includeGuard S.boundary).apply point
    change S.attached.restrict (S.attached.restrict seedPoint CubeSub.weaken) (CubeSub.close false) =
      (seed S.includeGuard S.boundary).apply (seedChart.backward.apply (move.seed.apply point))
    exact (restrict_weaken_close S.attached seedPoint false).trans
      (congrArg (seed S.includeGuard S.boundary).apply
        ((congrArg seedChart.backward.apply (congrArg (fun map => map.apply point) seedReads)).symm.trans
          (seedChart.backward_forward point)).symm)
  · apply Map.equal_of_apply_eq
    intro d point
    change S.attached.restrict ((cell S.includeGuard S.boundary).apply (contract.line point)) (CubeSub.close false) =
      (cell S.includeGuard S.boundary).apply (contract.centre.apply (move.cell.apply point))
    exact (((cell S.includeGuard S.boundary).natural (contract.line point) (CubeSub.close false))).trans
      (congrArg (cell S.includeGuard S.boundary).apply (contract.lower point))

private theorem line_upper :
    (line move seedChart seedReads guardSquare contract).thenMap (endpoint S.attached true) = Map.identityMap S.attached := by
  apply SignatureNativePrefixCellAttachment.ext S.includeGuard S.boundary
  · exact Map.equal_of_apply_eq fun point =>
      restrict_weaken_close S.attached ((seed S.includeGuard S.boundary).apply point) true
  · apply Map.equal_of_apply_eq
    intro d point
    change S.attached.restrict ((cell S.includeGuard S.boundary).apply (contract.line point)) (CubeSub.close true) =
      (cell S.includeGuard S.boundary).apply point
    exact ((cell S.includeGuard S.boundary).natural (contract.line point) (CubeSub.close true)).trans
      (congrArg (cell S.includeGuard S.boundary).apply (contract.upper point))

/-- The quotient attachment contracts fibrewise when its old seed
    is unchanged up to its exact chart and the cell comparison contracts
    while reflecting the original attaching guard. -/
def contracted : ContractedFibres move.map where
  centre := centre move seedChart seedReads guardSquare contract
  sectionAt point := congrArg (fun map => map.apply point) (section_map move seedChart seedReads guardSquare contract)
  line := (line move seedChart seedReads guardSquare contract).apply
  overLine point := congrArg (fun map => map.apply point) (line_over move seedChart seedReads guardSquare contract)
  lower point := congrArg (fun map => map.apply point) (line_lower move seedChart seedReads guardSquare contract)
  upper point := congrArg (fun map => map.apply point) (line_upper move seedChart seedReads guardSquare contract)
  natural := (line move seedChart seedReads guardSquare contract).natural

end
end NatCubical.Glue.Sections.SignatureNativeGuardedPushoutContraction
