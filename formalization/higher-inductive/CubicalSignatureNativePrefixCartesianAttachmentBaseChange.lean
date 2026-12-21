import CubicalSignatureNativePrefixCellAttachmentBaseChange
import CubicalSignatureNativeGuardedCellModelsPullbacks

namespace NatCubical.Glue.Sections.SignatureNativePrefixCartesianAttachmentBaseChange

open SignatureIdentityCompiler (Context)
open SignatureNativeGuardedCellModelsPullbacks (TotalPullback)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u
noncomputable section

/-- The three original presheaves of a guarded attachment in a result slice. -/
structure Span (A : Context.{u}) where
  guard : Context.{u}
  seed : Context.{u}
  cell : Context.{u}
  includeGuard : Map guard cell
  boundary : Map guard seed
  seedOver : Map seed A
  cellOver : Map cell A
  agrees : boundary.thenMap seedOver = includeGuard.thenMap cellOver

namespace Span

open SignatureNativePrefixCellAttachment (pushout over)

variable {A : Context.{u}}

abbrev guardOver (span : Span A) := span.boundary.thenMap span.seedOver
abbrev attached (span : Span A) := pushout span.includeGuard span.boundary
abbrev project (span : Span A) := over span.includeGuard span.boundary span.seedOver span.cellOver span.agrees

end Span

/-- Maps of the original seed, cell and guard over one change of result base. -/
structure SpanMap {A B : Context.{u}} (base : Map A B) (source : Span A) (target : Span B) where
  guard : Map source.guard target.guard
  seed : Map source.seed target.seed
  cell : Map source.cell target.cell
  includes : source.includeGuard.thenMap cell = guard.thenMap target.includeGuard
  boundary : source.boundary.thenMap seed = guard.thenMap target.boundary
  seed_over : seed.thenMap target.seedOver = source.seedOver.thenMap base
  cell_over : cell.thenMap target.cellOver = source.cellOver.thenMap base

namespace SpanMap

open SignatureNativePrefixCellAttachment (descend ext glue)

variable {A B : Context.{u}} {base : Map A B} {source : Span A} {target : Span B} (move : SpanMap base source target)

theorem guard_over : move.guard.thenMap target.guardOver = source.guardOver.thenMap base :=
  (congrArg (fun map => map.thenMap target.seedOver) move.boundary.symm).trans
    (congrArg source.boundary.thenMap move.seed_over)

private abbrev onSeed := move.seed.thenMap (SignatureNativePrefixCellAttachment.seed target.includeGuard target.boundary)
private abbrev onCell := move.cell.thenMap (SignatureNativePrefixCellAttachment.cell target.includeGuard target.boundary)

private theorem agrees : source.boundary.thenMap move.onSeed = source.includeGuard.thenMap move.onCell :=
  (congrArg (fun map => map.thenMap (SignatureNativePrefixCellAttachment.seed target.includeGuard target.boundary))
    move.boundary).trans
    ((congrArg move.guard.thenMap (glue target.includeGuard target.boundary)).trans
      (congrArg (fun map => map.thenMap (SignatureNativePrefixCellAttachment.cell target.includeGuard target.boundary))
        move.includes.symm))

def map : Map source.attached target.attached :=
  descend source.includeGuard source.boundary move.onSeed move.onCell move.agrees

theorem reads_seed :
    (SignatureNativePrefixCellAttachment.seed source.includeGuard source.boundary).thenMap move.map = move.onSeed := rfl

theorem reads_cell :
    (SignatureNativePrefixCellAttachment.cell source.includeGuard source.boundary).thenMap move.map = move.onCell := rfl

theorem map_over : move.map.thenMap target.project = source.project.thenMap base :=
  ext source.includeGuard source.boundary move.seed_over move.cell_over

def identity (span : Span A) : SpanMap (Map.identityMap A) span span :=
  ⟨Map.identityMap _, Map.identityMap _, Map.identityMap _, rfl, rfl, rfl, rfl⟩

theorem identity_map (span : Span A) : (identity span).map = Map.identityMap span.attached :=
  ext span.includeGuard span.boundary rfl rfl

def thenMap {C : Context.{u}} {nextBase : Map B C} {last : Span C} (next : SpanMap nextBase target last) :
    SpanMap (base.thenMap nextBase) source last where
  guard := move.guard.thenMap next.guard
  seed := move.seed.thenMap next.seed
  cell := move.cell.thenMap next.cell
  includes := (congrArg (fun map => map.thenMap next.cell) move.includes).trans
    (congrArg move.guard.thenMap next.includes)
  boundary := (congrArg (fun map => map.thenMap next.seed) move.boundary).trans
    (congrArg move.guard.thenMap next.boundary)
  seed_over := (congrArg move.seed.thenMap next.seed_over).trans
    (congrArg (fun map => map.thenMap nextBase) move.seed_over)
  cell_over := (congrArg move.cell.thenMap next.cell_over).trans
    (congrArg (fun map => map.thenMap nextBase) move.cell_over)

theorem composition_map {C : Context.{u}} {nextBase : Map B C} {last : Span C} (next : SpanMap nextBase target last) :
    (move.thenMap next).map = move.map.thenMap next.map :=
  ext source.includeGuard source.boundary rfl rfl

end SpanMap

section Reindex

open SignatureNativePrefixCellAttachmentBaseChange
  (guardPull boundaryPull compare compare_seed compare_cell)

variable {A B : Context.{u}} (base : Map A B) (target : Span B)

/-- Pull back each entire guarded span in the original result slice. -/
def pulled : Span A where
  guard := target.guardOver.pullback base
  seed := target.seedOver.pullback base
  cell := target.cellOver.pullback base
  includeGuard := guardPull target.includeGuard target.boundary target.seedOver target.cellOver target.agrees base
  boundary := boundaryPull target.boundary target.seedOver base
  seedOver := target.seedOver.pullbackProjection base
  cellOver := target.cellOver.pullbackProjection base
  agrees := rfl

abbrev pullbackIso : Iso (pulled base target).attached (target.project.pullback base) :=
  compare target.includeGuard target.boundary target.seedOver target.cellOver target.agrees base

end Reindex

section Charts

variable {A B : Context.{u}} {base : Map A B} {source : Span A} {target : Span B}
  (move : SpanMap base source target)

private def squareIso {S T : Context.{u}} {overS : Map S A} {overT : Map T B} {forward : Map S T}
    (data : TotalPullback base overT overS forward) : Iso S (overT.pullback base) where
  forward := TotalPullback.pair overS forward data.square
  backward := data.unpack
  backward_forward := data.unpack_pair
  forward_backward point := Subtype.ext (Prod.ext
    (congrArg (fun map => map.apply point) data.unpack_left)
    (congrArg (fun map => map.apply point) data.unpack_right))

variable (seeds : TotalPullback base target.seedOver source.seedOver move.seed)
  (cells : TotalPullback base target.cellOver source.cellOver move.cell)
  (guards : TotalPullback base target.guardOver source.guardOver move.guard)

private def charts : SpanMap (Map.identityMap A) source (pulled base target) where
  guard := (squareIso guards).forward
  seed := (squareIso seeds).forward
  cell := (squareIso cells).forward
  includes := Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext
    (congrArg (fun map => map.apply point) source.agrees.symm)
    (congrArg (fun map => map.apply point) move.includes))
  boundary := Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext rfl
    (congrArg (fun map => map.apply point) move.boundary))
  seed_over := rfl
  cell_over := rfl

private theorem backwards_square {S T V W : Context.{u}} (first : Iso S T) (next : Iso V W)
    (l : Map S V) (r : Map T W) (commutes : l.thenMap next.forward = first.forward.thenMap r) :
    r.thenMap next.backward = first.backward.thenMap l := by
  apply Map.equal_of_apply_eq
  intro d point
  exact (congrArg (fun value => next.backward.apply (r.apply value)) (first.forward_backward point)).symm.trans
    ((congrArg (fun m => next.backward.apply (m.apply (first.backward.apply point))) commutes).symm.trans
      (next.backward_forward _))

private def inverseCharts : SpanMap (Map.identityMap A) (pulled base target) source where
  guard := (squareIso guards).backward
  seed := (squareIso seeds).backward
  cell := (squareIso cells).backward
  includes := backwards_square (squareIso guards) (squareIso cells)
    source.includeGuard (pulled base target).includeGuard (charts move seeds cells guards).includes
  boundary := backwards_square (squareIso guards) (squareIso seeds)
    source.boundary (pulled base target).boundary (charts move seeds cells guards).boundary
  seed_over := seeds.unpack_left
  cell_over := cells.unpack_left

private def chartAttachment : Iso source.attached (pulled base target).attached where
  forward := (charts move seeds cells guards).map
  backward := (inverseCharts move seeds cells guards).map
  backward_forward point := by
    induction point using Quot.ind with
    | mk item =>
      cases item with
      | inl old =>
        exact congrArg (SignatureNativePrefixCellAttachment.seed source.includeGuard source.boundary).apply
          ((squareIso seeds).backward_forward old)
      | inr new =>
        exact congrArg (SignatureNativePrefixCellAttachment.cell source.includeGuard source.boundary).apply
          ((squareIso cells).backward_forward new)
  forward_backward point := by
    induction point using Quot.ind with
    | mk item =>
      cases item with
      | inl old =>
        exact congrArg (SignatureNativePrefixCellAttachment.seed (pulled base target).includeGuard (pulled base target).boundary).apply
          ((squareIso seeds).forward_backward old)
      | inr new =>
        exact congrArg (SignatureNativePrefixCellAttachment.cell (pulled base target).includeGuard (pulled base target).boundary).apply
          ((squareIso cells).forward_backward new)

/-- Cartesian seed, cell and guard squares identify the entire named
    pushout with its actual pullback along the result-arity map. -/
def attachmentIso : Iso source.attached (target.project.pullback base) where
  forward := (chartAttachment move seeds cells guards).forward.thenMap (pullbackIso base target).forward
  backward := (pullbackIso base target).backward.thenMap (chartAttachment move seeds cells guards).backward
  backward_forward point :=
    (congrArg (chartAttachment move seeds cells guards).backward.apply ((pullbackIso base target).backward_forward _)).trans
      ((chartAttachment move seeds cells guards).backward_forward point)
  forward_backward point :=
    (congrArg (pullbackIso base target).forward.apply ((chartAttachment move seeds cells guards).forward_backward _)).trans
      ((pullbackIso base target).forward_backward point)

theorem attachmentIso_names :
    (attachmentIso move seeds cells guards).forward =
      TotalPullback.pair source.project move.map move.map_over.symm :=
  SignatureNativePrefixCellAttachment.ext source.includeGuard source.boundary rfl rfl

def attachmentCartesian : TotalPullback base target.project source.project move.map where
  square := move.map_over.symm
  unpack := (attachmentIso move seeds cells guards).backward
  unpack_left := Map.equal_of_apply_eq fun point =>
    (congrArg (fun map => ((map.apply ((attachmentIso move seeds cells guards).backward.apply point)).val.1))
      (attachmentIso_names move seeds cells guards).symm).trans
      (congrArg (fun cube => cube.val.1) ((attachmentIso move seeds cells guards).forward_backward point))
  unpack_right := Map.equal_of_apply_eq fun point =>
    (congrArg (fun map => ((map.apply ((attachmentIso move seeds cells guards).backward.apply point)).val.2))
      (attachmentIso_names move seeds cells guards).symm).trans
      (congrArg (fun cube => cube.val.2) ((attachmentIso move seeds cells guards).forward_backward point))
  unpack_pair point :=
    (congrArg (fun map => (attachmentIso move seeds cells guards).backward.apply (map.apply point))
      (attachmentIso_names move seeds cells guards).symm).trans
      ((attachmentIso move seeds cells guards).backward_forward point)

end Charts

end
end NatCubical.Glue.Sections.SignatureNativePrefixCartesianAttachmentBaseChange
