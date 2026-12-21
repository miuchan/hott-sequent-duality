import CubicalSignatureNativeGuardedPushoutContraction
import CubicalSignatureNativeGuardedAttachmentCandidates

namespace NatCubical.Glue.Sections.SignatureNativeGuardedMatchingContraction

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixGuardedEndpoints (Rule)
open SignatureNativeGuardedAttachmentCandidates (span spanMap attachment)
open SignatureNativePrefixCartesianAttachmentBaseChange (Span SpanMap pulled pullbackIso)
open SignatureNativePrefixGuardedCellAttachment (includeGuard guardValue fits)
open SignatureNativeGuardedCellModelsPullbacks (TotalPullback)
open SignatureNativeSmallAttachmentCandidateBaseChange (rawComparison)
open SignatureNativeGuardedPushoutContraction (contracted)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (ContractedFibres UniformFillers)
open CubicalMaps (Iso)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {D : Shape P.paths} {entry : Endpoint D} {motion : Motions entry}
  (rule : Rule entry motion) {X Y : P.models.Obj} (f : P.models.Hom X Y)

private abbrev old := span rule X
private abbrev next := span rule Y
private abbrev base := D.change f
private abbrev moved := pulled (base f) (next rule (Y := Y))
private abbrev move := spanMap rule f

/-- Retain the original result name in each of the three matching maps. -/
def relative : SpanMap (Map.identityMap (D.space X)) (old rule (X := X)) (moved rule f) where
  guard := TotalPullback.pair (old rule (X := X)).guardOver (move rule f).guard (move rule f).guard_over.symm
  seed := TotalPullback.pair (old rule (X := X)).seedOver (move rule f).seed (move rule f).seed_over.symm
  cell := TotalPullback.pair (old rule (X := X)).cellOver (move rule f).cell (move rule f).cell_over.symm
  includes := Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext
    (congrArg (fun map => map.apply point) (old rule (X := X)).agrees.symm)
    (congrArg (fun map => map.apply point) (move rule f).includes))
  boundary := Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext rfl
    (congrArg (fun map => map.apply point) (move rule f).boundary))
  seed_over := rfl
  cell_over := rfl

private theorem face_reflects {d : Nat} (oldCell : (rule.input.space X).At d)
    (nextGuard : (rule.guard.space Y).At d) (same : (rule.input.change f).apply oldCell = nextGuard.val) :
    (rule.originalArity.face X).Holds oldCell := by
  change ((rule.originalArity.face X).extent oldCell).holds CubeSub.identity
  rw [← rule.originalArity.face_change f oldCell]
  change ((rule.originalArity.face Y).extent ((rule.input.change f).apply oldCell)).holds _
  rw [same]
  exact nextGuard.property

private abbrev found {d : Nat} (point : (((moved rule f).includeGuard).pullback (relative rule f).cell).At d) :
    (rule.guard.space X).At d :=
  ⟨point.val.1, face_reflects rule f point.val.1 point.val.2.val.2
    (congrArg (fun value => value.val.2) point.property.symm)⟩

/-- An original guard is the exact inverse image of the target guard
    under the literal matching cell map, regardless of its fibres. -/
def guardSquare :
    TotalPullback (relative rule f).cell (moved rule f).includeGuard
      (old rule (X := X)).includeGuard (relative rule f).guard where
  square := (relative rule f).includes
  unpack := ⟨found rule f, fun _ _ => Subtype.ext rfl⟩
  unpack_left := rfl
  unpack_right := Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext
    ((congrArg (fun map => map.apply (found rule f point)) (fits rule X)).trans
      (congrArg (fun value => value.val.1) point.property.symm))
    (Subtype.ext (congrArg (fun value => value.val.2) point.property.symm)))
  unpack_pair _ := rfl

private def seedIso (seeds : TotalPullback (base f) (next rule (Y := Y)).seedOver
    (old rule (X := X)).seedOver (move rule f).seed) :
    Iso (old rule (X := X)).seed (moved rule f).seed where
  forward := (relative rule f).seed
  backward := seeds.unpack
  backward_forward := seeds.unpack_pair
  forward_backward point := Subtype.ext (Prod.ext
    (congrArg (fun map => map.apply point) seeds.unpack_left) (congrArg (fun map => map.apply point) seeds.unpack_right))

theorem rawComparison_reads :
    (relative rule f).map.thenMap (pullbackIso (base f) (next rule (Y := Y))).forward =
      rawComparison (attachment rule) f :=
  SignatureNativePrefixCellAttachment.ext (includeGuard rule X) (guardValue rule X) rfl rfl

private def castTarget {E F G : Context.{u}} (map : Map E F) (chart : Iso F G) (before : ContractedFibres map) :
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

/-- Cartesian seed plus uniformly lifting cells gives a split
    contraction of the actual raw matching map. The map may collapse
    distinct unguarded constructors in its fibres. -/
def rawContraction
    (seeds : TotalPullback (base f) (next rule (Y := Y)).seedOver (old rule (X := X)).seedOver (move rule f).seed)
    (cells : UniformFillers (over := (relative rule f).cell) Cofibrations.original) :
    ContractedFibres (rawComparison (attachment rule) f) :=
  rawComparison_reads rule f ▸ castTarget (relative rule f).map (pullbackIso (base f) (next rule (Y := Y)))
    (contracted (relative rule f) (seedIso rule f seeds) rfl (guardSquare rule f) cells.contractedFibres)

end
end NatCubical.Glue.Sections.SignatureNativeGuardedMatchingContraction
