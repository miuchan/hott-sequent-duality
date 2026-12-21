import CubicalSignatureNativePrefixOrdinalRelativeFree

namespace NatCubical.Glue.Sections.SignatureNativeOrdinalCompletionComparison

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Stage StageMap Move Preserves Signature)
open SignatureNativePrefixRecursiveCellTower.Ordinal.FromStage (history)
open SignatureNativePrefixRecursiveCellTower.Ordinal.FromStage.Relative
  (baseMap extend extend_before extend_after extend_preserves extend_unique)
open PrincipalMatching (OrdinalShape)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u

noncomputable section

variable {A : Context.{u}} {theory : Signature A} (base : Stage theory)

/-- An ordinal completion together with its actual initial stage. -/
structure Completion where
  order : OrdinalShape.{u}
  start : order.Index
  least : ∀ i, order.atOrBefore start i
  final : (history (O := order) theory base start).Complete

namespace Completion

variable {base} (first next : Completion base)

abbrev algebra (completion : Completion base) := completion.final.algebra

abbrev original (completion : Completion base) : StageMap theory base completion.algebra :=
  baseMap completion.least completion.final

/-- Exact transport through the relative universal mapping property. -/
def compare : Move first.algebra.carrier next.algebra.carrier :=
  extend first.least first.final next.original

theorem compare_preserves : Preserves theory first.algebra next.algebra (first.compare next) :=
  extend_preserves first.least first.final next.original

theorem compare_before : first.original.before.val.thenMap (first.compare next).val = next.original.before.val :=
  extend_before first.least first.final next.original

theorem compare_after : first.original.after.val.thenMap (first.compare next).val = next.original.after.val :=
  extend_after first.least first.final next.original

theorem compare_id : first.compare first = Move.id first.algebra.carrier :=
  (extend_unique first.least first.final first.original (Move.id first.algebra.carrier)
    (Preserves.identity first.algebra) rfl).symm

theorem compare_comp (last : Completion base) :
    (first.compare next).thenDo (next.compare last) = first.compare last :=
  extend_unique first.least first.final last.original _
    (Preserves.thenDo (first.compare_preserves next) (next.compare_preserves last))
    ((congrArg (fun map => map.thenMap (next.compare last).val) (first.compare_after next)).trans
      (next.compare_after last))

/-- Any two choices of ordinal and completion give canonically
    isomorphic algebras under the entire original stage. -/
def iso : Iso first.algebra.carrier.total next.algebra.carrier.total where
  forward := (first.compare next).val
  backward := (next.compare first).val
  backward_forward point := congrArg (fun move => move.val.apply point)
    ((first.compare_comp next first).trans first.compare_id)
  forward_backward point := congrArg (fun move => move.val.apply point)
    ((next.compare_comp first next).trans next.compare_id)

end Completion
end
end NatCubical.Glue.Sections.SignatureNativeOrdinalCompletionComparison
