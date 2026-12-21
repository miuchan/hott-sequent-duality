import CubicalSignatureNativePrefixOrdinalCellAcyclic
import CubicalSignatureNativePrefixOrdinalCellEvaluation

namespace NatCubical.Glue.Sections.SignatureNativePrefixRecursiveCellTower.Ordinal.FromStage

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower.Directed
open PrincipalMatching (OrdinalShape)
open SignatureNativePrefixRecursiveCellAcyclic (WeakClass)

universe u

noncomputable section

variable {A : Context.{u}} {theory : Signature A} {O : OrdinalShape.{u}}
  {base : Stage theory} {weak : WeakClass.{u}}

/-- Test just the attaching maps of the actual predecessor histories
    of this ordinal tower. -/
def AttachmentWeak (weak : WeakClass.{u}) (base : Stage theory) (O : OrdinalShape.{u}) : Prop :=
  ∀ cut : O.Index, ∀ available : Nonempty {a : O.Index // O.before a cut},
    weak (strictPredecessors (O := O) theory base cut available).attach.inclusion.val

private theorem arrow_weak_of_rename {S X Y : Stage theory} (same : X = Y)
    {old : StageArrow S X} {next : StageArrow S Y} (renamed : HEq old next)
    (tested : weak next.before.val ∧ weak next.after.val) :
    weak old.before.val ∧ weak old.after.val := by
  cases same
  cases renamed
  exact tested

/-- Weakness of the actual cellular inclusions propagates through every
    cut, using directed unions for the old carrier. -/
theorem weak_cut_of_attachment (laws : WeakLaws weak) (startWeak : weak base.inclusion.val)
    (attachWeak : AttachmentWeak weak base O) (cut : O.Index) : WeakCut weak base cut := by
  induction cut using O.wellFounded.induction with
  | h cut previous =>
    have arrows : ∀ {a}, (step : O.atOrBefore a cut) →
        weak (advance (O := O) theory base step).before.val ∧
        weak (advance (O := O) theory base step).after.val := by
      intro a step
      rcases step with same | earlier
      · subst a
        have identity : advance (O := O) theory base (Or.inl (rfl : cut = cut)) =
            StageArrow.id (stage (O := O) theory base cut) :=
          (history (O := O) theory base cut).advance_id cut
        rw [identity]
        exact ⟨laws.identity _, laws.identity _⟩
      · let available : Nonempty {a : O.Index // O.before a cut} := ⟨⟨a, earlier⟩⟩
        let past := strictPredecessors (O := O) theory base cut available
        let tested : WeakStages weak past :=
          ⟨fun point => (previous point.val point.property).inclusion,
            fun {_ b} leg => (previous b.val b.property).before leg,
            fun {_ b} leg => (previous b.val b.property).after leg⟩
        let point : {a : O.Index // O.before a cut} := ⟨a, earlier⟩
        exact arrow_weak_of_rename (stage_from_predecessors (O := O) theory base cut available)
          (advance_from_predecessor (O := O) theory base available point)
          ⟨include_before_weak laws past tested point,
            laws.compose _ _ (afterLeg_weak laws past tested point) (attachWeak cut available)⟩
    refine ⟨?_, fun step => (arrows step).1, fun step => (arrows step).2⟩
    by_cases available : Nonempty {a : O.Index // O.before a cut}
    · exact (stage_from_predecessors (O := O) theory base cut available).symm ▸ attachWeak cut available
    · exact (first_stage (O := O) theory base (cut := cut) available).symm ▸ startWeak

/-- The original retained maps into the directed carrier colimit are
    weak under the same attachment test. -/
theorem retained_weak_of_attachment (laws : WeakLaws weak) (startWeak : weak base.inclusion.val)
    (attachWeak : AttachmentWeak weak base O) (seed a : O.Index) :
    weak ((history (O := O) theory base seed).retained.leg a).val :=
  retained_weak laws (history (O := O) theory base seed)
    ⟨fun point => (weak_cut_of_attachment laws startWeak attachWeak point).inclusion,
      fun {_ b} step => (weak_cut_of_attachment laws startWeak attachWeak b).before step,
      fun {_ b} step => (weak_cut_of_attachment laws startWeak attachWeak b).after step⟩ a

end
end NatCubical.Glue.Sections.SignatureNativePrefixRecursiveCellTower.Ordinal.FromStage

namespace NatCubical.Glue.Sections.SignatureNativePrefixRecursiveCellTower.Ordinal

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower.Directed (WeakLaws)
open SignatureNativePrefixRecursiveCellAcyclic (WeakClass)
open PrincipalMatching (OrdinalShape)

universe u

variable {A : Context.{u}} {theory : Signature A} {O : OrdinalShape.{u}} {weak : WeakClass.{u}}

private theorem transported_id_weak (laws : WeakLaws weak) {old next : Object A} (same : old = next) :
    weak ((same ▸ Move.id old : Move old next).val) := by
  cases same
  exact laws.identity _

/-- The actual seed map of the completed ordinal algebra is weak if the
    first and predecessor-history attachments are weak. -/
theorem unit_weak_of_attachment (laws : WeakLaws weak) (initial : Object A) {seed : O.Index}
    (least : ∀ a, O.atOrBefore seed a)
    (startWeak : weak (first theory initial).inclusion.val)
    (attachWeak : FromStage.AttachmentWeak weak (first theory initial) O)
    (complete : (history (O := O) theory initial seed).Complete) :
    weak (unit least complete).val := by
  unfold unit
  refine laws.compose _ _ ?_ (FromStage.retained_weak_of_attachment laws startWeak attachWeak seed seed)
  unfold seedAt
  exact laws.compose _ _ (transported_id_weak laws _)
    ((FromStage.weak_cut_of_attachment laws startWeak attachWeak seed).before (least seed))

end NatCubical.Glue.Sections.SignatureNativePrefixRecursiveCellTower.Ordinal
