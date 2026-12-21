import CubicalSignatureNativePrefixDirectedCellAcyclic
import CubicalSignatureNativePrefixOrdinalCellAssembly

namespace NatCubical.Glue.Sections.SignatureNativePrefixRecursiveCellTower.Ordinal.FromStage

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower.Directed
open PrincipalMatching (OrdinalShape)
open SignatureNativePrefixRecursiveCellAcyclic (WeakClass)

universe u

noncomputable section

variable {A : Context.{u}} {theory : Signature A} {O : OrdinalShape.{u}}
  {base : Stage theory} {weak : WeakClass.{u}}

private theorem identity_advance (a : O.Index) :
    advance (O := O) theory base (Or.inl (rfl : a = a)) = StageArrow.id (stage (O := O) theory base a) :=
  (history (O := O) theory base a).advance_id a

private theorem weak_before_of_rename {S X Y : Stage theory} (same : X = Y)
    {f : StageArrow S X} {g : StageArrow S Y} (renamed : HEq f g) (given : weak g.before.val) :
    weak f.before.val := by
  cases same
  cases renamed
  exact given

private theorem weak_after_of_rename {S X Y : Stage theory} (same : X = Y)
    {f : StageArrow S X} {g : StageArrow S Y} (renamed : HEq f g) (given : weak g.after.val) :
    weak f.after.val := by
  cases same
  cases renamed
  exact given

/-- A cut retains a weak cellular inclusion and weak incoming maps
    on both the carrier before attachment and the carrier after it. -/
structure WeakCut (weak : WeakClass.{u}) (base : Stage theory) (cut : O.Index) : Prop where
  inclusion : weak (stage (O := O) theory base cut).inclusion.val
  before : ∀ {a}, (step : O.atOrBefore a cut) → weak (advance (O := O) theory base step).before.val
  after : ∀ {a}, (step : O.atOrBefore a cut) → weak (advance (O := O) theory base step).after.val

/-- The actual well-founded tower propagates a weak original attaching map,
    including at cuts where the evaluated arities are discontinuous. -/
theorem weak_cut (laws : WeakLaws weak)
    (stable : SignatureNativePrefixRecursiveCellAcyclic.Preserves theory weak)
    (startWeak : weak base.inclusion.val) (cut : O.Index) : WeakCut weak base cut := by
  induction cut using O.wellFounded.induction with
  | h cut previous =>
    by_cases inhabited : Nonempty {a : O.Index // O.before a cut}
    · let past := strictPredecessors (O := O) theory base cut inhabited
      let tested : WeakStages weak past := {
        includes a := (previous a.val a.property).inclusion
        before {_ b} step :=
          (previous b.val b.property).before step
        after {_ b} step :=
          (previous b.val b.property).after step }
      have renamed := stage_from_predecessors (O := O) theory base cut inhabited
      refine ⟨renamed.symm ▸ attach_weak laws past tested stable, ?_, ?_⟩
      · intro a step
        rcases step with same | earlier
        · subst a
          rw [identity_advance]
          exact laws.identity _
        · let point : {a : O.Index // O.before a cut} := ⟨a, earlier⟩
          exact weak_before_of_rename renamed (advance_from_predecessor (O := O) theory base inhabited point)
            (include_before_weak laws past tested point)
      · intro a step
        rcases step with same | earlier
        · subst a
          rw [identity_advance]
          exact laws.identity _
        · let point : {a : O.Index // O.before a cut} := ⟨a, earlier⟩
          exact weak_after_of_rename renamed (advance_from_predecessor (O := O) theory base inhabited point)
            (include_after_weak laws past tested stable point)
    · have renamed := first_stage (O := O) theory base (cut := cut) inhabited
      refine ⟨renamed.symm ▸ startWeak, ?_, ?_⟩
      · intro a step
        rcases step with same | earlier
        · subst a
          rw [identity_advance]
          exact laws.identity _
        · exact (inhabited ⟨⟨a, earlier⟩⟩).elim
      · intro a step
        rcases step with same | earlier
        · subst a
          rw [identity_advance]
          exact laws.identity _
        · exact (inhabited ⟨⟨a, earlier⟩⟩).elim

/-- Weakness of every leg into the final accumulated carrier. This part
    does not require continuity of the arities at the final cut. -/
theorem colimit_leg_weak (laws : WeakLaws weak)
    (stable : SignatureNativePrefixRecursiveCellAcyclic.Preserves theory weak)
    (startWeak : weak base.inclusion.val) (seed a : O.Index) :
    weak ((history (O := O) theory base seed).after.leg a).val :=
  afterLeg_weak laws (history (O := O) theory base seed)
    ⟨fun point => (weak_cut laws stable startWeak point).inclusion,
      fun {_ b} step => (weak_cut laws stable startWeak b).before step,
      fun {_ b} step => (weak_cut laws stable startWeak b).after step⟩ a

end
end NatCubical.Glue.Sections.SignatureNativePrefixRecursiveCellTower.Ordinal.FromStage
