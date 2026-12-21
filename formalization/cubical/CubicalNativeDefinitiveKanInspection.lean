import CubicalNativeKanGuardStage
import CubicalNativeIntegratedPartialNormalization

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.DefinitiveKanInspection

open ScheduledRussellProducts (Small)
open NativeCutProof (ComputedPathBeta OrdinaryBeta DeclaredPathRoot GlueBeta KanFullBeta)
open NativeCutProof.NatNormalization
open NativeJudgement.StepSearch (Inspection)
open Integrated.Partial (LocalChecks)
open DependentKan (Exterior)

set_option maxHeartbeats 500000

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {A : Small c} {a : Section A}

/-- A bare native composition retains its actual ordered exterior
faces, with all their original Boolean exposure tests. -/
def literalFaces : NativeJudgement true scope a → Option (List (Exterior c))
  | .kan faces _ _ _ _ => some (List.ofFn faces)
  | _ => none

abbrev Full (wall : Exterior c) := ∀ {dimension : Nat} (point : c.At dimension), wall.face.holds point

private theorem packed_requires_full {first next : NativeCutProof scope} {faces : List (Exterior c)}
    (observed : literalFaces first.proof = some faces)
    (move : (((ComputedPathBeta first next ∨ OrdinaryBeta first next) ∨ DeclaredPathRoot first next) ∨
      (GlueBeta first next ∨ KanFullBeta first next)) ∨ LeafRoot first next) :
    ∃ wall ∈ faces, Full wall := by
  rcases move with (((computed | ordinary) | declared) | (glue | kan)) | nat
  · cases computed
    contradiction
  · cases ordinary <;> contradiction
  · cases declared <;> contradiction
  · cases glue <;> contradiction
  · cases kan with
    | @contract decls host ambient cap operands checked i full =>
      have table : List.ofFn operands.faces = faces := Option.some.inj observed
      subst faces
      exact ⟨operands.faces i, List.mem_ofFn.mpr ⟨i, rfl⟩, full⟩
  · cases nat <;> contradiction

/-- Every ordinary strategy root of a literal Kan proof needs a
full wall of its actual native table. This implication uses no written
registration, type-name comparison, or identity of whole premises. -/
theorem requires_full {first next : NativeJudgement true scope a} {faces : List (Exterior c)}
    (observed : literalFaces first = some faces) (move : strategyRoots.moves first next) :
    ∃ wall ∈ faces, Full wall :=
  packed_requires_full (first := pack first) (next := pack next) observed move

def testsFull (basis : FiniteGenerators c) (faces : List (Exterior c)) : Bool :=
  faces.any basis.fullTest

theorem testsFull_exact (basis : FiniteGenerators c) (faces : List (Exterior c)) :
    testsFull basis faces = true ↔ ∃ wall ∈ faces, Full wall := by
  rw [testsFull, List.any_eq_true]
  constructor
  · rintro ⟨wall, listed, passed⟩
    exact ⟨wall, listed, (basis.fullTest_exact wall).mp passed⟩
  · rintro ⟨wall, listed, full⟩
    exact ⟨wall, listed, (basis.fullTest_exact wall).mpr full⟩

def reject (proof : NativeJudgement true scope a) {faces : List (Exterior c)}
    (observed : literalFaces proof = some faces) (denied : ¬ ∃ wall ∈ faces, Full wall) :
    Inspection strategyRoots.moves proof :=
  .absent fun _ move => denied (requires_full observed move)

/-- Exhaust the actual native table. A full wall leaves this query
pending for a positive registrar. A definite lack of any full wall
certifies the absence of every ordinary root at this proof. -/
def inspect (basis : FiniteGenerators c) (proof : NativeJudgement true scope a) :
    Option (Inspection strategyRoots.moves proof) :=
  match observed : literalFaces proof with
  | none => none
  | some faces =>
    if hit : testsFull basis faces = true then none
    else some (reject proof observed (fun existsFull => hit ((testsFull_exact basis faces).mpr existsFull)))

theorem inspect_of_noFull (basis : FiniteGenerators c) (proof : NativeJudgement true scope a)
    {faces : List (Exterior c)} (observed : literalFaces proof = some faces)
    (denied : ¬ ∃ wall ∈ faces, Full wall) :
    inspect basis proof = some (reject proof observed denied) := by
  unfold inspect
  split
  · rename_i absent
    rw [observed] at absent
    contradiction
  · rename_i actual read
    have same := Option.some.inj (read.symm.trans observed)
    subst actual
    rw [dite_eq_right (fun hit => denied ((testsFull_exact basis faces).mp hit))]

theorem inspect_of_full (basis : FiniteGenerators c) (proof : NativeJudgement true scope a)
    {faces : List (Exterior c)} (observed : literalFaces proof = some faces)
    (hit : ∃ wall ∈ faces, Full wall) : inspect basis proof = none := by
  unfold inspect
  split
  · rfl
  · rename_i actual read
    have same := Option.some.inj (read.symm.trans observed)
    subst actual
    rw [dite_eq_left ((testsFull_exact basis faces).mpr hit)]

theorem inspect_available_iff (basis : FiniteGenerators c) (proof : NativeJudgement true scope a)
    {faces : List (Exterior c)} (observed : literalFaces proof = some faces) :
    (inspect basis proof).isSome = true ↔ ¬ ∃ wall ∈ faces, Full wall := by
  constructor
  · intro selected anyFull
    rw [inspect_of_full basis proof observed anyFull] at selected
    contradiction
  · intro denied
    rw [inspect_of_noFull basis proof observed denied]
    rfl

/-- Existing exact ordinary answers retain priority. Outside a literal
composition, or without the actual scope's finite probes, the fallback
leaves the original unanswered query pending. -/
def withNativeKan (bases : CoveringKan.Bases) (checks : LocalChecks) : LocalChecks :=
  {checks with ordinary := fun {_} {_} {site} {_} {_} proof eligible =>
    (checks.ordinary proof eligible).orElse fun _ =>
      match bases site with
      | none => none
      | some basis => inspect basis proof}

theorem withNativeKan_preserves (bases : CoveringKan.Bases) (checks : LocalChecks)
    (proof : NativeJudgement true scope a) (eligible : principalHead proof = true)
    {answer : Inspection strategyRoots.moves proof} (known : checks.ordinary proof eligible = some answer) :
    (withNativeKan bases checks).ordinary proof eligible = some answer := by
  simp only [withNativeKan, known, Option.orElse_some]

theorem withNativeKan_rejects (bases : CoveringKan.Bases) (checks : LocalChecks)
    (proof : NativeJudgement true scope a) (eligible : principalHead proof = true)
    (unanswered : checks.ordinary proof eligible = none)
    {basis : FiniteGenerators c} (provided : bases scope = some basis)
    {faces : List (Exterior c)} (observed : literalFaces proof = some faces)
    (denied : ¬ ∃ wall ∈ faces, Full wall) :
    (withNativeKan bases checks).ordinary proof eligible = some (reject proof observed denied) := by
  simp only [withNativeKan, unanswered, Option.orElse_none, provided, inspect_of_noFull basis proof observed denied]

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.DefinitiveKanInspection
