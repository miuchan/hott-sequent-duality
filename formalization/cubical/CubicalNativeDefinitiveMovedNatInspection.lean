import CubicalNativeRuleFamilyDecisions
import CubicalNativeWrittenNatRegistration

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.DefinitiveMovedNatInspection

open ScheduledRussellProducts (Small)
open Lexical (SubstitutionContext)
open NestedKanFull (Chain)
open ResidualReceiptCatalogue (ScopedProof)
open NativeCutProof (ofReading underSubstitution)
open NativeCutProof.NatNormalization
open NativeJudgement.StepSearch (Inspection)
open Integrated (movedNatRoots)
open Integrated.Partial (LocalChecks movedNatHead)

set_option maxHeartbeats 650000

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {A : Small c} {a : Section A}

/-- The moved Nat family acts before the nonempty literal cut
    chain is discharged, at its actual outer native substitution. -/
def outerCut (proof : NativeJudgement true scope a) : Bool :=
  match proof with
  | .substitute _ _ _ => true
  | _ => false

private theorem chain_outer {ctx : SubstitutionContext} (chain : Chain ctx) (proof : NativeCutProof ctx.source) :
    outerCut (chain.applyNative proof).proof = true := by
  cases chain <;> rfl

theorem requires_outer {before after : NativeJudgement true scope a} (move : movedNatRoots.moves before after) :
    outerCut before = true := by
  change NatCutHeads.Root (pack before) (pack after) at move
  have shape {first next : NativeCutProof scope} (rule : NatCutHeads.Root first next) : outerCut first.proof = true := by
    cases rule with
    | generated program _ =>
      change outerCut (program.asCut.chain.applyNative program.asCut.original).proof = true
      exact chain_outer _ _
    | observed plan _ _ _ => exact chain_outer plan.chain plan.original
  exact shape move

theorem noOuter_of_cutFree (proof : NativeJudgement true scope a) (cutFree : proof.explicitCuts = 0) :
    outerCut proof = false := by
  cases proof <;> try rfl
  case substitute =>
    simp only [NativeJudgement.explicitCuts] at cutFree
    omega

/-- A true outer cut keeps the source reader responsible for this
    query. Every other shape rules out the entire moved Nat family. -/
def inspect (proof : NativeJudgement true scope a) : Option (Inspection movedNatRoots.moves proof) :=
  if hasCut : outerCut proof = true then none
  else some (.absent fun _ move => hasCut (requires_outer move))

theorem inspect_of_noOuter (proof : NativeJudgement true scope a) (bare : outerCut proof = false) :
    inspect proof = some (.absent (fun _ move => Bool.noConfusion (bare.symm.trans (requires_outer move)))) := by
  simp only [inspect, bare, Bool.false_eq_true, dite_false]

theorem inspect_of_outer (proof : NativeJudgement true scope a) (hasCut : outerCut proof = true) :
    inspect proof = none := by
  simp only [inspect, dite_eq_left hasCut]

def withCheck (checks : LocalChecks) : LocalChecks :=
  {checks with movedNat := fun proof eligible => (checks.movedNat proof eligible).orElse fun _ => inspect proof}

theorem withCheck_preserves (checks : LocalChecks) (proof : NativeJudgement true scope a)
    (eligible : movedNatHead proof = true) {answer : Inspection movedNatRoots.moves proof}
    (known : checks.movedNat proof eligible = some answer) :
    (withCheck checks).movedNat proof eligible = some answer := by
  simp only [withCheck, known, Option.orElse_some]

theorem withCheck_cutFree (checks : LocalChecks) (proof : NativeJudgement true scope a)
    (eligible : movedNatHead proof = true) (cutFree : proof.explicitCuts = 0) :
    ((withCheck checks).movedNat proof eligible).isSome = true := by
  unfold withCheck
  dsimp only
  cases checks.movedNat proof eligible with
  | none => rw [Option.orElse_none, inspect_of_noOuter proof (noOuter_of_cutFree proof cutFree)]; rfl
  | some answer => rfl

open Integrated.Partial.RuleFamilyDecisions (Gap)

/-- No residual premise with all structural cuts discharged can still
    ask for a moved Nat decision after the native shape check. -/
theorem noGap_of_cutFree (checks : LocalChecks) (proof : NativeJudgement true scope a)
    (cutFree : proof.explicitCuts = 0) (gap : Gap (withCheck checks) proof) :
    gap.family ≠ .movedNat := by
  intro kind
  obtain ⟨tag, eligible, missing⟩ := gap
  change tag = .movedNat at kind
  subst tag
  change movedNatHead proof = true at eligible
  change (withCheck checks).movedNat proof eligible = none at missing
  have present := withCheck_cutFree checks proof eligible cutFree
  rw [missing] at present
  contradiction


open PartialPrincipalSearch (Marker Located)
open Integrated.Partial (Query Run available)

/-- Structural exhaustion applies at every typed premise of the
    actual remaining proof. A structural cut there would lift
    through the retained frame to an available outer step. -/
theorem exhaustedPremise_cutFree {query : Query} {source : NativeCutProof scope}
    (run : Run query source) {mark : Marker} (position : Located mark run.last.proof) :
    position.proof.explicitCuts = 0 := by
  apply (NativeJudgement.InnermostCut.terminal_iff position.proof).mp
  intro next step
  have inside := step.toCompatible.weakenRoots (nextRules := available query) Or.inl
  have carried := position.frame.carry inside
  rw [position.frame.original] at carried
  exact run.exhausted _ carried

theorem noGap_afterStructuralSearch {query : Query} {source : NativeCutProof scope}
    (run : Run query source) {mark : Marker} (position : Located mark run.last.proof)
    (checks : LocalChecks) (gap : Gap (withCheck checks) position.proof) :
    gap.family ≠ .movedNat :=
  noGap_of_cutFree checks position.proof (exhaustedPremise_cutFree run position) gap

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.DefinitiveMovedNatInspection
