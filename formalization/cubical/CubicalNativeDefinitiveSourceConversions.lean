import CubicalNativeSourceConversionStack
import CubicalNativeRuleFamilyDecisions

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.DefinitiveSourceConversions

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)
open GeneratedFormation.SourceRegistration (Compare Table buildProof)
open NativeCutProof (identityRoots)
open NativeCutProof.NatNormalization
open Integrated (conversions inversePairHead)
open Integrated.Partial (LocalChecks)
open Integrated.Partial.RuleFamilyDecisions (Responder)
open NativeJudgement.StepSearch (Inspection)

set_option maxHeartbeats 550000

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {A B C : Small c} {a : Section A}
  (probe : Compare) (initial : Table)

private def noProbes : Integrated.ConversionDecision.ProbeLookup := fun _ _ => none

/-- Make the exact identity test on the actual proof's finite source
inventory. The test needs no additional map probes. -/
def identityAt (proof : NativeJudgement true scope a) : Option (Inspection identityRoots.moves proof) :=
  (buildProof probe initial (pack proof)).bind fun named =>
    Integrated.ConversionDecision.identity named.registry.resolve noProbes proof

/-- The inverse-pair test uses the same actual inventory, including the
forward and backward maps of both retained conversion forms. -/
def inverseAt (proof : NativeJudgement true scope a) : Option (Inspection conversions.moves proof) :=
  (buildProof probe initial (pack proof)).bind fun named =>
    Integrated.ConversionDecision.inversePair named.registry.resolve noProbes proof

theorem identity_unavailable (proof : NativeJudgement true scope a)
    (missing : buildProof probe initial (pack proof) = none) : identityAt probe initial proof = none := by
  simp only [identityAt, missing, Option.bind_none]

theorem inverse_unavailable (proof : NativeJudgement true scope a)
    (missing : buildProof probe initial (pack proof) = none) : inverseAt probe initial proof = none := by
  simp only [inverseAt, missing, Option.bind_none]

private theorem identity_convert_ready (form : Derivation c B) (iso : FibrantIso A B)
    (body : NativeJudgement true scope a)
    (ready : (buildProof probe initial (pack (.convert form iso body))).isSome = true) :
    (identityAt probe initial (.convert form iso body)).isSome = true := by
  obtain ⟨named, read⟩ := Option.isSome_iff_exists.mp ready
  simp only [identityAt, read, Option.bind_some]
  exact SourceConversionStack.identity_from_inventory named form iso body fun _ listed => listed

private theorem inverse_convert_ready (outer : Derivation c C) (back : FibrantIso B C)
    (middle : Derivation c B) (go : FibrantIso A B) (body : NativeJudgement true scope a)
    (ready : (buildProof probe initial (pack (.convert outer back (.convert middle go body)))).isSome = true) :
    (inverseAt probe initial (.convert outer back (.convert middle go body))).isSome = true := by
  obtain ⟨named, read⟩ := Option.isSome_iff_exists.mp ready
  simp only [inverseAt, read, Option.bind_some]
  exact SourceConversionStack.inverse_from_inventory named outer back middle go body fun _ listed => listed

/-- Every eligible literal conversion is decidable when its original
finite inventory succeeds, with no assumption on its operand tree. -/
theorem identity_available (proof : NativeJudgement true scope a)
    (eligible : Rebuilt.identityHead proof = true)
    (ready : (buildProof probe initial (pack proof)).isSome = true) :
    (identityAt probe initial proof).isSome = true := by
  cases proof <;> try contradiction
  case convert => exact identity_convert_ready probe initial _ _ _ ready

theorem inverse_available (proof : NativeJudgement true scope a)
    (eligible : inversePairHead proof = true)
    (ready : (buildProof probe initial (pack proof)).isSome = true) :
    (inverseAt probe initial proof).isSome = true := by
  cases proof <;> try contradiction
  case convert child form iso =>
    cases child <;> try contradiction
    case convert => exact inverse_convert_ready probe initial form iso _ _ _ ready

private theorem found_exact {P : Type u} {relation : P → P → Prop} {before : P} (answer : Option (Inspection relation before))
    (ready : answer.isSome = true) :
    (∃ hit, answer = some (.found hit)) ↔ ∃ after, relation before after := by
  constructor
  · rintro ⟨hit, _⟩
    exact ⟨hit.val, hit.property⟩
  · rintro ⟨after, positive⟩
    obtain ⟨decision, decided⟩ := Option.isSome_iff_exists.mp ready
    cases decision with
    | found hit => exact ⟨hit, decided⟩
    | absent denied => exact (denied after positive).elim

private theorem absent_exact {P : Type u} {relation : P → P → Prop} {before : P} (answer : Option (Inspection relation before))
    (ready : answer.isSome = true) :
    (∃ denied, answer = some (.absent denied)) ↔ ∀ after, ¬ relation before after := by
  constructor
  · rintro ⟨denied, _⟩
    exact denied
  · intro denied
    obtain ⟨decision, decided⟩ := Option.isSome_iff_exists.mp ready
    cases decision with
    | found hit => exact (denied hit.val hit.property).elim
    | absent proof => exact ⟨proof, decided⟩

theorem identity_found_iff (proof : NativeJudgement true scope a)
    (eligible : Rebuilt.identityHead proof = true)
    (ready : (buildProof probe initial (pack proof)).isSome = true) :
    (∃ hit, identityAt probe initial proof = some (.found hit)) ↔
      ∃ after, identityRoots.moves proof after :=
  found_exact _ (identity_available probe initial proof eligible ready)

theorem inverse_found_iff (proof : NativeJudgement true scope a)
    (eligible : inversePairHead proof = true)
    (ready : (buildProof probe initial (pack proof)).isSome = true) :
    (∃ hit, inverseAt probe initial proof = some (.found hit)) ↔
      ∃ after, conversions.moves proof after :=
  found_exact _ (inverse_available probe initial proof eligible ready)

theorem identity_absent_iff (proof : NativeJudgement true scope a)
    (eligible : Rebuilt.identityHead proof = true)
    (ready : (buildProof probe initial (pack proof)).isSome = true) :
    (∃ denied, identityAt probe initial proof = some (.absent denied)) ↔
      ∀ after, ¬ identityRoots.moves proof after :=
  absent_exact _ (identity_available probe initial proof eligible ready)

theorem inverse_absent_iff (proof : NativeJudgement true scope a)
    (eligible : inversePairHead proof = true)
    (ready : (buildProof probe initial (pack proof)).isSome = true) :
    (∃ denied, inverseAt probe initial proof = some (.absent denied)) ↔
      ∀ after, ¬ conversions.moves proof after :=
  absent_exact _ (inverse_available probe initial proof eligible ready)

/-- Complete only the matching conversion family. Unavailable inventory
leaves this particular request unanswered. -/
def respond (checks : LocalChecks) : Responder checks := fun proof gap =>
  match gap with
  | ⟨.identity, _, _⟩ => identityAt probe initial proof
  | ⟨.inverse, _, _⟩ => inverseAt probe initial proof
  | _ => none

def withConversions (checks : LocalChecks) : LocalChecks :=
  {checks with
    identity := fun proof eligible => (checks.identity proof eligible).orElse fun _ => identityAt probe initial proof
    inverse := fun proof eligible => (checks.inverse proof eligible).orElse fun _ => inverseAt probe initial proof}

theorem withConversions_identity_preserves (checks : LocalChecks) (proof : NativeJudgement true scope a)
    (eligible : Rebuilt.identityHead proof = true) {answer : Inspection identityRoots.moves proof}
    (known : checks.identity proof eligible = some answer) :
    (withConversions probe initial checks).identity proof eligible = some answer := by
  simp only [withConversions, known, Option.orElse_some]

theorem withConversions_inverse_preserves (checks : LocalChecks) (proof : NativeJudgement true scope a)
    (eligible : inversePairHead proof = true) {answer : Inspection conversions.moves proof}
    (known : checks.inverse proof eligible = some answer) :
    (withConversions probe initial checks).inverse proof eligible = some answer := by
  simp only [withConversions, known, Option.orElse_some]

theorem withConversions_identity_available (checks : LocalChecks) (proof : NativeJudgement true scope a)
    (eligible : Rebuilt.identityHead proof = true) (ready : (buildProof probe initial (pack proof)).isSome = true) :
    ((withConversions probe initial checks).identity proof eligible).isSome = true := by
  unfold withConversions
  dsimp only
  cases checks.identity proof eligible with
  | none => exact identity_available probe initial proof eligible ready
  | some _ => rfl

theorem withConversions_inverse_available (checks : LocalChecks) (proof : NativeJudgement true scope a)
    (eligible : inversePairHead proof = true) (ready : (buildProof probe initial (pack proof)).isSome = true) :
    ((withConversions probe initial checks).inverse proof eligible).isSome = true := by
  unfold withConversions
  dsimp only
  cases checks.inverse proof eligible with
  | none => exact inverse_available probe initial proof eligible ready
  | some _ => rfl

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.DefinitiveSourceConversions
