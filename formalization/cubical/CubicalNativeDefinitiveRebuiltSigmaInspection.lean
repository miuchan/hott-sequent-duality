import CubicalNativeDefinitiveSourceConversions
import CubicalNativeRegisteredSigmaProjections

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.DefinitiveRebuiltSigmaInspection

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)
open GeneratedFormation.SourceRegistration (Compare Table)
open NativeCutProof (Compatible OrdinaryBeta ordinaryPackedRoots)
open NativeCutProof.NatNormalization
open NativeJudgement (CompatibleStep)
open NativeJudgement.StepSearch (Inspection)
open Integrated.Partial (LocalChecks)
open PathGlueRetag (CancelRoundtrip roundtripPacked roundtripProof roundtrip_member)
open RebuiltSigmaProjection (projectionHead)

set_option maxHeartbeats 900000

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {A : Small c} {a : Section A}

/-- The original contextual cancellation and ordinary projection stay
    indexed by the same native section, including the selected fibre. -/
structure ReplayAt (proof : NativeJudgement true scope a) where
  exposed : NativeJudgement true scope a
  selected : NativeJudgement true scope a
  cancellation : CompatibleStep roundtripPacked.align proof exposed
  projection : CompatibleStep ordinaryPackedRoots.align exposed selected
  head : projectionHead (pack proof) = true

variable {proof : NativeJudgement true scope a}

def ReplayAt.replay (hit : ReplayAt proof) : RebuiltSigmaProjection.Replay scope :=
  ⟨pack proof, pack hit.exposed, pack hit.selected, .atProof hit.cancellation, .atProof hit.projection, hit.head⟩

theorem ReplayAt.root (hit : ReplayAt proof) : Integrated.rebuiltSigmaRoots.moves proof hit.selected :=
  .compiled hit.replay

theorem ReplayAt.reads (hit : ReplayAt proof) : (pack proof).inferredMember = (pack hit.selected).inferredMember :=
  hit.replay.reads

def ReplayAt.underCut {new : Presheaf.{0}} {m : Nat} {target : Telescope new m} {change : Map new c}
    (code : MixedSubstitution.Code new scope change) (hit : ReplayAt proof) :
    ReplayAt (NativeJudgement.substitute (newScope := target) rfl code proof) :=
  ⟨.substitute rfl code hit.exposed, .substitute rfl code hit.selected,
    .underCut code hit.cancellation, .underCut code hit.projection, hit.head⟩

private theorem cancellation_tree {before after : NativeCutProof scope} (step : CancelRoundtrip before after) :
    before.proof.tree = after.proof.tree ∧ before.proof.explicitCuts = after.proof.explicitCuts := by
  cases step
  exact ⟨rfl, rfl⟩

private theorem projection_only {before after : NativeCutProof scope} (projection : projectionHead before = true)
    (edge : (((NativeCutProof.ComputedPathBeta before after ∨ OrdinaryBeta before after) ∨
      NativeCutProof.DeclaredPathRoot before after) ∨ (NativeCutProof.GlueBeta before after ∨
      NativeCutProof.KanFullBeta before after)) ∨ LeafRoot before after) : OrdinaryBeta before after := by
  rcases edge with ((((computed | ordinary) | declared) | glue | kan) | nat)
  · cases computed
    contradiction
  · exact ordinary
  · cases declared <;> contradiction
  · cases glue <;> contradiction
  · cases kan <;> contradiction
  · cases nat <;> contradiction

private def finish (probe : Compare) (initial : Table) {exposed : NativeJudgement true scope a}
    (cancel : CompatibleStep roundtripPacked.align proof exposed) : Option (ReplayAt proof) := do
  if selected : projectionHead (pack exposed) = true then
    match RegisteredSigmaProjections.inspect probe initial exposed with
    | some (.found hit) =>
      have head : projectionHead (pack proof) = true := by
        simp only [projectionHead, pack] at selected ⊢
        exact (cancel.preserves_tree_and_cuts (fun edge => cancellation_tree edge)).1.symm ▸ selected
      return ⟨exposed, hit.val, cancel, .root (projection_only (before := pack exposed) (after := pack hit.val) selected hit.property), head⟩
    | _ => none
  else none

private def tryAt (probe : Compare) (initial : Table) {B : Small c} {b : Section B}
    (operand : NativeJudgement true scope b) (enclose : NativeJudgement true scope b → NativeJudgement true scope a)
    (lift : ∀ {first next}, CompatibleStep roundtripPacked.align first next →
      CompatibleStep roundtripPacked.align (enclose first) (enclose next)) : Option (ReplayAt (enclose operand)) :=
  match DefinitiveSourceConversions.inverseAt probe initial operand with
  | some (.found hit) => finish probe initial (lift (.root hit.property))
  | _ => none

private def tryFields (probe : Compare) (initial : Table) :
    {B : Small c} → {b : Section B} →
    (operand : NativeJudgement true scope b) → (enclose : NativeJudgement true scope b → NativeJudgement true scope a) →
    (∀ {first next}, CompatibleStep roundtripPacked.align first next →
      CompatibleStep roundtripPacked.align (enclose first) (enclose next)) → Option (ReplayAt (enclose operand))
  | _, _, .pair tail lhs rhs, enclose, lift =>
    (tryAt probe initial lhs (fun first => enclose (.pair tail first rhs))
      (fun step => lift (.pairLeft tail rhs step))).orElse fun _ =>
    tryAt probe initial rhs (fun next => enclose (.pair tail lhs next))
      (fun step => lift (.pairRight tail lhs step))
  | _, _, _, _, _ => none

private def tryOperand (probe : Compare) (initial : Table) {B : Small c} {b : Section B}
    (operand : NativeJudgement true scope b) (enclose : NativeJudgement true scope b → NativeJudgement true scope a)
    (lift : ∀ {first next}, CompatibleStep roundtripPacked.align first next →
      CompatibleStep roundtripPacked.align (enclose first) (enclose next)) : Option (ReplayAt (enclose operand)) :=
  (tryAt probe initial operand enclose lift).orElse fun _ => tryFields probe initial operand enclose lift

private def inverseTarget :
    {B : Small c} → {b : Section B} → NativeJudgement true scope b → Option (NativeCutProof scope)
  | _, _, .convert _ _ (.convert _ _ term) => some (pack term)
  | _, _, _ => none

private theorem recorded_inverse {first next : NativeCutProof scope} (move : CancelRoundtrip first next) :
    inverseTarget first.proof = some next := by
  cases move
  rfl

private def pairTarget (right : Bool) :
    {B : Small c} → {b : Section B} → NativeJudgement true scope b → Option (NativeCutProof scope)
  | _, _, .pair _ lhs rhs => if right then some (pack rhs) else some (pack lhs)
  | _, _, _ => none

private def projectionTarget :
    {B : Small c} → {b : Section B} → NativeJudgement true scope b → Option (NativeCutProof scope)
  | _, _, .first _ body => pairTarget false body
  | _, _, .second _ body => pairTarget true body
  | _, _, _ => none

private theorem recorded_projection {first next : NativeCutProof scope} (move : OrdinaryBeta first next)
    (shape : projectionHead first = true) : projectionTarget first.proof = some next := by
  cases move with
  | lambda => contradiction
  | first => rfl
  | second => rfl

private theorem knownProjection (probe : Compare) (initial : Table)
    {exposed : NativeJudgement true scope a} (cancel : CompatibleStep roundtripPacked.align proof exposed)
    (shape : projectionHead (pack exposed) = true) {localResult : NativeJudgement true scope a}
    (localStep : OrdinaryBeta (pack exposed) (pack localResult))
    (available : (RegisteredSigmaProjections.inspect probe initial exposed).isSome = true) :
    ∃ hit, finish probe initial cancel = some hit ∧ hit.selected = localResult := by
  have offered : strategyRoots.moves exposed localResult := .inl (.inl (.inl (.inr localStep)))
  obtain ⟨answer, replied⟩ := Option.isSome_iff_exists.mp available
  cases answer with
  | absent denied => exact (denied localResult offered).elim
  | found selected =>
    have selectedStep := projection_only (before := pack exposed) (after := pack selected.val) shape selected.property
    have packed : pack selected.val = pack localResult :=
      Option.some.inj ((recorded_projection selectedStep shape).symm.trans (recorded_projection localStep shape))
    have same : selected.val = localResult := eq_of_heq (NativeCutProof.mk.inj packed).2.2
    simp only [finish, dite_eq_left shape, replied]
    exact ⟨_, rfl, same⟩

private theorem knownAt (probe : Compare) (initial : Table) {B : Small c} {b : Section B}
    {operand exposed : NativeJudgement true scope b}
    (enclose : NativeJudgement true scope b → NativeJudgement true scope a)
    (lift : ∀ {first next}, CompatibleStep roundtripPacked.align first next →
      CompatibleStep roundtripPacked.align (enclose first) (enclose next))
    (eligible : Integrated.inversePairHead operand = true)
    (ready : (GeneratedFormation.SourceRegistration.buildProof probe initial (pack operand)).isSome = true)
    (inverse : Integrated.conversions.moves operand exposed)
    (shape : projectionHead (pack (enclose exposed)) = true)
    {localResult : NativeJudgement true scope a}
    (localStep : OrdinaryBeta (pack (enclose exposed)) (pack localResult))
    (available : (RegisteredSigmaProjections.inspect probe initial (enclose exposed)).isSome = true) :
    ∃ hit, tryAt probe initial operand enclose lift = some hit ∧ hit.selected = localResult := by
  obtain ⟨selected, replied⟩ := (DefinitiveSourceConversions.inverse_found_iff probe initial operand eligible ready).mpr
    ⟨exposed, inverse⟩
  have packed : pack selected.val = pack exposed := Option.some.inj
    ((recorded_inverse (first := pack operand) (next := pack selected.val) selected.property).symm.trans
      (recorded_inverse (first := pack operand) (next := pack exposed) inverse))
  have same : selected.val = exposed := eq_of_heq (NativeCutProof.mk.inj packed).2.2
  obtain ⟨hit, found, exactValue⟩ := knownProjection probe initial (lift (.root inverse)) shape localStep available
  refine ⟨hit, ?_, exactValue⟩
  simp only [tryAt, replied]
  rcases selected with ⟨selected, relation⟩
  change selected = exposed at same
  subst selected
  exact found

/-- An unsuccessful probe remains pending. Other placements of the
    cancellation can still supply an original rebuilt root. -/
def select (probe : Compare) (initial : Table) :
    {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → {A : Small c} → {a : Section A} →
    (proof : NativeJudgement true scope a) → Option (ReplayAt proof)
  | _, _, _, _, _, .first head operand => tryOperand probe initial operand (.first head) (.first head)
  | _, _, _, _, _, .second tail operand => tryOperand probe initial operand (.second tail) (.second tail)
  | _, _, _, _, _, .substitute _ code inner =>
    (select probe initial inner).map (ReplayAt.underCut code)
  | _, _, _, _, _, _ => none
termination_by structural _ _ _ _ _ proof => proof

section Fields

variable {D : Small c} {E : Small D.family.total} {pair : Section (D.sigma E)}
  {operand exposed : NativeJudgement true scope pair} (probe : Compare) (initial : Table)
  (eligible : Integrated.inversePairHead operand = true)
  (ready : (GeneratedFormation.SourceRegistration.buildProof probe initial (pack operand)).isSome = true)
  (inverse : Integrated.conversions.moves operand exposed)

include eligible ready inverse

/-- A certified inverse pair under the original first projection, followed by its
    actual ordinary step, is selected with the exact original reduct. -/
theorem select_first (head : Derivation c D)
    {result : NativeJudgement true scope (sigmaFirst pair)}
    (shape : projectionHead (pack (.first head exposed)) = true)
    (beta : OrdinaryBeta (pack (.first head exposed)) (pack result))
    (available : (RegisteredSigmaProjections.inspect probe initial (.first head exposed)).isSome = true) :
    ∃ hit, select probe initial (.first head operand) = some hit ∧ hit.selected = result := by
  obtain ⟨hit, found, same⟩ := knownAt probe initial (.first head) (.first head) eligible ready inverse shape beta available
  exact ⟨hit, by simp only [select, tryOperand, found, Option.orElse_some], same⟩

/-- The second projection uses its original dependent fibre and returns
    the exact reduct certified at that fibre. -/
theorem select_second (tail : Derivation D.family.total E)
    {result : NativeJudgement true scope (sigmaSecond pair)}
    (shape : projectionHead (pack (.second tail exposed)) = true)
    (beta : OrdinaryBeta (pack (.second tail exposed)) (pack result))
    (available : (RegisteredSigmaProjections.inspect probe initial (.second tail exposed)).isSome = true) :
    ∃ hit, select probe initial (.second tail operand) = some hit ∧ hit.selected = result := by
  obtain ⟨hit, found, same⟩ := knownAt probe initial (.second tail) (.second tail) eligible ready inverse shape beta available
  exact ⟨hit, by simp only [select, tryOperand, found, Option.orElse_some], same⟩

end Fields

private def alignResult {target : NativeCutProof scope}
    (same : (pack proof).inferredMember = target.inferredMember) :
    {result : NativeJudgement true scope a // pack result = target} := by
  obtain ⟨type, value, result⟩ := target
  have fields := InferredMember.mk.inj same
  have typeEq : A = type := fields.1
  subst type
  have valueEq : a = value := eq_of_heq fields.2.1
  subst value
  exact ⟨result, rfl⟩

private theorem packed_cast {B : Small c} {first next : Section B} (same : first = next)
    (term : NativeJudgement true scope first) (frame : ∀ {b : Section B}, NativeJudgement true scope b → NativeCutProof scope) :
    frame (same ▸ term : NativeJudgement true scope next) = frame term := by
  cases same
  rfl

section Pair

open GeneratedFormation.SourceRegistration (buildProof)

variable {D : Small c} {E : Small D.family.total} {a : Section D} {b : Section (E.reindex a.member)}
  (probe : Compare) (initial : Table) (tail : Derivation D.family.total E)
  (lhs : NativeJudgement false scope a) (rhs : NativeJudgement false scope b)
  {B : Small c} (iso : FibrantIso (D.sigma E) B) (middle : Derivation c B)

private abbrev fields : NativeJudgement true scope (pairTerm a b) := .pair tail lhs.allowCuts rhs.allowCuts

private abbrev wrapped : NativeJudgement true scope (convert (PathGlueRetag.inverse iso) (convert iso (pairTerm a b))) :=
  roundtripProof iso middle (fields tail lhs rhs).formation (fields tail lhs rhs)

private abbrev restored : NativeJudgement true scope (convert (PathGlueRetag.inverse iso) (convert iso (pairTerm a b))) :=
  (roundtrip_member iso (pairTerm a b)).symm ▸ fields tail lhs rhs

private theorem restores : Integrated.conversions.moves (wrapped tail lhs rhs iso middle) (restored tail lhs rhs iso) := by
  change CancelRoundtrip (pack (wrapped tail lhs rhs iso middle)) (pack (restored tail lhs rhs iso))
  rw [packed_cast (roundtrip_member iso (pairTerm a b)).symm (fields tail lhs rhs) (fun term => pack term)]
  exact .cancel iso middle _ _ rfl

/-- On actual paired conversions, finite source registration suffices
    to select the original first field. -/
theorem first_pair
    (conversionReady : (buildProof probe initial (pack (wrapped tail lhs rhs iso middle))).isSome = true)
    (pairReady : (buildProof probe initial (NativeCutProof.firstRedex tail lhs rhs)).isSome = true) :
    ∃ hit, select probe initial (.first lhs.formation (wrapped tail lhs rhs iso middle)) = some hit ∧
      pack hit.selected = pack lhs.allowCuts := by
  let exposed := NativeJudgement.first lhs.formation (restored tail lhs rhs iso)
  have reads : pack exposed = NativeCutProof.firstRedex tail lhs rhs :=
    packed_cast (roundtrip_member iso (pairTerm a b)).symm (fields tail lhs rhs)
      (fun term => pack (.first lhs.formation (bodyType := E) term))
  have beta : OrdinaryBeta (pack exposed) (pack lhs.allowCuts) := reads.symm ▸ OrdinaryBeta.first tail lhs rhs
  let target := alignResult beta.preserves_inferredMember
  have aligned : OrdinaryBeta (pack exposed) (pack target.val) := target.property.symm ▸ beta
  have shape : projectionHead (pack exposed) = true := reads.symm ▸ rfl
  have registered := RegisteredSigmaProjections.first_available lhs rhs probe initial lhs.formation tail pairReady
  have accepts : (RegisteredSigmaProjections.inspect probe initial exposed).isSome = true :=
    congrArg (fun program : NativeCutProof scope => (RegisteredSigmaProjections.inspect probe initial program.proof).isSome)
      reads |>.symm ▸ registered
  obtain ⟨hit, found, exactValue⟩ := select_first probe initial rfl conversionReady (restores tail lhs rhs iso middle)
    lhs.formation shape aligned accepts
  exact ⟨hit, found, (congrArg (fun proof => pack proof) exactValue).trans target.property⟩

/-- The second field is selected at the literal dependent formation read
    over the actual first member. -/
theorem second_pair (formed : rhs.formation = .pull tail a.member)
    (conversionReady : (buildProof probe initial (pack (wrapped tail lhs rhs iso middle))).isSome = true)
    (pairReady : (buildProof probe initial (NativeCutProof.secondRedex tail lhs rhs)).isSome = true) :
    ∃ hit, select probe initial (.second tail (wrapped tail lhs rhs iso middle)) = some hit ∧
      pack hit.selected = pack rhs.allowCuts := by
  let exposed := NativeJudgement.second tail (restored tail lhs rhs iso)
  have reads : pack exposed = NativeCutProof.secondRedex tail lhs rhs :=
    packed_cast (roundtrip_member iso (pairTerm a b)).symm (fields tail lhs rhs)
      (fun term => pack (.second tail term))
  have beta : OrdinaryBeta (pack exposed) (pack rhs.allowCuts) := reads.symm ▸ OrdinaryBeta.second tail lhs rhs formed
  let target := alignResult beta.preserves_inferredMember
  have aligned : OrdinaryBeta (pack exposed) (pack target.val) := target.property.symm ▸ beta
  have shape : projectionHead (pack exposed) = true := reads.symm ▸ rfl
  have registered := RegisteredSigmaProjections.second_available lhs rhs probe initial tail tail pairReady
  have accepts : (RegisteredSigmaProjections.inspect probe initial exposed).isSome = true :=
    congrArg (fun program : NativeCutProof scope => (RegisteredSigmaProjections.inspect probe initial program.proof).isSome)
      reads |>.symm ▸ registered
  obtain ⟨hit, found, exactValue⟩ := select_second probe initial rfl conversionReady (restores tail lhs rhs iso middle)
    tail shape aligned accepts
  exact ⟨hit, found, (congrArg (fun proof => pack proof) exactValue).trans target.property⟩

end Pair

theorem select_underCut (probe : Compare) (initial : Table) {new : Presheaf.{0}} {m : Nat}
    {target : Telescope new m} {change : Map new c}
    (code : MixedSubstitution.Code new scope change) {hit : ReplayAt proof}
    (found : select probe initial proof = some hit) :
    select probe initial (NativeJudgement.substitute (newScope := target) rfl code proof) =
      some (hit.underCut code) := by
  simp only [select, found, Option.map_some]

/-- Retain earlier replies and only add genuine positive rebuilt
    projection replies at the reached native proof. -/
def withNativeRebuiltSigma (probe : Compare) (initial : Table) (checks : LocalChecks) : LocalChecks :=
  {checks with rebuiltSigma := fun proof ready => (checks.rebuiltSigma proof ready).orElse fun _ =>
    (select probe initial proof).map fun hit => .found ⟨hit.selected, hit.root⟩}

theorem withNativeRebuiltSigma_preserves (probe : Compare) (initial : Table) (checks : LocalChecks)
    (proof : NativeJudgement true scope a) (ready : Integrated.Partial.rebuiltSigmaHead proof = true)
    {reply : Inspection Integrated.rebuiltSigmaRoots.moves proof} (known : checks.rebuiltSigma proof ready = some reply) :
    (withNativeRebuiltSigma probe initial checks).rebuiltSigma proof ready = some reply := by
  simp only [withNativeRebuiltSigma, known, Option.orElse_some]

theorem withNativeRebuiltSigma_found (probe : Compare) (initial : Table) (checks : LocalChecks)
    (proof : NativeJudgement true scope a) (ready : Integrated.Partial.rebuiltSigmaHead proof = true)
    (unanswered : checks.rebuiltSigma proof ready = none) {hit : ReplayAt proof}
    (found : select probe initial proof = some hit) :
    (withNativeRebuiltSigma probe initial checks).rebuiltSigma proof ready = some (.found ⟨hit.selected, hit.root⟩) := by
  simp only [withNativeRebuiltSigma, unanswered, found, Option.orElse_none, Option.map_some]

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.DefinitiveRebuiltSigmaInspection
