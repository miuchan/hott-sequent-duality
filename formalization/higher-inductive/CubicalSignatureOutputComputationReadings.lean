import CubicalSignatureGeneratedComputationSemantics

namespace NatCubical.Glue.Sections.SignatureGeneratedComputations

open SignatureIdentityCompiler
open SignatureSurface (Synthesized)
open SignatureBasedJReplay (CheckedJWithOutput CheckedBetaWithOutput)
open PrincipalMatching PrincipalMatching.DecodedConstructors
open LedgerIteration
open BoundSides (CubeSub)
open SignatureCompleteTerms (OutputReader)

universe m u

noncomputable section

section Readings

variable {J : SortCategory.{m,m}} {signature : InterleavedSignature J}
  {registry : HeadResolution.Registry signature}
  {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  (environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains rows)
  (external : SignatureExternalProducts.Host.{u}) (full : FullTarget rows (domains.templates C))
  {Value : Context.{u} → Type (u+2)} (supplier : SignatureCompleteTerms.Supplier registry environment Value)
  (adapter : SignatureCompleteTerms.Adapter Value) (output : OutputReader environment Value)
  {Γ : Context.{u}} (locals : List (Value Γ))

local notation "Lexical" =>
  SignatureCompleteTerms.elaborateWithOutput registry environment external full supplier adapter output Γ locals

/-- A reading keeps the actual selected kernel derivation of the
    occurrence, including any indexed constructor outputs in its inputs. -/
inductive ReadingWithOutput : Occurrence registry → Type (max m (u+2)) where
  | elimination {point motive method endpoint proof result}
      (checked : CheckedJWithOutput registry environment external full supplier adapter output
        locals point motive method endpoint proof result) :
      ReadingWithOutput (.j point motive method endpoint proof)
  | computation {point motive method result}
      (checked : CheckedBetaWithOutput registry environment external full supplier adapter output
        locals point motive method result) :
      ReadingWithOutput (.jBeta point motive method)

namespace ReadingWithOutput

variable {environment external full supplier adapter output locals} {occurrence : Occurrence registry}

def lexicalValue (reading : ReadingWithOutput environment external full supplier adapter output locals occurrence) : Value Γ :=
  match reading with
  | .elimination (result := result) _ => result
  | .computation (result := result) _ => result

theorem lexical_exact (reading : ReadingWithOutput environment external full supplier adapter output locals occurrence) :
    Lexical occurrence.raw = some reading.lexicalValue := by
  cases reading with
  | elimination checked =>
    exact (SignatureBasedJReplay.j_exactWithOutput registry environment external full supplier adapter output).mpr ⟨checked⟩
  | computation checked =>
    exact (SignatureBasedJReplay.jBeta_exactWithOutput registry environment external full supplier adapter output).mpr ⟨checked⟩

theorem unique (left right : ReadingWithOutput environment external full supplier adapter output locals occurrence) :
    left = right := by
  have same := Option.some.inj (left.lexical_exact.symm.trans right.lexical_exact)
  cases left with
  | elimination first =>
    cases right with
    | elimination next =>
      dsimp only [lexicalValue] at same
      cases same
      rcases first with ⟨inputs, endpoint, endpointAt, proof, proofAt, kernel, kernelAt, outputAt⟩
      rcases next with ⟨inputs', endpoint', endpointAt', proof', proofAt', kernel', kernelAt', outputAt'⟩
      obtain rfl := SignatureBasedJReplay.InputsWithOutput.unique registry environment external full supplier adapter output inputs inputs'
      obtain rfl := Option.some.inj (endpointAt.symm.trans endpointAt')
      obtain rfl := Option.some.inj (proofAt.symm.trans proofAt')
      obtain rfl := Option.some.inj (kernelAt.symm.trans kernelAt')
      rfl
  | computation first =>
    cases right with
    | computation next =>
      dsimp only [lexicalValue] at same
      cases same
      obtain ⟨inputs, outputAt⟩ := first
      obtain ⟨inputs', outputAt'⟩ := next
      obtain rfl := SignatureBasedJReplay.InputsWithOutput.unique registry environment external full supplier adapter output inputs inputs'
      rfl

def binder (reading : ReadingWithOutput environment external full supplier adapter output locals occurrence) : Binder Γ :=
  match reading with
  | .elimination checked => checked.inputs.binder
  | .computation checked => checked.inputs.binder

def motive (reading : ReadingWithOutput environment external full supplier adapter output locals occurrence) :
    MotiveJudgement reading.binder :=
  match reading with
  | .elimination checked => checked.inputs.motiveJudgement
  | .computation checked => checked.inputs.motiveJudgement

abbrev target (reading : ReadingWithOutput environment external full supplier adapter output locals occurrence) : Context.{u} :=
  reading.motive.family.family.total

open ConstructorIdentityIntegration

def interpretNamedSort (reading : ReadingWithOutput environment external full supplier adapter output locals occurrence)
    (sort : Fibrant.{0,u} Russell.terminalContext)
    (same : reading.motive.code = MemberInput.typeCode sort reading.binder.scope) :
    Map reading.target sort.family.total :=
  let types := congrArg (fun name => (Russell.decodeFibrant name).family.total) same
  cast (congrArg (fun context => Map context sort.family.total) types.symm)
    (MemberInput.realized (Γ := reading.binder.scope) sort).value

/-- Evaluate precisely the expression of the checked elimination or
    the complete native beta line, in the actual selected motive. -/
def evaluate (reading : ReadingWithOutput environment external full supplier adapter output locals occurrence)
    {carrier : Presheaf.{m}} (interpretation : Map reading.target carrier) (parameter : Γ.At d) :
    carrier.At (occurrence.degree d) :=
  match reading with
  | .elimination checked =>
    SignatureComputedBasedRows.elimination checked.inputs.motiveJudgement interpretation
      checked.kernel.arguments checked.kernel.expression parameter
  | .computation checked =>
    SignatureComputedBasedRows.computation checked.inputs.motiveJudgement interpretation
      (.computation checked.inputs.motiveJudgement checked.inputs.bodyExpr checked.inputs.methodExpr) parameter

def occurrenceSub (occurrence : Occurrence registry) (sub : CubeSub d e) :
    CubeSub (occurrence.degree d) (occurrence.degree e) :=
  match occurrence with
  | .j .. => sub
  | .jBeta .. => sub.lift

theorem evaluate_restrict
    (reading : ReadingWithOutput environment external full supplier adapter output locals occurrence)
    {carrier : Presheaf.{m}} (interpretation : Map reading.target carrier) (parameter : Γ.At d) (sub : CubeSub d e) :
    carrier.restrict (reading.evaluate interpretation parameter) (occurrenceSub occurrence sub) =
      reading.evaluate interpretation (Γ.restrict parameter sub) := by
  cases reading with
  | elimination checked =>
    exact SignatureComputedBasedRows.elimination_restrict checked.inputs.motiveJudgement interpretation
      checked.kernel.arguments checked.kernel.expression parameter sub
  | computation checked =>
    exact SignatureComputedBasedRows.computation_restrict checked.inputs.motiveJudgement interpretation
      (.computation checked.inputs.motiveJudgement checked.inputs.bodyExpr checked.inputs.methodExpr) parameter sub

end ReadingWithOutput

/-- Recover an occurrence only from the result of the configured
    native checker, with precisely the same recursive child policy. -/
def readWithOutput : (occurrence : Occurrence registry) →
    Option (ReadingWithOutput environment external full supplier adapter output locals occurrence)
  | .j point motive method endpoint proof =>
      (Lexical (.j point motive method endpoint proof)).attach.map fun found =>
        .elimination (Classical.choice ((SignatureBasedJReplay.j_exactWithOutput registry environment external full supplier adapter output).mp
          found.property))
  | .jBeta point motive method =>
      (Lexical (.jBeta point motive method)).attach.map fun found =>
        .computation (Classical.choice ((SignatureBasedJReplay.jBeta_exactWithOutput registry environment external full supplier adapter output).mp
          found.property))

theorem readWithOutput_exact (occurrence : Occurrence registry) :
    ((readWithOutput environment external full supplier adapter output locals occurrence).map ReadingWithOutput.lexicalValue) =
      Lexical occurrence.raw := by
  cases occurrence with
  | j point motive method endpoint proof =>
    cases computed : Lexical (.j point motive method endpoint proof) with
    | none =>
      simp only [readWithOutput, Occurrence.raw, Option.attach_eq_none_iff.mpr computed, Option.map_none, computed]
    | some result =>
      simp only [readWithOutput, Occurrence.raw, Option.attach_eq_some _ ⟨result, computed⟩, Option.map_some,
        ReadingWithOutput.lexicalValue]
      exact computed.symm
  | jBeta point motive method =>
    cases computed : Lexical (.jBeta point motive method) with
    | none =>
      simp only [readWithOutput, Occurrence.raw, Option.attach_eq_none_iff.mpr computed, Option.map_none, computed]
    | some result =>
      simp only [readWithOutput, Occurrence.raw, Option.attach_eq_some _ ⟨result, computed⟩, Option.map_some,
        ReadingWithOutput.lexicalValue]
      exact computed.symm

theorem readWithOutput_replay {occurrence : Occurrence registry}
    (selected : ReadingWithOutput environment external full supplier adapter output locals occurrence) :
    readWithOutput environment external full supplier adapter output locals occurrence = some selected := by
  cases found : readWithOutput environment external full supplier adapter output locals occurrence with
  | none =>
    have computed := readWithOutput_exact environment external full supplier adapter output locals occurrence
    rw [found, Option.map_none, selected.lexical_exact] at computed
    cases computed
  | some actual =>
    exact congrArg some (actual.unique selected)

theorem readWithOutput_ordinary_values (occurrence : Occurrence registry) :
    ((readWithOutput environment external full supplier adapter
      (SignatureCompleteTerms.ordinaryOutput environment full adapter) locals occurrence).map ReadingWithOutput.lexicalValue) =
      ((read environment external full supplier adapter locals occurrence).map Reading.lexicalValue) :=
  (readWithOutput_exact environment external full supplier adapter _ locals occurrence).trans
    ((SignatureCompleteTerms.elaborateWithOutput_ordinary registry environment external full supplier adapter Γ
      locals occurrence.raw).trans (read_exact environment external full supplier adapter locals occurrence).symm)


def ReadingWithOutput.toOrdinary {occurrence : Occurrence registry}
    (reading : ReadingWithOutput environment external full supplier adapter
      (SignatureCompleteTerms.ordinaryOutput environment full adapter) locals occurrence) :
    Reading environment external full supplier adapter locals occurrence :=
  match reading with
  | .elimination checked => .elimination checked
  | .computation checked => .computation checked

/-- An all-ordinary policy recovers the same checked kernel witness
    as the original generated computation reader. -/
theorem readWithOutput_ordinary (occurrence : Occurrence registry) :
    ((readWithOutput environment external full supplier adapter
      (SignatureCompleteTerms.ordinaryOutput environment full adapter) locals occurrence).map
      (ReadingWithOutput.toOrdinary environment external full supplier adapter locals)) =
      read environment external full supplier adapter locals occurrence := by
  cases found : readWithOutput environment external full supplier adapter
    (SignatureCompleteTerms.ordinaryOutput environment full adapter) locals occurrence with
  | none =>
    have old := (readWithOutput_ordinary_values environment external full supplier adapter locals occurrence).symm
    rw [found, Option.map_none] at old
    exact (Option.map_eq_none_iff.mp old).symm
  | some selected =>
    exact (read_replay environment external full supplier adapter locals
      (selected.toOrdinary environment external full supplier adapter locals)).symm

end Readings

section ScopeVisits

open SignatureComputationScopes (State ReadsWithOutput followWithOutput follow_checkedWithOutput)

variable {J : SortCategory.{m,m}} {signature : InterleavedSignature J}
  {registry : HeadResolution.Registry signature}
  {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains rows}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget rows (domains.templates C)}
  {Value : Context.{u} → Type (u+2)} {supplier : SignatureCompleteTerms.Supplier registry environment Value}
  {adapter : SignatureCompleteTerms.Adapter Value} {output : OutputReader environment Value}
  {root : SignatureCompleteTerms.Raw registry} (initial : State Value)
  (rootRead : ReadsWithOutput registry environment external full supplier adapter output initial root)

include rootRead in
private theorem reached (address : Address root) :
    (followWithOutput registry environment external full supplier adapter output initial address.2).isSome := by
  obtain ⟨entered, exactPath, _⟩ :=
    follow_checkedWithOutput registry environment external full supplier adapter output initial address.2 rootRead
  exact Option.isSome_of_eq_some exactPath

/-- The occurrence's context is the one obtained by following its
    original syntax address with the same recursive output policy. -/
def pathStateWithOutput (address : Address root) : State Value :=
  (followWithOutput registry environment external full supplier adapter output initial address.2).get
    (reached initial rootRead address)

theorem pathReadsWithOutput (address : Address root) :
    ReadsWithOutput registry environment external full supplier adapter output
      (pathStateWithOutput initial rootRead address) address.1.raw := by
  obtain ⟨entered, exactPath, read⟩ :=
    follow_checkedWithOutput registry environment external full supplier adapter output initial address.2 rootRead
  have same : pathStateWithOutput initial rootRead address = entered := Option.get_of_eq_some _ exactPath
  exact same.symm ▸ read

private theorem pathAvailable (address : Address root) :
    (readWithOutput environment external full supplier adapter output
      (pathStateWithOutput initial rootRead address).locals address.1).isSome := by
  obtain ⟨value, found⟩ := pathReadsWithOutput initial rootRead address
  have exactValue := readWithOutput_exact environment external full supplier adapter output
    (pathStateWithOutput initial rootRead address).locals address.1
  simpa only [Option.isSome_map] using Option.isSome_of_eq_some (exactValue.trans found)

/-- Read the exact selected occurrence at its original binder context. -/
def pathReadingWithOutput (address : Address root) :
    ReadingWithOutput environment external full supplier adapter output (pathStateWithOutput initial rootRead address).locals address.1 :=
  (readWithOutput environment external full supplier adapter output
    (pathStateWithOutput initial rootRead address).locals address.1).get (pathAvailable initial rootRead address)

theorem pathReadingWithOutput_replays (address : Address root) :
    readWithOutput environment external full supplier adapter output
      (pathStateWithOutput initial rootRead address).locals address.1 =
        some (pathReadingWithOutput initial rootRead address) :=
  (Option.some_get _).symm


theorem pathStateWithOutput_ordinary
    (ordinary : SignatureComputationScopes.Reads registry environment external full supplier adapter initial root)
    (address : Address root) :
    pathStateWithOutput initial (output := SignatureCompleteTerms.ordinaryOutput environment full adapter)
      ordinary address = pathState initial ordinary address := by
  obtain ⟨entered, followed, _⟩ :=
    SignatureComputationScopes.follow_checked registry environment external full supplier adapter
      initial address.2 ordinary
  have outputFollow := (SignatureComputationScopes.followWithOutput_ordinary registry environment external full supplier adapter
    initial address.2).trans followed
  exact (Option.get_of_eq_some _ outputFollow).trans (Option.get_of_eq_some _ followed).symm

end ScopeVisits


section Companions

open SignatureBasedJReplay (coreReadWithOutput InputsWithOutput)
open SignatureGeneratedReflexiveCompanions (companion kernel_reflexive_exists)
open SignatureSurface
open SignatureCompleteTerms (Raw)

variable {J : SortCategory.{m,m}} {signature : InterleavedSignature J}
  {registry : HeadResolution.Registry signature}
  {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains rows}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget rows (domains.templates C)}
  {Value : Context.{u} → Type (u+2)} {supplier : SignatureCompleteTerms.Supplier registry environment Value}
  {adapter : SignatureCompleteTerms.Adapter Value} {output : OutputReader environment Value}
  {Γ : Context.{u}} {locals : List (Value Γ)} {point motive method : Raw registry} {result : Value Γ}

local notation "Check" =>
  SignatureCompleteTerms.elaborateWithOutput registry environment external full supplier adapter output Γ locals

local notation "Core" => coreReadWithOutput registry environment external full supplier adapter output Γ locals

private theorem read_refl_with_output {start : Synthesized Γ}
    (reflects : ∀ core : Synthesized Γ, adapter.eraseCore (adapter.reflect core) = some core)
    (found : Core point = some start) : Core (.refl point) = Binding.reflectReflexivity start := by
  unfold coreReadWithOutput
  rw [SignatureCompleteTerms.elaborateWithOutput]
  change ((Core point).bind fun core => (Binding.reflectReflexivity core).map adapter.reflect).bind
    adapter.eraseCore = _
  rw [found]
  cases reflected : Binding.reflectReflexivity start <;>
    simp only [Option.bind_some, Option.bind_none, reflected, Option.map_none, Option.map_some, reflects]

variable (beta : CheckedBetaWithOutput registry environment external full supplier adapter output locals point motive method result)

/-- The generated companion uses the exact same checked inputs as
    beta, including results read under the chosen output policy. -/
structure CompanionWithOutput where
  value : Value Γ
  checked : CheckedJWithOutput registry environment external full supplier adapter output
    locals point motive method point (.refl point) value
  sameInputs : checked.inputs = beta.inputs
  canonical : checked.kernel.arguments = Arguments.reflexivity checked.inputs.binder

namespace CompanionWithOutput

theorem available
    (reflexive : ∀ code : Map Γ russellUniverse.{u}, environment.localCompiler.identity.converts code code)
    (reflects : ∀ core : Synthesized Γ, adapter.eraseCore (adapter.reflect core) = some core) :
    Nonempty (CompanionWithOutput beta) := by
  let inputs := beta.inputs
  obtain ⟨proof, kernel, reflected, checked, canonical⟩ :=
    kernel_reflexive_exists environment.localCompiler.identity reflexive inputs.start inputs.binderRead
      inputs.motiveJudgement inputs.bodyExpr inputs.methodExpr
  have proofRead : Core (.refl point) = some proof :=
    (read_refl_with_output reflects inputs.pointRead).trans reflected
  let value := adapter.reflect kernel.output
  let native : CheckedJWithOutput registry environment external full supplier adapter output
      locals point motive method point (.refl point) value :=
    ⟨inputs, inputs.start, inputs.pointRead, proof, proofRead, kernel, checked, rfl⟩
  exact ⟨⟨value, native, rfl, canonical⟩⟩

variable {beta} (chosen : CompanionWithOutput beta)

def reading :
    ReadingWithOutput environment external full supplier adapter output locals (companion point motive method) :=
  .elimination chosen.checked

theorem replay :
    readWithOutput environment external full supplier adapter output locals (companion point motive method) =
      some chosen.reading :=
  readWithOutput_replay environment external full supplier adapter output locals chosen.reading

theorem lexical_exact :
    Check (companion point motive method).raw = some chosen.value :=
  chosen.reading.lexical_exact

/-- The two signed restrictions of the exact native beta have the
    checked reflexive eliminator and the actual method as endpoints. -/
theorem faces
    (reflects : ∀ core : Synthesized Γ, adapter.eraseCore (adapter.reflect core) = some core) :
    HEq (beta.line.endpoint false) chosen.checked.kernel.expression.compile.code.execute ∧
      beta.line.endpoint true = beta.inputs.motiveJudgement.method :=
  beta.compares_checked_j chosen.checked reflects

def companionInterpretation {carrier : Presheaf.{m}}
    (interpretation : Map beta.inputs.motiveJudgement.family.family.total carrier) :
    Map chosen.reading.target carrier :=
  cast (congrArg (fun input : InputsWithOutput registry environment external full supplier adapter output Γ locals point motive method =>
    Map input.motiveJudgement.family.family.total carrier) chosen.sameInputs.symm) interpretation

/-- In the selected carrier, the full beta cube restricts to the
    actual companion evaluation and the selected method. -/
theorem evaluated_faces {carrier : Presheaf.{m}}
    (interpretation : Map beta.inputs.motiveJudgement.family.family.total carrier)
    (parameter : Γ.At d) :
    let betaRead : ReadingWithOutput environment external full supplier adapter output locals (.jBeta point motive method) :=
      .computation beta
    carrier.restrict (betaRead.evaluate interpretation parameter) (CubeSub.close false) =
      chosen.reading.evaluate (chosen.companionInterpretation interpretation) parameter ∧
    carrier.restrict (betaRead.evaluate interpretation parameter) (CubeSub.close true) =
      interpretation.apply (beta.inputs.motiveJudgement.method.apply parameter) := by
  rcases chosen with ⟨value, checked, sameInputs, canonical⟩
  rcases checked with ⟨compInputs, endpoint, endpointAt, proof, proofAt, kernel, kernelAt, outputAt⟩
  rcases beta with ⟨inputs, betaAt⟩
  cases sameInputs
  dsimp only [reading, companionInterpretation, ReadingWithOutput.evaluate]
  constructor
  · have face := SignatureComputedBasedRows.computation_endpoint compInputs.motiveJudgement interpretation
      (.computation compInputs.motiveJudgement compInputs.bodyExpr compInputs.methodExpr) parameter false
    have evaluation := SignatureComputedBasedRows.elimination_exact compInputs.motiveJudgement interpretation
      kernel.arguments kernel.expression parameter
    have same := congrArg (fun args => interpretation.apply ((compInputs.motiveJudgement.elimination args).apply parameter))
      canonical.symm
    exact face.trans (same.trans evaluation.symm)
  · exact SignatureComputedBasedRows.computation_endpoint compInputs.motiveJudgement interpretation
      (.computation compInputs.motiveJudgement compInputs.bodyExpr compInputs.methodExpr) parameter true

end CompanionWithOutput
end Companions


section ExpandedSites

open DeclarativeRaw.Named (Names)

variable {J : SortCategory.{m,m}} {signature : InterleavedSignature J}
  {registry : HeadResolution.Registry signature}
  {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains rows}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget rows (domains.templates C)}
  {Value : Context.{u} → Type (u+2)} {supplier : SignatureCompleteTerms.Supplier registry environment Value}
  {adapter : SignatureCompleteTerms.Adapter Value} {output : OutputReader environment Value}

theorem companionReadingWithOutput {Γ : Context.{u}} {locals : List (Value Γ)} {source : Occurrence registry}
    (original : ReadingWithOutput environment external full supplier adapter output locals source)
    (beta : source.IsBeta)
    (reflexive : ∀ code : Map Γ russellUniverse.{u}, environment.localCompiler.identity.converts code code)
    (reflects : ∀ core : Synthesized Γ, adapter.eraseCore (adapter.reflect core) = some core) :
    Nonempty (ReadingWithOutput environment external full supplier adapter output locals
      (source.reflexiveCompanion beta)) := by
  cases original with
  | elimination _ => cases beta
  | computation checked =>
    obtain ⟨chosen⟩ := CompanionWithOutput.available checked reflexive reflects
    exact ⟨chosen.reading⟩

variable {SortLabel VarLabel : Type m} {sorts : Names SortLabel J.Obj} {Index : Type m}
  (sites : Index → Site.{m,u} (VarLabel := VarLabel) sorts registry)
  (locals : ∀ position, List (Value (sites position).context))
  (selected : ∀ position, ReadingWithOutput environment external full supplier adapter output
    (locals position) (sites position).source)
  (reflexive : ∀ position code, environment.localCompiler.identity.converts (Γ := (sites position).context) code code)
  (reflects : ∀ position (core : Synthesized (sites position).context), adapter.eraseCore (adapter.reflect core) = some core)

/-- Augment the original selected sites by the actual checked
    reflexive companions in the same output-aware scopes. -/
def withCompanionOutputReadings : ∀ position : CompanionAddresses sites,
    ReadingWithOutput environment external full supplier adapter output (companionLocals sites locals position)
      (withCompanions sites position).source
  | .inl position => selected position
  | .inr ⟨position, beta⟩ =>
      Classical.choice (companionReadingWithOutput (selected position) beta (reflexive position) (reflects position))

theorem withCompanionOutputReadings_replay (position : CompanionAddresses sites) :
    readWithOutput environment external full supplier adapter output (companionLocals sites locals position)
      (withCompanions sites position).source =
      some (withCompanionOutputReadings sites locals selected reflexive reflects position) :=
  readWithOutput_replay environment external full supplier adapter output _ _

end ExpandedSites

end
end NatCubical.Glue.Sections.SignatureGeneratedComputations
