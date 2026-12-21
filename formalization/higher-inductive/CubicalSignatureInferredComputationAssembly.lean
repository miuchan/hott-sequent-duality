import CubicalSignatureInferredComputationSemantics
import CubicalSignatureGeneratedComputationGuards

namespace NatCubical.Glue.Sections.SignatureInferredComputationAssembly

open SignatureIdentityCompiler SignatureSurface
open SignatureLexicalTypeClosure (Value)
open SignatureComputationScopes (State Reads)
open SignatureGeneratedComputations
open SignatureInferredComputationSemantics (Request)
open SignatureGeneratedComputationGuards (Pairing NamesAtBeta)
open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler
open DeclarativeRaw.Named (Names)
open LedgerIteration
open BoundSides (CubeSub)

universe m u

section Pairing

variable {J : SortCategory.{m,m}} {signature : InterleavedSignature J}
  {registry : HeadResolution.Registry signature}

private theorem companion_source {source : Occurrence registry}
    {point motive method : SignatureCompleteTerms.Raw registry} (same : source = .jBeta point motive method)
    (beta : source.IsBeta) :
    source.reflexiveCompanion beta = SignatureGeneratedReflexiveCompanions.companion point motive method := by
  cases same
  rfl

variable {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj}
  {Index : Type m} (sites : Index → Site.{m,u} (VarLabel := VarLabel) sorts registry)

abbrev BetaSites := {position : Index // (sites position).source.IsBeta}

/-- Both the beta operation and its companion have the canonical
tagged addresses of a single original beta occurrence. -/
def generatedPair (position : BetaSites sites) : Pairing (withCompanions sites) :=
  match same : (sites position.val).source with
  | .j .. => False.elim (show (Occurrence.j _ _ _ _ _).IsBeta from same ▸ position.property)
  | .jBeta point motive method =>
    { beta := .inl position.val
      companion := .inr position
      point := point
      motive := motive
      method := method
      source := same
      companionExact := by
        change {sites position.val with source := SignatureGeneratedReflexiveCompanions.companion point motive method} =
          {sites position.val with source := (sites position.val).source.reflexiveCompanion position.property}
        rw [companion_source same] }

theorem generated_beta (position : BetaSites sites) :
    (generatedPair sites position).beta = .inl position.val := by
  unfold generatedPair
  split
  · rename_i point motive method endpoint proof same
    exact False.elim (show (Occurrence.j point motive method endpoint proof).IsBeta from same ▸ position.property)
  · rfl

theorem generated_companion (position : BetaSites sites) :
    (generatedPair sites position).companion = .inr position := by
  unfold generatedPair
  split
  · rename_i point motive method endpoint proof same
    exact False.elim (show (Occurrence.j point motive method endpoint proof).IsBeta from same ▸ position.property)
  · rfl

end Pairing

section Runtime

variable {J : SortCategory.{m,m}} {signature : InterleavedSignature J}
  {registry : HeadResolution.Registry signature}
  {SortLabel VarLabel : Type m} {sorts : Names SortLabel J.Obj}
  {Index : Type m} {sites : Index → Site.{m,u} (VarLabel := VarLabel) sorts registry}
  {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains records}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget records (domains.templates C)}
  {Value : Context.{u} → Type (u+2)} {supplier : SignatureCompleteTerms.Supplier registry environment Value}
  {adapter : SignatureCompleteTerms.Adapter Value} {X : Diagram.{m,m,m} J}

private theorem companion_target {Γ : Context.{u}} {locals : List (Value Γ)} {node : Occurrence registry}
    (original : Reading environment external full supplier adapter locals node) (beta : node.IsBeta)
    (companion : Reading environment external full supplier adapter locals (node.reflexiveCompanion beta)) :
    original.target = companion.target := by
  cases original with
  | elimination _ => exact False.elim beta
  | computation original =>
    cases companion with
    | elimination companion =>
      exact congrArg (fun inputs => inputs.motiveJudgement.family.family.total)
        (SignatureBasedJReplay.Inputs.unique registry environment external full supplier adapter original.inputs companion.inputs)

variable (runtime : Runtime sites environment external full supplier adapter X) (original : runtime.Readings)

/-- The generated companion inherits the original valuation, tuple,
and projection of the checked beta motive. -/
def companionRuntime :
    Runtime (withCompanions sites) environment external full supplier adapter X where
  locals := companionLocals sites runtime.locals
  Parameter
    | .inl position => runtime.Parameter position
    | .inr position => runtime.Parameter position.val
  point
    | .inl position, point => runtime.point position point
    | .inr position, point => runtime.point position.val point
  inputs
    | .inl position, point => runtime.inputs position point
    | .inr position, point => runtime.inputs position.val point
  interpretation
    | .inl position, reading => runtime.interpretation position reading
    | .inr position, reading =>
      cast (congrArg (fun scope => Map scope (X.carrier (sites position.val).resultSort))
        (companion_target (original position.val) position.property reading))
        (runtime.interpretation position.val (original position.val))

variable (reflexive : ∀ position (code : Map (sites position).context russellUniverse.{u}),
    environment.localCompiler.identity.converts code code)
  (reflects : ∀ position (core : Synthesized (sites position).context),
    adapter.eraseCore (adapter.reflect core) = some core)

theorem companionRuntime_replay :
    (companionRuntime runtime original).check =
      some (withCompanionReadings sites runtime.locals original reflexive reflects) :=
  (companionRuntime runtime original).check_replay _

end Runtime

section InferredGuards

variable {J : SortCategory.{m,m}} {signature : InterleavedSignature J}
  {registry : HeadResolution.Registry signature}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj}
  {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains records}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget records (domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier registry environment Value}
  {root : SignatureCompleteTerms.Raw registry}
  (initial : State.{u} Value)

set_option hygiene false in
local notation "Adapter" => SignatureCompleteSignature.termAdapter environment.localCompiler.identity external

variable (rootRead : Reads registry environment external full supplier Adapter initial root)
  (selected : Address root → Prop)

set_option hygiene false in
local notation "Positions" => {address : Address root // selected address}

variable (request : ∀ address : Positions,
    Request (external := external) (full := full) supplier sorts Y VarLabel
      (pathState initial rootRead address.val) address.val.1)
  (checked : ∀ address : Positions, (request address).Checked)

set_option hygiene false in
local notation "Sites" => SignatureInferredComputationSemantics.generatedSites initial rootRead selected request checked

private theorem rawSlots_exact (position : BetaSites Sites) :
    ((Allocated.table (Token := Token) (withCompanions Sites)).rawLayout
      (Allocated.rawOp (withCompanions Sites) (generatedPair Sites position).beta)).Slot =
    (((checked position.val).trace.parameters.emit (Token := Token) (Sites position.val).resultToken
      (Sites position.val).degree).layout .empty
      ((checked position.val).trace.parameters.rawChoice (Sites position.val).resultToken (Sites position.val).degree)).Slot := by
  rw [generated_beta]
  rfl

private def retypeNames {old new : Type m} (same : old = new)
    (names : Names VarLabel new) (spelling : ∀ slot : new, {name : VarLabel // names.denotes name slot}) :
    (nameTable : Names VarLabel old) × (∀ slot : old, {name : VarLabel // nameTable.denotes name slot}) := by
  cases same
  exact ⟨names, spelling⟩

/-- The guarded body receives the inferred raw names and the original
printed token for each slot of the generated beta operation. -/
noncomputable def inferredNames (position : BetaSites Sites) :
    NamesAtBeta (Token := Token) (withCompanions Sites) (generatedPair Sites position) :=
  let site := Sites position.val
  let actual := checked position.val
  let spellings := retypeNames (rawSlots_exact (Token := Token) initial rootRead selected request checked position)
    (actual.trace.emittedNames site.resultToken site.degree)
    (actual.emittedToken site.resultToken site.degree)
  ⟨spellings.1, spellings.2⟩

noncomputable def lowerBody :=
  SignatureGeneratedComputationGuards.body (Token := Token) (withCompanions Sites)
    (generatedPair Sites) (inferredNames initial rootRead selected request checked)

variable (provided : ∀ address : Positions, (request address).ProvidesInputs)
  (reflexive : ∀ address (code : Map (Sites address).context russellUniverse.{u}),
    environment.localCompiler.identity.converts code code)

set_option hygiene false in
local notation "InitialRuntime" =>
  SignatureInferredComputationSemantics.chartRuntime initial rootRead selected request checked provided

noncomputable def runtimeAtChart : Runtime (withCompanions Sites) environment external full supplier Adapter Y :=
  companionRuntime InitialRuntime (fun position => (checked position).reading)

theorem lowerBody_accepted (sortEq : DecidableEq J.Obj) :
    (Independent.AppendConstruction.AdaptiveSequential.check
      (lowerBody (Token := Token) initial rootRead selected request checked) C sorts sortEq).isSome :=
  SignatureGeneratedComputationGuards.compile_success (withCompanions Sites) (generatedPair Sites)
    (inferredNames initial rootRead selected request checked) C sortEq

include reflexive in
private theorem runtimeAtChart_ready :
    (runtimeAtChart initial rootRead selected request checked provided).check.isSome :=
  Option.isSome_of_eq_some (companionRuntime_replay InitialRuntime
    (fun position => (checked position).reading) reflexive (fun _ _ => rfl))

include reflexive in
/-- A batch with inferred names, operands, and result projections
passes the actual compiler for the generated lower-face presentation. -/
theorem compiledInferred (sortEq : DecidableEq J.Obj) :
    ((runtimeAtChart initial rootRead selected request checked provided).compile
      (lowerBody (Token := Token) initial rootRead selected request checked) sortEq).isSome := by
  let merged := runtimeAtChart initial rootRead selected request checked provided
  exact (merged.compile_iff _ sortEq).mpr
    ⟨lowerBody_accepted (Token := Token) initial rootRead selected request checked sortEq,
      merged.check_iff.mp (runtimeAtChart_ready initial rootRead selected request checked provided reflexive)⟩

variable (methods : ∀ position : BetaSites Sites,
  SignatureGeneratedComputationGuards.UpperMethod (Token := Token) (withCompanions Sites)
    (generatedPair Sites position) (inferredNames initial rootRead selected request checked position))

noncomputable def signedBody :=
  SignatureGeneratedComputationGuards.signedBody (Token := Token) (withCompanions Sites)
    (generatedPair Sites) (inferredNames initial rootRead selected request checked) methods

include reflexive in
/-- A checked symbolic embedding of the original method also supplies
the upper face. Both signed clauses reach the actual adaptive output. -/
theorem compiledInferredSigned (sortEq : DecidableEq J.Obj) :
    ((runtimeAtChart initial rootRead selected request checked provided).compile
      (signedBody initial rootRead selected request checked methods) sortEq).isSome := by
  let merged := runtimeAtChart initial rootRead selected request checked provided
  exact (merged.compile_iff _ sortEq).mpr
    ⟨SignatureGeneratedComputationGuards.compileSigned_success (withCompanions Sites) (generatedPair Sites)
      (inferredNames initial rootRead selected request checked) C sortEq methods,
      merged.check_iff.mp (runtimeAtChart_ready initial rootRead selected request checked provided reflexive)⟩

end InferredGuards

end NatCubical.Glue.Sections.SignatureInferredComputationAssembly
