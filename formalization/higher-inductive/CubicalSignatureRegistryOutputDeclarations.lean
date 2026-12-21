import CubicalSignatureOutputAwareDeclarations
import CubicalSignatureRegistrySourceReplay

namespace NatCubical.Glue.Sections.SignatureRegistryOutputDeclarations

open PrincipalMatching PrincipalMatching.DecodedConstructors
open SignatureIdentityCompiler (Context)
open SignatureLexicalTypeClosure (TypeForm Value)
open SignatureCompleteSignature (Locals TypeHost termAdapter declarationHost)
open SignatureCompleteTerms (Raw Supplier OutputReader)
open SignatureDeclarationTelescope (Telescope)
open SignatureUnifiedSurface (InfinitaryEnvironment)
open SignatureOutputAwareDeclarations (fullHostWithOutput)
open SignatureRegistrySourceReplay (RegistryEmbedding OutputReplay elaborateWithOutput_replays translate translateType)
open LedgerIteration

universe m u

variable {J : SortCategory.{m,m}} {first next : InterleavedSignature J}
  {early : HeadResolution.Registry first} {later : HeadResolution.Registry next}
  (embed : RegistryEmbedding early later)
  {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {oldDomains : Signature.Domains first.lower} {newDomains : Signature.Domains next.lower} {Y : Diagram.{m,m,m} J}
  {oldRows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (first.lower.profile C) Y}
  {newRows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (next.lower.profile C) Y}
  (oldEnv : InfinitaryEnvironment.{m,u} oldDomains oldRows)
  (newEnv : InfinitaryEnvironment.{m,u} newDomains newRows)
  (external : SignatureExternalProducts.Host.{u})
  (oldFull : FullTarget oldRows (oldDomains.templates C))
  (newFull : FullTarget newRows (newDomains.templates C))
  (oldSupply : Supplier early oldEnv Value) (newSupply : Supplier later newEnv Value)
  {before : OutputReader oldEnv Value} {after : OutputReader newEnv Value}
  (agrees : OutputReplay embed oldEnv newEnv oldSupply newSupply before after)

set_option hygiene false in
local notation "OldHost" => fullHostWithOutput early oldEnv external oldFull oldSupply before

set_option hygiene false in
local notation "NewHost" => fullHostWithOutput later newEnv external newFull newSupply after

include agrees in
/-- The actual lexical term readers agree after translating the source.
    The output observation law is at the chosen aligned certificates. -/
theorem term_replays {Γ : Context.{u}} (locals : Locals Γ) (source : Raw early) :
    (OldHost).term Γ locals source = (NewHost).term Γ locals (translate embed source) := by
  have sameAdapter :
      termAdapter oldEnv.localCompiler.identity external = termAdapter newEnv.localCompiler.identity external :=
    congrArg (fun identity => termAdapter identity external) agrees.identity
  unfold fullHostWithOutput
  dsimp only
  rw [← sameAdapter]
  exact elaborateWithOutput_replays embed oldEnv newEnv external oldFull newFull oldSupply newSupply
    (termAdapter oldEnv.localCompiler.identity external) agrees source Γ locals

include agrees in
theorem code_replays {Γ : Context.{u}} (locals : Locals Γ) (source : Raw early) :
    (OldHost).code Γ locals source = (NewHost).code Γ locals (translate embed source) := by
  unfold TypeHost.code
  rw [term_replays embed oldEnv newEnv external oldFull newFull oldSupply newSupply agrees locals source]

include agrees in
/-- The output-aware native type reader preserves the actual selected
    formation across registry widening, through all actual binders. -/
theorem type_elaborates_replays (written : SignatureLargeFormations.Raw (Raw early)) :
    ∀ (Γ : Context.{u}) (locals : Locals Γ),
      SignatureCompleteSignature.Types.elaborate OldHost Γ locals written =
        SignatureCompleteSignature.Types.elaborate NewHost Γ locals (translateType embed written) := by
  have codeReplay (Γ : Context.{u}) (locals : Locals Γ) (source : Raw early) :=
    code_replays embed oldEnv newEnv external oldFull newFull oldSupply newSupply agrees locals source
  induction written with
  | typeUniverse => intro Γ locals; rfl
  | decode code => intro Γ locals; simp only [translateType, SignatureCompleteSignature.Types.elaborate, codeReplay]
  | codeIdentity first next => intro Γ locals; simp only [translateType, SignatureCompleteSignature.Types.elaborate, codeReplay]
  | inductiveProduct domain body ih =>
    intro Γ locals
    simp only [translateType, SignatureCompleteSignature.Types.elaborate, codeReplay, ih]
  | externalProduct token body ih =>
    intro Γ locals
    cases read : external.domain Γ token with
    | none => simp only [SignatureCompleteSignature.Types.elaborate, translateType, fullHostWithOutput, read]
    | some domain =>
      simp only [SignatureCompleteSignature.Types.elaborate, translateType, fullHostWithOutput, read]
      exact congrArg (Option.map (TypeForm.externalProduct domain)) (ih domain.family.total _)

include agrees in
theorem type_derives_replays {Γ : Context.{u}} {locals : Locals Γ}
    {written : SignatureLargeFormations.Raw (Raw early)} {formed : TypeForm Γ} :
    SignatureCompleteSignature.Types.Derives OldHost Γ locals written formed ↔
      SignatureCompleteSignature.Types.Derives NewHost Γ locals (translateType embed written) formed := by
  rw [← SignatureCompleteSignature.Types.elaborate_iff OldHost,
    ← SignatureCompleteSignature.Types.elaborate_iff NewHost,
    type_elaborates_replays embed oldEnv newEnv external oldFull newFull oldSupply newSupply agrees]

include agrees in
/-- Translate every written declaration without changing the checked
    dependent telescope or any intermediate lexical binding. -/
theorem declarations_elaborate_replays (written : List (SignatureLargeFormations.Raw (Raw early))) :
    ∀ (Γ : Context.{u}) (locals : Locals Γ),
      SignatureCompleteSignature.elaborate OldHost Γ locals written =
        SignatureCompleteSignature.elaborate NewHost Γ locals (written.map (translateType embed)) := by
  have replay := type_elaborates_replays embed oldEnv newEnv external oldFull newFull oldSupply newSupply agrees
  unfold SignatureCompleteSignature.elaborate
  induction written with
  | nil => intro Γ locals; rfl
  | cons current rest ih =>
    intro Γ locals
    have field : (declarationHost OldHost).read Γ locals current =
        (declarationHost NewHost).read Γ locals (translateType embed current) :=
      congrArg (Option.map (SignatureCompleteSignature.bind locals)) (replay current Γ locals)
    change ((declarationHost OldHost).read Γ locals current).bind
        (fun step => (SignatureDeclarationTelescope.elaborate (declarationHost OldHost) step.formation.total step.locals rest).bind
          (fun tail => some (Telescope.extend step tail))) =
      ((declarationHost NewHost).read Γ locals (translateType embed current)).bind
        (fun step => (SignatureDeclarationTelescope.elaborate (declarationHost NewHost) step.formation.total step.locals
          (rest.map (translateType embed))).bind (fun tail => some (Telescope.extend step tail)))
    rw [field]
    apply Option.bind_congr
    intro step _
    exact congrArg (fun tail => tail.bind (fun checked => some (Telescope.extend step checked)))
      (ih step.formation.total step.locals)

include agrees in
theorem declarations_derives_replays {Γ : Context.{u}} {locals : Locals Γ}
    {written : List (SignatureLargeFormations.Raw (Raw early))} {checked : Telescope Locals Γ} :
    SignatureDeclarationTelescope.Derives (SignatureCompleteSignature.DeclarationRule OldHost) Γ locals written checked ↔
      SignatureDeclarationTelescope.Derives (SignatureCompleteSignature.DeclarationRule NewHost)
        Γ locals (written.map (translateType embed)) checked := by
  rw [← SignatureCompleteSignature.elaborate_iff OldHost, ← SignatureCompleteSignature.elaborate_iff NewHost,
    declarations_elaborate_replays embed oldEnv newEnv external oldFull newFull oldSupply newSupply agrees]

end NatCubical.Glue.Sections.SignatureRegistryOutputDeclarations
