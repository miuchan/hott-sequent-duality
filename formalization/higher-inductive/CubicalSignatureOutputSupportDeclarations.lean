import CubicalSignatureOutputAwareDeclarations
import CubicalSignatureRecursiveOutputSupport

namespace NatCubical.Glue.Sections.SignatureOutputSupportDeclarations

open PrincipalMatching PrincipalMatching.DecodedConstructors
open PrincipalMatching.DecodedConstructors.DeclarativeRaw.Named (Names)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction
open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureCompleteSignature (TypeHost Locals fullHost termAdapter)
open SignatureLexicalTypeClosure (TypeForm Value)
open SignatureCompleteTerms (Raw Supplier OutputReader ordinaryOutput elaborateWithOutput_ordinary_on_support)
open SignatureNestedInfinitary (Attempts NodeCertificate)
open SignatureUnifiedSurface (InfinitaryEnvironment)
open SignatureOutputAwareDeclarations
open SignatureLexicalGuardCertification (Declaration Trace Checked Lowerer)
open SignatureDeclarationTelescope (Telescope)
open LedgerIteration

universe u m w

noncomputable section

variable {J : SortCategory.{m,m}} {signature : InterleavedSignature J}
  {registry : HeadResolution.Registry signature}

/-- Select the output operations admitted for a code expression at
    an actual lexical occurrence. Its recursive reads may enter
    further contexts, including opened motives. -/
abbrev Support (registry : HeadResolution.Registry signature) :=
  (Γ : Context.{u}) → Locals Γ → Raw registry → signature.lower.Operation → Prop

section Usage

variable (support : Support.{u,m} registry) {old : TypeHost.{u,m} (Raw registry)}

/-- Independent usage evidence for every code premise of a checked
    type. The recursive rules use the original opened contexts. -/
inductive TypeUses : ∀ {Γ : Context.{u}} {locals : Locals Γ} {written : SignatureLargeFormations.Raw (Raw registry)}
    {formed : TypeForm Γ}, SignatureCompleteSignature.Types.Derives old Γ locals written formed → Prop where
  | universeType (Γ : Context.{u}) (locals : Locals Γ) : TypeUses (.universeType Γ locals)
  | decode {Γ : Context.{u}} {locals : Locals Γ} {term : Raw registry} {code : Term Γ russellUniverse.{u}}
      {read : old.code Γ locals term = some code} :
      term.UsesOutputOperations (support Γ locals term) → TypeUses (.decode read)
  | identity {Γ : Context.{u}} {locals : Locals Γ} {first last : Raw registry} {a b : Term Γ russellUniverse.{u}}
      {left : old.code Γ locals first = some a} {right : old.code Γ locals last = some b} :
      first.UsesOutputOperations (support Γ locals first) → last.UsesOutputOperations (support Γ locals last) →
      TypeUses (.identity left right)
  | positive {Γ : Context.{u}} {locals : Locals Γ} {term : Raw registry}
      {body : SignatureLargeFormations.Raw (Raw registry)} {code : Term Γ russellUniverse.{u}}
      {read : old.code Γ locals term = some code} {codomain : TypeForm (Russell.decodeFibrant code.name).family.total}
      {tail : SignatureCompleteSignature.Types.Derives old (Russell.decodeFibrant code.name).family.total
        (SignatureCompleteSignature.extendDecoded code locals) body codomain} :
      term.UsesOutputOperations (support Γ locals term) → TypeUses tail → TypeUses (.inductiveProduct read tail)
  | external {Γ : Context.{u}} {locals : Locals Γ} {token : Nat}
      {body : SignatureLargeFormations.Raw (Raw registry)} {domain : Fibrant.{u+1,u} Γ}
      {read : old.external Γ token = some domain} {codomain : TypeForm domain.family.total}
      {tail : SignatureCompleteSignature.Types.Derives old domain.family.total
        (locals.map (Value.weaken domain.family.projection)) body codomain} :
      TypeUses tail → TypeUses (.externalProduct read tail)

variable {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {Binder : Type w} {lower : Lowerer.{u} C sorts sortEq VarLabel Token (Raw registry) Binder}

set_option hygiene false in
local notation "Stage" => AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq

/-- At each actual checked declaration the usage evidence concerns
    only that field's typed code premises. -/
def TraceUses : ∀ {Γ : Context.{u}} {locals : Locals Γ} {earlier : Stage}
    {written : List (Declaration (Raw registry) Binder)} {telescope : Telescope Locals Γ} {terminal : Stage},
    Trace old lower Γ locals earlier written telescope terminal → Prop
  | _, _, _, _, _, _, .empty => True
  | _, _, _, _, _, _, .extend _ formation _ _ _ rest => TypeUses support formation ∧ TraceUses rest

/-- The structural usage check is precisely the usage certificate
    at every actual entry of the accepted trace. -/
theorem traceUses_iff_entries {Γ : Context.{u}} {locals : Locals Γ} {earlier : Stage}
    {written : List (Declaration (Raw registry) Binder)} {telescope : Telescope Locals Γ} {terminal : Stage}
    (original : Trace old lower Γ locals earlier written telescope terminal) :
    TraceUses support original ↔ ∀ position : Fin written.length, TypeUses support (original.entry position).formation := by
  induction original with
  | empty =>
    exact ⟨fun _ position => Fin.elim0 position, fun _ => trivial⟩
  | extend _ _ _ _ _ _ ih =>
    constructor
    · intro enabled position
      refine Fin.cases enabled.1 (fun later => ?_) position
      exact (ih.mp enabled.2) later
    · intro all
      exact ⟨all 0, ih.mpr (fun later => all later.succ)⟩

end Usage

section Ordinary

variable {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J} (registry : HeadResolution.Registry signature)
  {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  (environment : InfinitaryEnvironment.{m,u} domains rows)
  (external : SignatureExternalProducts.Host.{u}) (full : FullTarget rows (domains.templates C))
  (supplier : Supplier registry environment Value) (output : OutputReader environment Value)
  (support : Support.{u,m} registry)

set_option hygiene false in
local notation "ActualAdapter" => termAdapter environment.localCompiler.identity external
set_option hygiene false in
local notation "OldHost" => fullHost registry environment external full supplier
set_option hygiene false in
local notation "NewHost" => fullHostWithOutput registry environment external full supplier output

/-- The policy agrees with ordinary naming at certified calls of the
    used operations. Agreement is required for their recursive contexts
    as well as the outer context of each written code premise. -/
abbrev OrdinaryOn : Prop :=
  ∀ (Γ : Context.{u}) (locals : Locals Γ) (source : Raw registry)
    {site : Context.{u}} {op : signature.lower.Operation} {children : Attempts site op}
    (cert : NodeCertificate environment children),
    support Γ locals source op → output cert = ordinaryOutput environment full ActualAdapter cert

variable (agrees : OrdinaryOn registry environment external full output support)

include agrees

theorem code_ordinary {Γ : Context.{u}} (locals : Locals Γ) (source : Raw registry)
    (used : source.UsesOutputOperations (support Γ locals source)) :
    (NewHost).code Γ locals source = (OldHost).code Γ locals source := by
  have term : (NewHost).term Γ locals source = (OldHost).term Γ locals source :=
    elaborateWithOutput_ordinary_on_support environment external full supplier ActualAdapter
      (agrees Γ locals source) source used Γ locals
  unfold TypeHost.code
  rw [term]

/-- Usage evidence supplies every primitive equality requested by the
    output-aware type agreement, including the exact opened binder. -/
theorem typeAgreement_of_use
    {Γ : Context.{u}} {locals : Locals Γ} {written : SignatureLargeFormations.Raw (Raw registry)} {formed : TypeForm Γ}
    {original : SignatureCompleteSignature.Types.Derives OldHost Γ locals written formed}
    (used : TypeUses support original) :
    TypeAgreement NewHost original := by
  induction used with
  | universeType => exact .universeType _ _
  | @decode Γ locals term code read used =>
    exact .decode (read := read) ((code_ordinary registry environment external full supplier output support agrees locals term used).trans read)
  | @identity Γ locals first last a b left right usedLeft usedRight =>
    exact .identity (left := left) (right := right)
      ((code_ordinary registry environment external full supplier output support agrees locals first usedLeft).trans left)
      ((code_ordinary registry environment external full supplier output support agrees locals last usedRight).trans right)
  | @positive Γ locals term _ code read _ _ usedDomain _ body =>
    exact .positive (read := read)
      ((code_ordinary registry environment external full supplier output support agrees locals term usedDomain).trans read) body
  | @external _ _ _ _ _ read _ _ _ body =>
    exact .external (read := read) read body

variable {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {Binder : Type w} {lower : Lowerer.{u} C sorts sortEq VarLabel Token (Raw registry) Binder}

set_option hygiene false in
local notation "Stage" => AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq

theorem traceAgreement_of_use
    {Γ : Context.{u}} {locals : Locals Γ} {earlier : Stage}
    {written : List (Declaration (Raw registry) Binder)} {telescope : Telescope Locals Γ} {terminal : Stage}
    (original : Trace OldHost lower Γ locals earlier written telescope terminal)
    (used : TraceUses support original) : TraceAgreement NewHost original := by
  revert used
  induction original with
  | empty => intro _; exact trivial
  | extend _ _ _ _ _ _ tail =>
    intro used
    exact ⟨typeAgreement_of_use registry environment external full supplier output support agrees used.1, tail used.2⟩

variable {Γ : Context.{u}} {locals : Locals Γ} {earlier : Stage} {written : List (Declaration (Raw registry) Binder)}
  (original : Checked OldHost lower Γ locals earlier written) (used : TraceUses support original.trace)

include used in
/-- Recheck the old telescope with the scoped support certificate and
    obtain precisely its original native lexical extensions. -/
theorem telescope_replays :
    SignatureCompleteSignature.elaborate NewHost Γ locals (written.map Declaration.type) = some original.telescope :=
  (rehostChecked NewHost original
    (traceAgreement_of_use registry environment external full supplier output support agrees original.trace used)).lexical_replay

/-- Rehosting preserves the actual raw append chain and the old
    free model. No term-result equality is supplied at a code leaf. -/
theorem compilesFree_on_support {X : Diagram.{m,m,m} J} (seed : earlier.Rows X) :
    let compatible := traceAgreement_of_use registry environment external full supplier output support agrees original.trace used
    SignatureLexicalGuardCertification.compileFree NewHost lower Γ locals earlier written seed =
      some ⟨rehostChecked NewHost original compatible, original.freeModel seed⟩ :=
  rehost_compilesFree NewHost original
    (traceAgreement_of_use registry environment external full supplier output support agrees original.trace used) seed

end Ordinary

end

end NatCubical.Glue.Sections.SignatureOutputSupportDeclarations
