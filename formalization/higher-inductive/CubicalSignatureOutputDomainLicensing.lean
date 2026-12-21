import CubicalSignatureInferredDomainGuards
import CubicalSignatureOutputGuardAssembly

namespace NatCubical.Glue.Sections.SignatureInferredDomainGuards

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureLexicalTypeClosure (Value)
open SignatureSurface (Synthesized)
open SignatureInferredParameters (Labels Classifies PrefixState Trace)
open PrincipalMatching PrincipalMatching.DecodedConstructors
open PrincipalMatching.DecodedConstructors.ProfileCompiler
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent
open DeclarativeRaw.Named (Names)

universe m u

variable {J : SortCategory.{m,m}} {SortLabel VarLabel Token Root RootLabel : Type m}
  {table : Table SortLabel VarLabel Token Root RootLabel} {Γ : Context.{u}}
  {sorts : Names SortLabel J.Obj} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  (header : Table.Checked sorts table) (domains : Signature.Domains header.signature)
  (reifies : Reifies (J := J) table Γ)
  {labels : Labels VarLabel} {classifies : Classifies (J := J) (SortLabel := SortLabel) (VarLabel := VarLabel) Γ}
  {keep : Nat → Synthesized Γ → Bool} {locals : List (Value Γ)}

/-- Each field chosen from the reifier has a scoped reading and a license
    whenever its actual preceding parameter context is available. -/
def LicensedFields : Prop :=
  ∀ (scope : PrefixState J VarLabel) (index : Nat) (value : Value Γ) (core : Synthesized Γ)
    (profile : J.Obj × Nat) (field : Field table profile),
    reifies scope index value core profile field →
      ∀ before : Signature.Context header.signature scope.prior.arity,
        ∃ checked : field.Scoped header scope, field.Licensed (C := C) header domains scope before checked

/-- A field can be absent or can read a named slot of the earlier prefix. -/
inductive Field.IsFreeOrEarlier (scope : PrefixState J VarLabel) {profile : J.Obj × Nat} :
    Field table profile → Prop where
  | free : Field.IsFreeOrEarlier scope .free
  | earlier (slot : scope.prior.arity.scope.Variable) (token : VarLabel)
      (named : (prefixNames scope).denotes token slot)
      (project : J.Hom profile.1 (scope.prior.arity.scope.sort slot))
      (restriction : CubeSub profile.2 (scope.prior.arity.scope.cube slot)) :
      Field.IsFreeOrEarlier scope (Field.fromEarlier (table := table) scope slot token project restriction)

theorem licensedFields_of_freeOrEarlier
    (supported : ∀ scope index value core profile (field : Field table profile),
      reifies scope index value core profile field → field.IsFreeOrEarlier scope) :
    LicensedFields (C := C) header domains reifies := by
  intro scope index value core profile field chosen before
  cases supported scope index value core profile field chosen with
  | free => exact ⟨Field.freeScoped header scope, Field.free_licensed header domains scope before⟩
  | earlier slot token name project restrict =>
    exact ⟨Field.earlierScoped header scope slot token project restrict name,
      Field.earlier_licensed header domains scope slot token project restrict name before⟩

namespace Plan

theorem pointwise_exists {scope : PrefixState J VarLabel} {indices : List Nat}
    {trace : Trace labels sorts classifies keep locals scope indices} (plan : Plan reifies trace)
    (licensed : LicensedFields (C := C) header domains reifies)
    (before : Signature.Context header.signature scope.prior.arity) :
    ∃ final, plan.Pointwise (C := C) header domains before final := by
  induction plan with
  | done => exact ⟨before, rfl⟩
  | erased _ ih => exact ih before
  | omitted _ ih => exact ih before
  | @retained scope index previous value found core read retain chosen trace selection tail ih =>
    obtain ⟨field, proof⟩ := licensed scope index value core _ selection.val selection.property.1 before
    obtain ⟨final, accepted⟩ := ih (.extend before (fun _ => field.decoded))
    exact ⟨final, field, proof, accepted⟩

/-- The named domain checker fixes the final context of the pointwise
    derivation over the same prefix. -/
theorem pointwise_of_named {scope : PrefixState J VarLabel} {indices : List Nat}
    {trace : Trace labels sorts classifies keep locals scope indices} (plan : Plan reifies trace)
    (licensed : LicensedFields (C := C) header domains reifies) (sortEq : DecidableEq J.Obj)
    (before : Signature.Context header.signature scope.prior.arity)
    (prior : DeclarativeRaw.Named.Telescope VarLabel header.names scope.prior.arity)
    (reading : prior.Reads before) (allowed : AdaptiveGuards.PrefixReads (C := C) domains before)
    (actual : (plan.named header prior).Checked) :
    plan.Pointwise (C := C) header domains before actual.context := by
  obtain ⟨proposed, proved⟩ := pointwise_exists header domains reifies plan licensed before
  let constructed : (plan.named header prior).Checked :=
    ⟨proposed, (plan.pointwise_sound header domains prior before proposed reading allowed proved).1⟩
  have same := plan.contexts_agree header sortEq prior constructed actual
  change proposed = actual.context at same
  exact same ▸ proved

theorem pointwise_from_empty {indices : List Nat}
    {trace : Trace labels sorts classifies keep locals (PrefixState.empty (J := J) (VarLabel := VarLabel)) indices}
    (plan : Plan reifies trace) (licensed : LicensedFields (C := C) header domains reifies)
    (sortEq : DecidableEq J.Obj) (actual : (plan.named header .empty).Checked) :
    plan.Pointwise (C := C) header domains .empty actual.context :=
  pointwise_of_named header domains reifies plan licensed sortEq .empty .empty .empty True.intro actual

end Plan

end NatCubical.Glue.Sections.SignatureInferredDomainGuards

namespace NatCubical.Glue.Sections.SignatureOutputGuardAssembly

open SignatureIdentityCompiler (Context)
open SignatureLexicalTypeClosure (Value)
open SignatureComputationScopes (State)
open SignatureGeneratedComputations
open SignatureOutputInferredSites (Request)
open SignatureInferredDomainGuards (LicensedFields)
open SignatureAppendedDomainAssembly (JoinedHeader)
open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open DeclarativeRaw.Named (Names)
open LedgerIteration

noncomputable section

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Index : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {signature : InterleavedSignature J} {registry : HeadResolution.Registry signature}
  {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains rows}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget rows (domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier registry environment Value}
  {output : SignatureCompleteTerms.OutputReader environment Value}
  (earlier : AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq)
  (scope : Index → State.{u} Value) {source : Index → Occurrence registry}
  (readings : ∀ position, ReadingWithOutput environment external full supplier
    (SignatureCompleteSignature.termAdapter environment.localCompiler.identity external) output
    (scope position).locals (source position))
  (requests : ∀ position, Request sorts Y VarLabel (scope position) (readings position))
  (checked : ∀ position, (requests position).Checked)
  (reifies : Reification earlier scope readings requests checked)
  (plans : Plans earlier scope readings requests checked reifies)
  (methods : ∀ position, Method earlier scope readings requests checked position)
  (named : NamedPlans earlier scope readings requests checked reifies plans)

set_option hygiene false in
local notation "Expanded" => expanded scope readings requests checked

set_option hygiene false in
local notation "Joined" => JoinedHeader earlier Expanded

set_option hygiene false in
local notation "Scoped" => joinedScope earlier scope readings requests checked reifies plans methods named

set_option hygiene false in
local notation "DomainsRead" => domainsRead earlier scope readings requests checked reifies plans methods named

private def moveNamed {sig : Signature J} {Label : Type m} {head : Names Label sig.Operation}
    {first next : Arity J} (same : first = next) {raw : DeclarativeRaw.Named.Telescope VarLabel head first}
    (read : raw.Checked) : DeclarativeRaw.Named.Telescope.Checked (same ▸ raw) := by
  subst next
  exact read

private theorem moveNamed_context {sig : Signature J} {Label : Type m} {head : Names Label sig.Operation}
    {first next : Arity J} (same : first = next) {raw : DeclarativeRaw.Named.Telescope VarLabel head first}
    (read : raw.Checked) : (same.symm ▸ (moveNamed same read).context : Signature.Context sig first) = read.context := by
  cases same
  rfl

/-- Field licenses for the reifier assemble into a proof at the original
    site's actual checked context in the widened header. -/
theorem pointwise_of_licensedFields (position : Index)
    (licensed : LicensedFields (C := C) Joined (Scoped).domains (reifies position)) :
    PointwisePrefix earlier scope readings requests checked reifies plans methods named
      (Allocated.op Expanded (.inl position)) := by
  have proof := SignatureInferredDomainGuards.Plan.pointwise_from_empty Joined (Scoped).domains
    (reifies position) (plans position) licensed sortEq (named (.inl position))
  let agreed : (checked position).trace.parameters.inputs =
      ((Joined).signature.head (Allocated.appendedOp Expanded earlier.compiled.headers (.inl position))).inputs :=
    (congrArg Head.inputs (Allocated.appended_head_exact (Token := Token) Expanded
      earlier.compiled.headers (.inl position))).symm
  have same := moveNamed_context agreed (named (.inl position))
  change (plans position).Pointwise Joined (Scoped).domains .empty
      (agreed.symm ▸ (moveNamed agreed (named (.inl position))).context)
  rw [same]
  exact proof

theorem pointwise_of_freeOrEarlier (position : Index)
    (supported : ∀ prior index value core profile field,
      reifies position prior index value core profile field → field.IsFreeOrEarlier prior) :
    PointwisePrefix earlier scope readings requests checked reifies plans methods named
      (Allocated.op Expanded (.inl position)) :=
  pointwise_of_licensedFields earlier scope readings requests checked reifies plans methods named position
    (SignatureInferredDomainGuards.licensedFields_of_freeOrEarlier Joined (Scoped).domains (reifies position) supported)

end

end NatCubical.Glue.Sections.SignatureOutputGuardAssembly
