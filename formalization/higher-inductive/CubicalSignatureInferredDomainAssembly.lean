import CubicalSignatureInferredDomainGuards
import CubicalSignatureDependentComputationGuards
import CubicalSignatureInferredComputationAssembly

namespace NatCubical.Glue.Sections.SignatureInferredDomainAssembly

open SignatureIdentityCompiler SignatureSurface
open SignatureLexicalTypeClosure (Value)
open SignatureComputationScopes (State Reads)
open SignatureGeneratedComputations
open SignatureInferredComputationSemantics (Request generatedSites)
open SignatureInferredComputationAssembly (BetaSites generatedPair generated_beta generated_companion inferredNames)
open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent
open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)
open LedgerIteration

universe m u

variable {J : SortCategory.{m,m}} {signature : InterleavedSignature J}
  {registry : HeadResolution.Registry signature}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj}

private theorem rawChoice_unique {Scope : Type m} {prior : Prefix J Scope}
    (parameters : Parameters (VarLabel := VarLabel) sorts prior)
    (label : SortLabel) (degree : Nat)
    (choice : (parameters.emit (Token := Token) label degree).Choice) :
    parameters.rawChoice (Token := Token) label degree = choice := by
  induction parameters with
  | stop =>
    cases choice
    rfl
  | extend _ _ _ _ _ ih => exact ih choice

private theorem raw_canonical {Index : Type m} (sites : Index → Site.{m,u} (VarLabel := VarLabel) sorts registry)
    (op : (Allocated.table (Token := Token) sites).RawOperation) : Allocated.rawOp sites op.1 = op := by
  rcases op with ⟨position, choice⟩
  exact congrArg (Sigma.mk position)
    (rawChoice_unique (sites position).parameters (sites position).resultToken (sites position).degree choice)

private theorem lower_congr {Root Label : Type m} {table : Table SortLabel VarLabel Token Root Label}
    (header : Table.Checked sorts table) (sortEq : DecidableEq J.Obj)
    {raw nextRaw : Layout.{m}} {arity nextArity : Arity J}
    (layoutEq : raw = nextRaw) (arityEq : arity = nextArity)
    (fit : Layout.Fits J raw arity) (nextFit : Layout.Fits J nextRaw nextArity)
    (source : Independent.Domains (J := J) table raw)
    (named : DeclarativeRaw.Named.Telescope VarLabel header.names arity)
    (reads : source.lower header sortEq Assembly.classical fit = some named) :
    Independent.Domains.lower header sortEq Assembly.classical nextFit (layoutEq ▸ source) = some (arityEq ▸ named) := by
  subst nextRaw
  subst nextArity
  obtain rfl : nextFit = fit := Subsingleton.elim _ _
  exact reads

variable {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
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
local notation "Sites" => generatedSites initial rootRead selected request checked
set_option hygiene false in
local notation "Expanded" => withCompanions Sites
set_option hygiene false in
local notation "TableOf" => Allocated.table (Token := Token) Expanded
set_option hygiene false in
local notation "Headers" => Allocated.checked (Token := Token) Expanded

variable (reifies : ∀ address : Positions,
    SignatureInferredDomainGuards.Reifies (TableOf) (pathState initial rootRead address.val).context)
  (plans : ∀ address : Positions, SignatureInferredDomainGuards.Plan (reifies address) (checked address).trace)

/-- Both copies of the source site use the same inferred domain plan,
with their result dimensions inferred by the original occurrences. -/
noncomputable def rawAt (tag : CompanionAddresses Sites) :
    Independent.Domains (J := J) (TableOf) ((TableOf).rawLayout (Allocated.rawOp Expanded tag)) := by
  cases tag with
  | inl address =>
    exact (plans address).emit (Sites address).resultToken (Sites address).degree .empty .empty
  | inr address =>
    exact (plans address.val).emit (Expanded (.inr address)).resultToken (Expanded (.inr address)).degree .empty .empty

noncomputable def rawDomains : SignatureDependentComputationGuards.RawDomains (Token := Token) Expanded :=
  fun op => cast (congrArg (fun raw => Independent.Domains (J := J) (TableOf) ((TableOf).rawLayout raw))
    (raw_canonical Expanded op)) (rawAt initial rootRead selected request checked reifies plans op.1)

private theorem rawDomains_at (tag : CompanionAddresses Sites) :
    rawDomains initial rootRead selected request checked reifies plans (Allocated.rawOp (Token := Token) Expanded tag) =
      rawAt initial rootRead selected request checked reifies plans tag := by
  unfold rawDomains
  rfl

private noncomputable def namedAt (tag : CompanionAddresses Sites) :
    DeclarativeRaw.Named.Telescope VarLabel (Headers).names (Expanded tag).parameters.inputs := by
  cases tag with
  | inl address => exact (plans address).named (Headers) .empty
  | inr address => exact (plans address.val).named (Headers) .empty

noncomputable def namedDomains (op : (Headers).signature.Operation) :
    DeclarativeRaw.Named.Telescope VarLabel (Headers).names ((Headers).signature.head op).inputs :=
  let describes := (congrArg (Headers).signature.head (Allocated.op_complete Expanded op)).symm.trans
    (Allocated.head_exact Expanded op.1)
  (congrArg Head.inputs describes).symm ▸ namedAt initial rootRead selected request checked reifies plans op.1

private theorem loweredAt (sortEq : DecidableEq J.Obj) (tag : CompanionAddresses Sites) :
    let op := Allocated.op (Token := Token) Expanded tag
    (rawDomains initial rootRead selected request checked reifies plans ((Headers).rawOperation op)).lower
      (Headers) sortEq Assembly.classical ((Headers).inputFit op) =
      some (namedDomains initial rootRead selected request checked reifies plans op) := by
  let op := Allocated.op (Token := Token) Expanded tag
  let arityEq := congrArg Head.inputs (Allocated.head_exact (Token := Token) Expanded tag)
  let rawEq := congrArg (Table.rawLayout (TableOf)) (Allocated.original_address (Token := Token) Expanded tag)
  let declared := namedAt initial rootRead selected request checked reifies plans tag
  let actual := rawAt (Token := Token) initial rootRead selected request checked reifies plans tag
  have reads :
      ∃ fit : Layout.Fits J ((TableOf).rawLayout (Allocated.rawOp Expanded tag)) (Expanded tag).parameters.inputs,
        actual.lower (Headers) sortEq Assembly.classical fit = some declared := by
    cases tag with
    | inl address =>
      exact ⟨_, (plans address).emit_lower (Headers) sortEq (Sites address).resultToken (Sites address).degree⟩
    | inr address =>
      exact ⟨_, (plans address.val).emit_lower (Headers) sortEq
        (Expanded (.inr address)).resultToken (Expanded (.inr address)).degree⟩
  obtain ⟨fit, read⟩ := reads
  have inputAgrees : rawEq.symm ▸ actual =
      rawDomains initial rootRead selected request checked reifies plans ((Headers).rawOperation op) := by
    apply Eq.symm
    have move : ∀ {raw : (TableOf).RawOperation} (same : raw = Allocated.rawOp Expanded tag),
      rawDomains initial rootRead selected request checked reifies plans raw =
        (congrArg (Table.rawLayout (TableOf)) same).symm ▸ actual := by
      intro raw same
      subst raw
      exact rawDomains_at initial rootRead selected request checked reifies plans tag
    exact move (Allocated.original_address Expanded tag)
  have transported := lower_congr (Headers) sortEq rawEq.symm arityEq.symm fit ((Headers).inputFit op) actual declared read
  rw [inputAgrees] at transported
  exact transported

/-- Every named argument telescope is exactly the reading of the raw
domains generated from the original inferred plan. -/
theorem lowered (sortEq : DecidableEq J.Obj) (op : (Headers).signature.Operation) :
    (rawDomains initial rootRead selected request checked reifies plans ((Headers).rawOperation op)).lower
      (Headers) sortEq Assembly.classical ((Headers).inputFit op) =
      some (namedDomains initial rootRead selected request checked reifies plans op) := by
  have exactOp := Allocated.op_complete Expanded op
  let law := fun operation : (Headers).signature.Operation =>
    (rawDomains initial rootRead selected request checked reifies plans ((Headers).rawOperation operation)).lower
      (Headers) sortEq Assembly.classical ((Headers).inputFit operation) =
      some (namedDomains initial rootRead selected request checked reifies plans operation)
  exact Eq.mp (congrArg law exactOp) (loweredAt initial rootRead selected request checked reifies plans sortEq op.1)

variable (planRead : ∀ address : Positions, ((plans address).named (Headers) .empty).Checked)

private def castRead {first next : Arity J} (equal : first = next)
    {named : DeclarativeRaw.Named.Telescope VarLabel (Headers).names first} (read : named.Checked) :
    DeclarativeRaw.Named.Telescope.Checked (equal ▸ named) := by
  subst next
  exact read

private theorem castRead_context {first next : Arity J} (equal : first = next)
    {named : DeclarativeRaw.Named.Telescope VarLabel (Headers).names first} (read : named.Checked) :
    (castRead (Token := Token) initial rootRead selected request checked equal read).context = equal ▸ read.context := by
  subst next
  rfl

private noncomputable def readAt (tag : CompanionAddresses Sites) :
    (namedAt initial rootRead selected request checked reifies plans tag).Checked := by
  cases tag with
  | inl address => exact planRead address
  | inr address => exact planRead address.val

/-- Only the named telescopes emitted by the inferred plans supply the
actual checked argument domains of the generated source. -/
noncomputable def domainRead (sortEq : DecidableEq J.Obj) :
    SignatureDependentComputationGuards.DomainRead Expanded sortEq
      (rawDomains (Token := Token) initial rootRead selected request checked reifies plans) where
  named := namedDomains initial rootRead selected request checked reifies plans
  lowered := lowered initial rootRead selected request checked reifies plans sortEq
  checked op :=
    let profile := (congrArg (Headers).signature.head (Allocated.op_complete Expanded op)).symm.trans
      (Allocated.head_exact Expanded op.1)
    castRead initial rootRead selected request checked (congrArg Head.inputs profile).symm
      (readAt initial rootRead selected request checked reifies plans planRead op.1)

private theorem same_named_cast {old new origin : Arity J}
    (fromOld : origin = old) (fromNew : origin = new) (same : old = new)
    (source : DeclarativeRaw.Named.Telescope VarLabel (Headers).names origin) :
    (same ▸ (fromOld ▸ source : DeclarativeRaw.Named.Telescope VarLabel (Headers).names old)) = (fromNew ▸ source) := by
  subst old
  subst new
  rfl

/-- The symbolic result rank disappears from the argument reader.
The two generated operations therefore have literally the same named
telescope after identifying their typed input arities. -/
theorem copied (sortEq : DecidableEq J.Obj) (position : BetaSites Sites) :
    SignatureDependentComputationGuards.Copied Expanded (generatedPair Sites position)
      (domainRead (Token := Token) initial rootRead selected request checked reifies plans planRead sortEq).decoded := by
  let pair := generatedPair Sites position
  let lower := Allocated.op (Token := Token) Expanded pair.companion
  let beta := Allocated.op (Token := Token) Expanded pair.beta
  let arguments := domainRead (Token := Token) initial rootRead selected request checked reifies plans planRead sortEq
  apply arguments.copied_of_named pair
  have same : ∀ (lower beta : (Headers).signature.Operation),
      lower = Allocated.op Expanded (.inr position) →
      beta = Allocated.op Expanded (.inl position.val) →
      ∀ equal : ((Headers).signature.head lower).inputs = ((Headers).signature.head beta).inputs,
      (equal ▸ namedDomains initial rootRead selected request checked reifies plans lower) =
        namedDomains initial rootRead selected request checked reifies plans beta := by
    rintro lower beta rfl rfl equal
    exact same_named_cast initial rootRead selected request checked _ _ equal ((plans position.val).named (Headers) .empty)
  exact same lower beta
    (congrArg (Allocated.op Expanded) (generated_companion Sites position))
    (congrArg (Allocated.op Expanded) (generated_beta Sites position)) (pair.inputEq (Token := Token))

private theorem prefix_cast {first next : Arity J} (equal : first = next)
    (arguments : Signature.Domains (Headers).signature)
    (context : Signature.Context (Headers).signature first)
    (license : AdaptiveGuards.PrefixReads (C := C) arguments context) :
    AdaptiveGuards.PrefixReads (C := C) arguments (equal ▸ context) := by
  subst next
  exact license

variable (sortEq : DecidableEq J.Obj)

set_option hygiene false in
local notation "Reading" => domainRead (Token := Token) initial rootRead selected request checked reifies plans planRead sortEq

variable (licensed : ∀ address : Positions,
  (plans address).Pointwise (C := C) (Headers) (Reading).decoded .empty (planRead address).context)

include licensed in
/-- The generated prefix checks follow from the separate checked
fields and their licenses in the actual earlier inferred contexts. -/
theorem prefixes (op : (Headers).signature.Operation) :
    AdaptiveGuards.PrefixReads (C := C) (Reading).decoded ((Reading).decoded.context op) := by
  let tag := op.1
  let profile := (congrArg (Headers).signature.head (Allocated.op_complete Expanded op)).symm.trans
    (Allocated.head_exact Expanded tag)
  let equal := (congrArg Head.inputs profile).symm
  have addressed : AdaptiveGuards.PrefixReads (C := C) (Reading).decoded
      (readAt initial rootRead selected request checked reifies plans planRead tag).context := by
    cases tag with
    | inl address =>
      exact ((plans address).pointwise_sound (Headers) (Reading).decoded .empty .empty _ .empty True.intro
        (licensed address)).2
    | inr address =>
      exact ((plans address.val).pointwise_sound (Headers) (Reading).decoded .empty .empty _ .empty True.intro
        (licensed address.val)).2
  change AdaptiveGuards.PrefixReads (C := C) (Reading).decoded
    (castRead initial rootRead selected request checked equal
      (readAt initial rootRead selected request checked reifies plans planRead tag)).context
  rw [castRead_context]
  exact prefix_cast initial rootRead selected request checked equal _ _ addressed

set_option hygiene false in
local notation "Pairs" => generatedPair Sites
set_option hygiene false in
local notation "NamesByTrace" => inferredNames (Token := Token) initial rootRead selected request checked
set_option hygiene false in
local notation "RawArguments" => rawDomains (Token := Token) initial rootRead selected request checked reifies plans

/-- Compile the generated lower faces using the inferred dependent
domains of the actual source and its synthesized companions. -/
noncomputable def lowerCompiled :=
  SignatureDependentComputationGuards.lowerCompiled Expanded Pairs NamesByTrace sortEq RawArguments Reading
    (prefixes initial rootRead selected request checked reifies plans planRead sortEq licensed)
    (copied initial rootRead selected request checked reifies plans planRead sortEq)

theorem lower_replay :
    Independent.AppendConstruction.AdaptiveSequential.check
      (SignatureDependentComputationGuards.lowerBody Expanded Pairs NamesByTrace RawArguments) C sorts sortEq =
      some (lowerCompiled initial rootRead selected request checked reifies plans planRead sortEq licensed) :=
  Independent.AppendConstruction.AdaptiveSequential.check_replay _ _

variable (methods : ∀ position : BetaSites Sites,
  SignatureGeneratedComputationGuards.UpperMethod Expanded (Pairs position) (NamesByTrace position))
  (upper : ∀ position,
    (methods position).result.body.code.Licensed (Reading).decoded C
      (AdaptiveGuards.Writer ((Reading).decoded.context (Allocated.op Expanded (Pairs position).beta))))

/-- The signed compiler uses the same inferred dependent input domains.
The upper face is the checked method, licensed in that actual scope. -/
noncomputable def signedCompiled :=
  SignatureDependentComputationGuards.signedCompiled Expanded Pairs NamesByTrace sortEq RawArguments (Reading)
    (prefixes initial rootRead selected request checked reifies plans planRead sortEq licensed)
    (copied initial rootRead selected request checked reifies plans planRead sortEq) methods upper

theorem signed_replay :
    Independent.AppendConstruction.AdaptiveSequential.check
      (SignatureDependentComputationGuards.signedBody Expanded Pairs NamesByTrace RawArguments methods) C sorts sortEq =
      some (signedCompiled initial rootRead selected request checked reifies plans planRead sortEq licensed methods upper) :=
  Independent.AppendConstruction.AdaptiveSequential.check_replay _ _

section Run

variable (provided : ∀ address : Positions, (request address).ProvidesInputs)
  (reflexive : ∀ address (code : Map (Sites address).context russellUniverse.{u}),
    environment.localCompiler.identity.converts code code)

set_option hygiene false in
local notation "RuntimeAt" =>
  SignatureInferredComputationAssembly.runtimeAtChart initial rootRead selected request checked provided

include reflexive in
private theorem runtime_checks : (RuntimeAt).check.isSome := by
  let original := SignatureInferredComputationSemantics.chartRuntime initial rootRead selected request checked provided
  exact Option.isSome_of_eq_some (SignatureInferredComputationAssembly.companionRuntime_replay original
    (fun position => (checked position).reading) reflexive (fun _ _ => rfl))

include reflexive licensed upper in
/-- The actual compiler reaches the simultaneous computed batch with
both signed faces and all inferred, licensed dependent domains. -/
theorem compileSigned_atChart :
    ((RuntimeAt).compile (SignatureDependentComputationGuards.signedBody Expanded Pairs NamesByTrace RawArguments methods)
      sortEq).isSome :=
  ((RuntimeAt).compile_iff _ sortEq).mpr
    ⟨Option.isSome_of_eq_some (signed_replay initial rootRead selected request checked reifies plans planRead sortEq
        licensed methods upper),
      (RuntimeAt).check_iff.mp (runtime_checks initial rootRead selected request checked provided reflexive)⟩

end Run

end NatCubical.Glue.Sections.SignatureInferredDomainAssembly
