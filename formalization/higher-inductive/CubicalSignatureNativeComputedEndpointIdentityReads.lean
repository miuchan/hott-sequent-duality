import CubicalSignatureNativeCarrierEndpointNaming
import CubicalSignatureNativeRawComputedJInstallation
import CubicalSignatureNativeLocalizedDecodedPoint

namespace NatCubical.Glue.Sections.SignatureNativeComputedEndpointIdentityReads

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape Morphism indices)
open SignatureNativePrefixCodeLineModels (Endpoint Model)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions)
open SignatureNativePrefixComputedCodeIdentitySource (Action)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativeDependentSortDisplays (classify fibrant)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativeRawCodeFrontend (Read)
open SignatureNativeRawAutomaticDomains (indexCandidates checkedDomainsAtIndices mem_checkedDomainsAtIndices)
open SignatureNativeGuardFibreCertificates (FibreCertificate)
open SignatureNativeRawComputedJInstallation (Checked)
open SignatureNativePrefixComputedJCodeLine (Computed)
open SignatureNativeRawTapeCompiler (Head)
open SignatureNativeCodeLineGeometry (classify_reindex)
open SignatureKaposiKovacsDisplayedTelescope (baseProjection)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {scope : Scope.{u}} {host : Host.{u}}
  {site : Site P.paths scope} {written : RawTerm}

private abbrev carrierEndpoint (index : Morphism site.input (indices P.paths)) :=
  SignatureNativePrefixNativePullbackDisplays.endpoint index

private abbrev carrierMotion (index : Morphism site.input (indices P.paths)) :=
  SignatureNativePrefixNativePullbackDisplays.motion index

variable (read : CodeRead host site written)

private theorem carrierNames (X : P.models.Obj) :
    ((carrierEndpoint read.index).family X).classify = (site.chart X).thenMap read.code.name :=
  (classify_reindex (fibrant (P.carrier.obj X)) (read.index.map X)).trans (read.agrees X).symm

def meaning : Meaning host site written :=
  ⟨read.code, read.checked, Action.ofEndpoint site (carrierEndpoint read.index) (carrierNames read)⟩

theorem meaning_endpoint : (meaning read).endpoint = carrierEndpoint read.index :=
  Action.ofEndpoint_exact site (carrierEndpoint read.index) (carrierNames read)

/-- An original carrier-index read suffices for a named line operand.
    The naming, projection and terminal data are inherited from the actual
    native carrier. The written code is the original checker result. -/
def certify : Checked host site written := by
  let old := SignatureNativeCarrierEndpointNaming.certificate P site read.index
  let selected : Motions (meaning read).endpoint := (meaning_endpoint read).symm ▸ carrierMotion read.index
  exact ⟨Read.known (meaning read) selected, old.changeEndpoint (meaning_endpoint read).symm⟩

theorem certify_code : (certify read).1.tree.evaluate.code = read.code := rfl

theorem certify_endpoint : (certify read).1.tree.evaluate.endpoint = carrierEndpoint read.index :=
  meaning_endpoint read

theorem certify_motion :
    HEq ((certify read).1.tree.motions (certify read).1.leaves) (carrierMotion read.index) :=
  eqRec_heq _ _

variable (host site)

/-- Run the original lexical code checker and search the actual generated
    index candidates for a complete native classifier comparison. -/
def infer (source : RawTerm) : Option (CodeRead host site source) :=
  (RawTerm.code host scope source).attach.bind fun selected =>
    (checkedDomainsAtIndices selected.property (indexCandidates site.generated)).head?

theorem infer_present {source : RawTerm} {found : CodeRead host site source}
    (picked : infer host site source = some found) : found.index ∈ indexCandidates site.generated := by
  obtain ⟨selected, _, read⟩ := Option.bind_eq_some_iff.mp picked
  apply (mem_checkedDomainsAtIndices selected.property _ found).mp
  cases results : checkedDomainsAtIndices selected.property (indexCandidates site.generated) with
  | nil => rw [results] at read; cases read
  | cons first rest =>
    rw [results] at read
    cases read
    exact List.mem_cons_self

/-- Finding an index is complete when the original written code
    classifies the native family at an actual generated candidate. -/
theorem infer_complete (read : CodeRead host site written)
    (present : read.index ∈ indexCandidates site.generated) :
    (infer host site written).isSome := by
  have mem := (mem_checkedDomainsAtIndices read.checked (indexCandidates site.generated) read).mpr present
  rw [infer, Option.attach_eq_some _ ⟨read.code, read.checked⟩, Option.bind_some]
  cases readList : checkedDomainsAtIndices read.checked (indexCandidates site.generated) with
  | nil =>
    rw [readList] at mem
    cases mem
  | cons _ _ => rfl

/-- Match the original checker output with a computed endpoint that has
    been observed through the caller's genuine native classifier. -/
theorem infer_observed {entry : Endpoint site.input}
    {code : Term scope.total russellUniverse.{u}}
    (checked : RawTerm.code host scope written = some code)
    (observes : ∀ X, (entry.family X).classify = (site.chart X).thenMap code.name)
    (index : Morphism site.input (indices P.paths)) (present : index ∈ indexCandidates site.generated)
    (native : ∀ X, (entry.family X).classify = (index.map X).thenMap (classify (P.carrier.obj X))) :
    (infer host site written).isSome :=
  infer_complete host site ⟨code, checked, index, fun X => (observes X).symm.trans (native X)⟩ present

/-- An objectwise localized section suffices for the carrier search when
    its chosen classifiers match an original generated index. The named
    operand is independently constructed from that actual native index. -/
theorem infer_localized (point : SignatureNativeLocalizedDecodedPoint.Checked host site written)
    (index : Morphism site.input (indices P.paths)) (present : index ∈ indexCandidates site.generated)
    (native : ∀ X, ((point.endpoint.family X).reindex (point.select X)).classify =
      (index.map X).thenMap (classify (P.carrier.obj X))) :
    (infer host site written).isSome := by
  refine infer_complete host site ⟨point.code, point.checked, index, fun X => ?_⟩ present
  exact (Russell.classify_decodeFibrant _).symm.trans
    ((congrArg Fibrant.classify (point.decodes X)).symm.trans (native X))

/-- Successful searches provide the entire named-line operand. -/
def readOperand (source : RawTerm) : Option (Checked host site source) :=
  (infer host site source).map certify

theorem readOperand_replays {source : RawTerm} {found : CodeRead host site source}
    (picked : infer host site source = some found) :
    readOperand host site source = some (certify found) := by rw [readOperand, picked]; rfl

/-- A nameable result from a computed strict substitution into an earlier
    certified display. This accepts any original code replay whose classifier
    is exact on the full substituted endpoint, regardless of its syntax. -/
structure Factor (host : Host.{u}) (site : Site P.paths scope) (source : RawTerm) where
  arity : Shape P.paths
  entry : Endpoint arity
  moves : Motions entry
  supported : P.Supported arity
  certificate : FibreCertificate (P := P) entry moves
  evaluation : Morphism site.input arity
  code : Term scope.total russellUniverse.{u}
  checked : RawTerm.code host scope source = some code
  observes : ∀ X, ((reindex entry evaluation).family X).classify = (site.chart X).thenMap code.name

namespace Factor

variable {host site} (factor : Factor host site written)

def asMeaning : Meaning host site written :=
  ⟨factor.code, factor.checked, Action.ofEndpoint site (reindex factor.entry factor.evaluation) factor.observes⟩

theorem endpoint_exact : factor.asMeaning.endpoint = reindex factor.entry factor.evaluation :=
  Action.ofEndpoint_exact site _ factor.observes

def checkedOperand : Checked host site written := by
  let moves := reindexMotions factor.entry factor.evaluation factor.moves
  have before := factor.certificate.reindex factor.evaluation (P.generated_supported site.generated) factor.supported
  let selected : Motions factor.asMeaning.endpoint := factor.endpoint_exact.symm ▸ moves
  exact ⟨Read.known factor.asMeaning selected, before.changeEndpoint factor.endpoint_exact.symm⟩

theorem checkedOperand_code : factor.checkedOperand.1.tree.evaluate.code = factor.code := rfl

theorem checkedOperand_endpoint :
    factor.checkedOperand.1.tree.evaluate.endpoint = reindex factor.entry factor.evaluation :=
  factor.endpoint_exact

theorem checkedOperand_motion : HEq (factor.checkedOperand.1.tree.motions factor.checkedOperand.1.leaves)
    (reindexMotions factor.entry factor.evaluation factor.moves) :=
  eqRec_heq _ _

/-- Use the original code-J application replay with its whole
    earlier geometry and the actual computed substitution. -/
def ofComputed (input : SignatureNativeRawComputedJInstallation.Input host site) :
    Factor host site input.written where
  arity := input.source.arity
  entry := input.source.earlier
  moves := input.motion
  supported := input.supported
  certificate := input.certificate
  evaluation := input.source.evaluation
  code := (Computed.Read.atModel input.source P.terminal.obj).code
  checked := (Computed.Read.atModel input.source P.terminal.obj).checked
  observes X :=
    (congrArg (fun e => (e.family X).classify) (SignatureNativePrefixComputedJEndpoints.endpoint_eq
      site input.source.earlier input.source.evaluation input.source.checked)).symm.trans
        ((Computed.Read.atModel input.source P.terminal.obj).classifier X)

/-- A localized earlier replay becomes an original named endpoint when
    its selected generalized argument is already an actual strict
    morphism, including the whole-trajectory equation. -/
def ofLocalized (point : SignatureNativeLocalizedDecodedPoint.Checked host site written)
    (evaluation : Morphism site.input point.resolution.arity)
    (reads : ∀ X, evaluation.map X = point.select X) : Factor host site written where
  arity := point.resolution.arity
  entry := point.endpoint
  moves := point.motion
  supported := point.support
  certificate := point.certificate
  evaluation := evaluation
  code := point.code
  checked := point.checked
  observes X := by
    change ((point.endpoint.family X).reindex (evaluation.map X)).classify = _
    rw [reads X, point.decodes X, Russell.classify_decodeFibrant]

/-- A computed strict factor can be read specifically at a generated
    native carrier index whenever the actual earlier family has that
    carrier classifier after substitution. -/
theorem infer_complete (index : Morphism site.input (indices P.paths))
    (present : index ∈ indexCandidates site.generated)
    (native : ∀ X, ((reindex factor.entry factor.evaluation).family X).classify =
      (index.map X).thenMap (classify (P.carrier.obj X))) :
    (infer host site written).isSome :=
  infer_observed host site factor.checked factor.observes index present native

/-- When the earlier factor is the actual native carrier at a given
    index, its substituted classifier comparison is automatic. -/
theorem infer_native (index : Morphism factor.arity (indices P.paths))
    (same : factor.entry = SignatureNativePrefixNativePullbackDisplays.endpoint index)
    (present : factor.evaluation.thenMap index ∈ indexCandidates site.generated) :
    (infer host site written).isSome := by
  refine factor.infer_complete (factor.evaluation.thenMap index) present ?_
  intro X
  calc
    _ = (factor.evaluation.map X).thenMap (factor.entry.family X).classify :=
      classify_reindex (factor.entry.family X) (factor.evaluation.map X)
    _ = (factor.evaluation.map X).thenMap
        (((fibrant (P.carrier.obj X)).reindex (index.map X)).classify) :=
      congrArg (fun entry : Endpoint factor.arity => (factor.evaluation.map X).thenMap (entry.family X).classify) same
    _ = _ := congrArg (factor.evaluation.map X).thenMap (classify_reindex (fibrant (P.carrier.obj X)) (index.map X))

end Factor

section Line

variable {host site} {first last : RawTerm}

/-- Assemble the original code-identity sigma step from any two
    whole certified actual endpoint reads. -/
def line (lower : Checked host site first) (upper : Checked host site last) :
    SignatureNativeRawNamedCodeIdentity.Checked host site first last :=
  ⟨lower.1, upper.1, lower.2, upper.2⟩

def head (lower : Checked host site first) (upper : Checked host site last) :
    Head host site (.codeIdentity first last) :=
  .namedCodeLine (line lower upper)

theorem line_accepts (lower : Checked host site first) (upper : Checked host site last) :
    RawType.elaborate host scope (.codeIdentity first last) = some (head lower upper).formation :=
  (line lower upper).accepts

theorem line_lower (lower : Checked host site first) (upper : Checked host site last) :
    (line lower upper).ends false = lower.1.tree.evaluate.endpoint := rfl

theorem line_upper (lower : Checked host site first) (upper : Checked host site last) :
    (line lower upper).ends true = upper.1.tree.evaluate.endpoint := rfl

theorem factor_lower (lower : Factor host site first) (upper : Factor host site last) :
    (line lower.checkedOperand upper.checkedOperand).ends false = reindex lower.entry lower.evaluation :=
  lower.checkedOperand_endpoint

theorem factor_upper (lower : Factor host site first) (upper : Factor host site last) :
    (line lower.checkedOperand upper.checkedOperand).ends true = reindex upper.entry upper.evaluation :=
  upper.checkedOperand_endpoint

/-- The new binder's projection reads exactly the original lexical
    chart at the remembered earlier model. -/
theorem line_bound_old (lower : Checked host site first) (upper : Checked host site last)
    (X : Model (line lower upper).ends) :
    ((line lower upper).bound.chart X).thenMap (baseProjection (scope := scope) (line lower upper).header.type) =
      site.chart X.old :=
  (line lower upper).bound_old X

/-- The whole newly bound code path is the actual installed named
    path, including its full line and both signed classifiers. -/
abbrev line_bound_reads (lower : Checked host site first) (upper : Checked host site last)
    (X : Model (line lower upper).ends) :=
  SignatureNativePrefixNamedCodeIdentitySource.bind_reads site (line lower upper).header
    lower.1.tree.evaluate.action upper.1.tree.evaluate.action (line lower upper).terminal
    (line lower upper).motion (line lower upper).named (line lower upper).limits X

/-- Search both checked original operands, retaining the resulting
    endpoint certificates in the actual named sigma step. -/
def readLine (host : Host.{u}) (site : Site P.paths scope) (first last : RawTerm) :
    Option (SignatureNativeRawNamedCodeIdentity.Checked host site first last) := do
  let lower ← readOperand host site first
  let upper ← readOperand host site last
  return line lower upper

theorem readLine_replays {lower : CodeRead host site first} {upper : CodeRead host site last}
    (lo : infer host site first = some lower) (hi : infer host site last = some upper) :
    readLine host site first last = some (line (certify lower) (certify upper)) := by
  simp only [readLine, readOperand_replays host site lo, readOperand_replays host site hi,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def]

end Line
end
end NatCubical.Glue.Sections.SignatureNativeComputedEndpointIdentityReads
