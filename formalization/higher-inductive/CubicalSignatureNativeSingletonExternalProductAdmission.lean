import CubicalSignatureNativeSingletonExternalProductGeometry
import CubicalSignatureNativeGuardedRealizedAdmission
import CubicalSignatureNativeScopedExternalIdentityCompleteness

namespace NatCubical.Glue.Sections.SignatureNativeSingletonExternalProductAdmission

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm checkSignature)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixMemberIdentityTerminal (SingletonAlong)
open SignatureNativePrefixGuardedEndpointSource (Boundary)
open SignatureNativePrefixGuardedEndpoints (Model)
open SignatureNativeCheckedEndpointGeometry (Source)
open SignatureNativeRoofResolutionGeometry (Geometry)
open SignatureNativeCodeProjectionUniform (Modelwise product_modelwise)
open SignatureNativeGuardedResultSynthesis (Result)
open SignatureNativeGuardedHeadResolution (Checked)
open SignatureNativeRawCodeFrontend (Read)
open SignatureNativeRawMemberSlotIdentityCompiler
  (State readAtState guardCertificate guardCertificateAt certifiedApplications native_external_product_replays)
open SignatureNativeScopedNamedProduct (underExternal)
open SignatureNativeRawTapeCompiler (Head Tape Represented compile readHead)
open SignatureNativeAutomaticPointQueries (native choices)
open SignatureNativeGuardFibreCertificates (FibreCertificate)
open SignatureNativeSingletonExternalProductGeometry (singletonProduct_source)
open SignatureNativeRealizedInitiality (Admitted universeHead)
open SignatureSimplicialRealization (Realization)
open SignatureCubicalElementRealization (canonical)
open PrincipalMatching (SortCategory)

universe u v w

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}
  (converts : ConversionReplay host.identity host.identity) (kernel : Kernel host host Admits)
  (applications : ApplicationReads host host Admits)
  (identity : ∀ base : Context.{u}, Admits (Map.identityMap base))
  {token : Nat} {domain : Fibrant.{u+1,u} scope.base}
  (lookup : host.external.type scope.base token = some domain) (admitted : Admits domain.family.projection)
  (argument : SingletonAlong domain.family.projection (Map.identityMap scope.base))
  (state : State host site) {written : RawTerm}
  {body : Read host (site.externalBinder domain) written}
  (bodyRead : readAtState (choices B host) converts kernel applications
    (underExternal converts kernel applications state admitted) written = some body)
  {cert : FibreCertificate (P := P) body.tree.evaluate.endpoint (body.tree.motions body.leaves)}
  (bodyCert : guardCertificateAt (choices B host) converts kernel applications
    (underExternal converts kernel applications state admitted) body = some cert)
  (geometry : Geometry P) (bodySource : Source geometry body.tree.evaluate.endpoint (body.tree.motions body.leaves))
  (bodyUniform : Modelwise (P := P) body.tree.evaluate.endpoint)

private abbrev driver := native (B := B) converts kernel applications identity
private abbrev productRead := Read.product lookup body
private abbrev productBoundary := Boundary.unconstrained (productRead (body := body) lookup).tree.evaluate
  ((productRead (body := body) lookup).tree.motions (productRead (body := body) lookup).leaves)

include lookup admitted argument bodyRead bodyCert geometry bodySource bodyUniform

/-- The original resolver selects the computed product and derives a
    guarded comparison with a chosen field at every reached model. -/
theorem checked_head :
    ∃ head : Represented host site (.infinitaryProduct token written),
      readHead (driver converts kernel applications identity) state (.decode (.infinitaryProduct token written)) =
        some (.represented head) ∧
      ∀ X, Nonempty (Checked head.boundary.rule X) := by
  let own := choices B host
  let read := productRead (body := body) lookup
  let boundary := productBoundary (body := body) lookup
  have codeAt : readAtState own converts kernel applications state (.infinitaryProduct token written) = some read :=
    native_external_product_replays own converts kernel applications state.readTables lookup admitted bodyRead
  obtain ⟨productCert, productAt⟩ := SignatureNativeScopedGuardCertificates.product_available converts kernel applications
    (fun {_ _ _ _} candidate => guardCertificate own candidate)
    (certifiedApplications own converts kernel applications) lookup body state.guardEvidence admitted bodyCert
  have exactCertificate : guardCertificateAt own converts kernel applications state read = some productCert := productAt
  let head : Represented host site (.infinitaryProduct token written) :=
    ⟨read.tree, read.leaves, boundary, productCert.declaration boundary⟩
  let resolve : Read host site (.infinitaryProduct token written) → Option (Represented host site (.infinitaryProduct token written)) :=
    fun candidate => (SignatureNativeCodeSlotResolver.representRead own candidate).orElse fun _ =>
      (guardCertificateAt own converts kernel applications state candidate).bind fun evidence =>
        (own.boundary candidate).map fun guard => ⟨candidate.tree, candidate.leaves, guard, evidence.declaration guard⟩
  have fallback : resolve read = some head := by
    have ordinary : SignatureNativeCodeSlotResolver.representRead own read = none := rfl
    change (SignatureNativeCodeSlotResolver.representRead own read).orElse _ = _
    rw [ordinary, Option.orElse_none]
    change (guardCertificateAt own converts kernel applications state read).bind _ = _
    rw [exactCertificate]
    rfl
  have selected : ((driver converts kernel applications identity).represented state (.infinitaryProduct token written)) = some head := by
    change ((readAtState own converts kernel applications state (.infinitaryProduct token written)).bind resolve).orElse _ = _
    rw [(congrArg (·.bind resolve) codeAt).trans fallback, Option.orElse_some]
  refine ⟨head, SignatureNativeWrittenGuardedHead.raw_selects (driver converts kernel applications identity) state head selected, ?_⟩
  intro X
  have geometryAt : Source geometry read.tree.evaluate.endpoint (read.tree.motions read.leaves) :=
    singletonProduct_source site lookup body.tree.evaluate (body.tree.motions body.leaves) cert.support argument geometry bodySource
  let uniform : Result (P := P) read.tree.evaluate.endpoint :=
    ⟨geometryAt.marked, product_modelwise lookup body.tree.evaluate bodyUniform⟩
  let field : Model head.boundary.rule :=
    { old := X
      value := (head.boundary.rule.result.map X).thenMap (uniform.contracted X).centre
      over := Map.equal_of_apply_eq fun point => (uniform.contracted X).sectionAt ((head.boundary.rule.result.map X).apply point)
      onBoundary := Map.equal_of_apply_eq fun point => (Extent.empty_elim point.property).elim }
  exact ⟨SignatureNativeGuardedHeadResolution.represented head field rfl
    (geometryAt.guardedComparison head.boundary.rule site.generated (fun target => uniform.contracted target.old))⟩

/-- The actual computed decoded declaration and its fresh-universe
    continuation inherit realized homotopy initiality from the earlier
    model. The product branch itself needs no matching-or-geometry input
    beyond the previously checked body and the original singleton domain. -/
theorem compile_then_universe {T : SortCategory.{v,w}} (eval : Realization.{u+1,v,w} T)
    (prior : SignatureNativeRealizedInitiality.Model eval P) :
    ∃ result, compile (driver converts kernel applications identity) site state
      [.decode (.infinitaryProduct token written), .typeUniverse] = some result ∧
      checkSignature host scope [.decode (.infinitaryProduct token written), .typeUniverse] = some result.finalScope ∧
      ∃ model : SignatureNativeRealizedInitiality.Model eval result.finalPrefix,
        result.tape.replay.restriction.functor.obj model.object = prior.object := by
  obtain ⟨found, selected, admits⟩ :=
    checked_head converts kernel applications identity lookup admitted argument state bodyRead bodyCert geometry bodySource bodyUniform
  obtain ⟨localChoice⟩ := admits prior.object
  let first := Head.represented found
  let next : Head host first.bound .typeUniverse := .universe
  let tape := Tape.cons first (Tape.cons next (Tape.nil next.bound))
  let firstAdmission := SignatureNativeGuardedRealizedAdmission.represented (canonical eval) found localChoice
  let nextAdmission := universeHead eval first.bound firstAdmission.field (host := host)
  let full : Admitted eval host tape prior.object :=
    .cons firstAdmission (.cons nextAdmission (.nil next.bound nextAdmission.field))
  have fits : tape.Fits (driver converts kernel applications identity) state := ⟨selected, rfl, True.intro⟩
  exact ⟨_, tape.compile_replays (driver converts kernel applications identity) state fits, tape.checks,
    full.model eval prior.outgoing, full.choices.retains⟩

end
end NatCubical.Glue.Sections.SignatureNativeSingletonExternalProductAdmission
