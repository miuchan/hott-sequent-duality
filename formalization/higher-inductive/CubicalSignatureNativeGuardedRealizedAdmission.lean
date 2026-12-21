import CubicalSignatureNativeRealizedInitiality
import CubicalSignatureNativeGuardedRealizedRoofProjection
import CubicalSignatureNativeVacantGuardedTapeSynthesis
import CubicalSignatureCubicalElementRealization
import CubicalSignatureNativeMixedTelescopeInitiality

namespace NatCubical.Glue.Sections.SignatureNativeGuardedRealizedAdmission

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawSignature checkSignature)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixEndpointPathNames (Naming)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixGuardedEndpoints (Rule Model TerminalFibres adjoin roofFunctor)
open SignatureNativeGuardedHeadResolution (Comparison Checked)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeRawTapeCompiler (Head Represented ResolvedEndpoint Tape Result compile)
open SignatureNativeRealizedInitiality (Outgoing HeadAdmission universeHead Admitted)
open SignatureNativeGuardedRealizedRoofProjection (realizedInverse)
open SignatureSimplicialRealization (Realization)
open SignatureMixedRealization (MixedRealization)
open PrincipalMatching (SortCategory)

universe u v w

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {T : SortCategory.{v,w}} {eval : Realization.{u+1,v,w} T}
  (mixed : MixedRealization eval)

section Field

variable {D : Shape P.paths} {entry : Endpoint D} {motion : Motions entry} {rule : Rule entry motion}
  (names : Naming entry motion) (terminal : TerminalFibres rule P.terminal.obj)
  (base : P.Supported D) (support : EndpointSupport P entry)
  (field : Model rule) (conditions : Comparison rule)

def outgoing (prior : Outgoing eval P field.old) : Outgoing eval (adjoin rule names terminal base support) field :=
  fun target => eval.pointAlong (roofFunctor field target)
    (realizedInverse field target names terminal base support conditions.geometry mixed conditions.input
      conditions.resultSquare conditions.output (conditions.result target))
    (prior target.old)

end Field

variable {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope} {code : RawTerm} {start : P.models.Obj}

def represented (found : Represented host site code) (choice : Checked found.boundary.rule start) :
    HeadAdmission eval (Head.represented found) start where
  field := choice.field
  retains := choice.retains
  propagate prior := outgoing mixed found.declaration.naming found.declaration.fibres
    (P.generated_supported site.generated) found.declaration.support choice.field choice.comparison (choice.retains.symm ▸ prior)

def resolved (found : ResolvedEndpoint host site code) (choice : Checked found.rule start) :
    HeadAdmission eval (Head.resolvedEndpoint found) start where
  field := choice.field
  retains := choice.retains
  propagate prior := outgoing mixed found.names found.fibres found.supported found.matching
    choice.field choice.comparison (choice.retains.symm ▸ prior)

open SignatureNativeAutomaticPointQueries (native)
open SignatureNativeRawMemberSlotIdentityCompiler (initial)
open SignatureNativeVacantGuardedTapeSynthesis (written compile_checked)
open SignatureNativeRoofResolutionGeometry (Geometry)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads)
open SignatureMemberConversionReplay (ConversionReplay)

section Example

variable {A : Context.{u}} (opening : Site P.paths (Scope.empty A))
  {Allowed : ∀ {target previous : Context.{u}}, Map target previous → Prop}
  (conversion : ConversionReplay host.identity host.identity) (external : Kernel host host Allowed)
  (applications : ApplicationReads host host Allowed) (identity : ∀ base : Context.{u}, Allowed (Map.identityMap base))
  {token : Nat} {domain : Fibrant.{u+1,u} A}
  (lookup : host.external.type A token = some domain) (allowed : Allowed domain.family.projection)
  (vacant : ∀ parameter : A.At 0, domain.family.fibre parameter → False)
  (geometry : Geometry P) (prior : SignatureNativeRealizedInitiality.Model eval P)

include lookup allowed vacant geometry in
/-- The original resolver selects the universe and the guarded product.
    The checked empty-domain test supplies the geometric admission,
    and the semantic induction uses the realized projection for it. -/
theorem vacantProductTape :
    let resolver := native (B := B) conversion external applications identity
    ∃ result : Result resolver opening (written token),
      compile resolver opening (initial opening) (written token) = some result ∧
      checkSignature host (Scope.empty A) (written token) = some result.finalScope ∧
      ∃ model : SignatureNativeRealizedInitiality.Model eval result.finalPrefix,
        result.tape.replay.restriction.functor.obj model.object = prior.object := by
  obtain ⟨found, choice, state, compiled, checks, _⟩ :=
    compile_checked opening conversion external applications identity (token := token) (domain := domain)
      lookup allowed vacant geometry prior.object
  let first : Head host opening .typeUniverse := .universe
  let second := Head.represented found
  let tape := Tape.cons first (Tape.cons second (Tape.nil second.bound))
  let firstAdmission := universeHead eval opening prior.object (host := host)
  let secondAdmission := represented (SignatureCubicalElementRealization.canonical eval) found choice
  let admitted : Admitted eval host tape prior.object :=
    .cons firstAdmission (.cons secondAdmission (.nil second.bound secondAdmission.field))
  exact ⟨⟨second.next, _, second.bound, tape, state⟩, compiled, checks,
    admitted.model eval prior.outgoing, (admitted.choices).retains⟩

end Example

section NativeExample

variable {A : Context.{u}} (opening : Site (Prefix.native B).paths (Scope.empty A))
  {Allowed : ∀ {target previous : Context.{u}}, Map target previous → Prop}
  (conversion : ConversionReplay host.identity host.identity) (external : Kernel host host Allowed)
  (applications : ApplicationReads host host Allowed) (identity : ∀ base : Context.{u}, Allowed (Map.identityMap base))
  {token : Nat} {domain : Fibrant.{u+1,u} A}
  (lookup : host.external.type A token = some domain) (allowed : Allowed domain.family.projection)
  (vacant : ∀ parameter : A.At 0, domain.family.fibre parameter → False)

include lookup allowed vacant in
/-- Start the same compiled signature at the native empty dependent
    model. Its original strict initiality supplies the base case. -/
theorem vacantProductFromNative (eval : Realization.{u+1,v,w} T) :
    let resolver := native (B := B) conversion external applications identity
    ∃ result : Result resolver opening (written token),
      compile resolver opening (initial opening) (written token) = some result ∧
      checkSignature host (Scope.empty A) (written token) = some result.finalScope ∧
      ∃ model : SignatureNativeRealizedInitiality.Model eval result.finalPrefix,
        result.tape.replay.restriction.functor.obj model.object =
          (SignatureNativeMixedTelescopeInitiality.native B).object :=
  let seed := SignatureNativeMixedTelescopeInitiality.native B
  let prior := SignatureNativeRealizedInitiality.ofContraction eval
    (SignatureNativeRawRoofInitiality.Model.ofInitial seed.initial)
  vacantProductTape opening conversion external applications identity lookup allowed vacant
    (SignatureNativeRoofResolutionGeometry.native B) prior

end NativeExample

end
end NatCubical.Glue.Sections.SignatureNativeGuardedRealizedAdmission
