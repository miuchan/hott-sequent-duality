import CubicalSignatureNativeFreshExternalUniverseTape
import CubicalSignatureNativeLoweredCodeSlotCertificates
import CubicalSignatureNativePrefixCodeLineSingletonTerminal

namespace NatCubical.Glue.Sections.SignatureNativeFreshExternalCertificateAncestry

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawType RawSignature)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions total)
open SignatureNativePrefixRestrictions (Restriction identity_motion)
open SignatureNativeRetainedWrittenBoundaries (endpoint motions)
open SignatureNativePrefixDecodedDeclarationCertificates (Certificate)
open SignatureNativeFreshExternalUniverseTape (KeepsCertificates CertifiedExternalFunctions)
open SignatureNativeRawTapeCompiler (Head Tape)
open SignatureNativeCheckedTapeBoundaryReplay (Replay Installation)
open SignatureNativePrefixGuardedEndpoints (Rule TerminalFibres weaken weakenEndpoint weakenMotions weakenNaming weakenEndpointSupport)
open SignatureNativePrefixEndpointPathNames (Naming Request)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport Repairs cones)
open SignatureNativePrefixMemberIdentityTerminal (SingletonAlong)
open SignatureNativeMixedCodeLineNamedExtension (withNamed)
open SignatureNativePrefixCodeLineSingletonTerminal (choice)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativeMixedRecipeCompiler (Leaf)
open SignatureNativeLoweredCodeSlotCertificates (ancestor_certificate)
open SignatureNativeCheckedMixedTelescope (lineEnds lineHeader lineNext)
open SignatureNativeMixedCodeLineEvaluated (Endpoints)
open SignatureNativePrefixCodeLineEndpointPaths (ready)

universe u

noncomputable section

variable {B : Context.{u}} {P Q R : Prefix B}

def retag {S T : Shape Q.paths} (shape : S = T) {first : Endpoint S} {last : Endpoint T}
    (entry : HEq first last) {old : Motions first} {next : Motions last}
    (path : HEq old next) (known : Certificate (P := Q) last next) :
    Certificate (P := Q) first old := by
  cases shape
  cases entry
  cases path
  exact known

private theorem endpoint_heq {S T : Shape Q.paths} (shape : S = T)
    {first : Endpoint S} {last : Endpoint T}
    (families : HEq first.family last.family) (arrows : HEq (@first.change) (@last.change)) :
    HEq first last := by
  cases shape
  cases first
  cases last
  cases families
  cases arrows
  rfl

private theorem motions_heq {S T : Shape Q.paths} (shape : S = T) {first : Endpoint S} {last : Endpoint T}
    (entry : HEq first last) {old : Motions first} {next : Motions last}
    (value : HEq (@old.value) (@next.value)) :
    HEq old next := by
  cases shape
  cases entry
  cases old
  cases next
  cases value
  rfl

/-- No certificate changes under the identity checkpoint. -/
def identity : KeepsCertificates (Restriction.identity P) := by
  intro S entry motion known
  let shape := Restriction.shape_identity (old := P) S
  have same : HEq (endpoint (Restriction.identity P) entry) entry := endpoint_heq shape HEq.rfl HEq.rfl
  refine retag shape same (motions_heq shape same ?_) known
  apply heq_of_eq
  funext X Y f
  exact identity_motion (S := total entry motion) f

/-- Restricting the whole matching and naming certificate through two
    installed prefixes agrees with their actual composite ancestry. -/
def thenDo {first : Restriction P Q} {last : Restriction Q R}
    (keepFirst : KeepsCertificates first) (keepLast : KeepsCertificates last) :
    KeepsCertificates (first.thenDo last) := by
  intro S entry motion known
  let shape := first.shape_comp last S
  have same : HEq (endpoint (first.thenDo last) entry) (endpoint last (endpoint first entry)) :=
    endpoint_heq shape HEq.rfl HEq.rfl
  refine retag shape same (motions_heq shape same ?_) (keepLast (keepFirst known))
  apply heq_of_eq
  funext X Y f
  exact congrArg (fun move => move.thenMap ((total entry motion).motion (first.functor.map (last.functor.map f))))
    ((total entry motion).change_comp (first.functor.map (last.apex f)) (first.apex (last.functor.map f)))

private theorem restriction_ext {first last : Restriction P Q}
    (functor : first.functor = last.functor) (apex : HEq (@first.apex) (@last.apex)) :
    first = last := by
  cases first
  cases last
  cases functor
  cases apex
  rfl

private theorem thenDo_identity (restriction : Restriction P Q) :
    restriction.thenDo (.identity Q) = restriction := by
  cases restriction with
  | mk F apex left right graph =>
    have aligned : @((Restriction.mk F apex left right graph).thenDo (.identity Q)).apex = @apex := by
      funext X Y f
      exact (congrArg (fun map => P.models.thenDo map (apex f)) (F.map_id (Q.paths f).apex)).trans
        (P.models.id_then (apex f))
    exact restriction_ext rfl (heq_of_eq aligned)

private theorem shape_ext {S T : Shape Q.paths}
    (space : S.space = T.space) (change : HEq (@S.change) (@T.change))
    (motion : HEq (@S.motion) (@T.motion)) : S = T := by
  cases S
  cases T
  cases space
  cases change
  cases motion
  rfl

section Guard

variable {S : Shape P.paths} {entry : Endpoint S} {trajectory : Motions entry}
  (rule : Rule entry trajectory) (names : Naming entry trajectory) (fibres : TerminalFibres rule P.terminal.obj)
  (base : P.Supported S) (support : EndpointSupport P entry)

private abbrev guard := SignatureNativePrefixRestrictions.endpointGuard rule names fibres base support

/-- An endpoint guard keeps the actually chosen earlier matching cone
    and terminal fibre. The inserted identity at its path apex does
    not change the inherited name or motion. -/
def guarded : KeepsCertificates (guard rule names fibres base support) := by
  intro T old motion known
  have shape : (guard rule names fibres base support).shape T = weaken rule names T := by
    apply shape_ext (S := (guard rule names fibres base support).shape T) (T := weaken rule names T) rfl HEq.rfl
    apply heq_of_eq
    funext X Y f
    exact identity_motion (S := T) f.old
  have ends : HEq (endpoint (guard rule names fibres base support) old) (weakenEndpoint rule names old) :=
    endpoint_heq shape HEq.rfl HEq.rfl
  refine retag shape ends (motions_heq shape ends ?_)
    ⟨weakenNaming rule names known.naming, weakenEndpointSupport rule names fibres base support known.support, known.terminal⟩
  apply heq_of_eq
  funext X Y f
  exact identity_motion (S := total old motion) f.old

end Guard

section Line

variable {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {first last : SignatureKaposiKovacsSyntax.RawTerm}
  {lower : Meaning host site first} {upper : Meaning host site last}
  (conditions : Endpoints P (lineEnds lower upper))

private abbrev lineRestriction := (Installation.line conditions).restriction

private abbrev lineShape (input : Shape P.paths) : Shape (lineNext conditions).paths :=
  SignatureNativePrefixComputedCodeIdentitySource.weaken site (lineHeader lower upper) lower.action upper.action
    (fun f => ready f conditions.paths) input

private abbrev lineEndpoint {input : Shape P.paths} (entry : Endpoint input) :
    Endpoint (lineShape conditions input) where
  family X := entry.family X.old
  change f := entry.change f.native.old
  map_id X := entry.map_id X.old
  map_comp f g := entry.map_comp f.native.old g.native.old

private abbrev lineMotions {input : Shape P.paths} {entry : Endpoint input} (motion : Motions entry) :
    Motions (lineEndpoint conditions entry) where
  value f := motion.value f.native.old
  projects f := motion.projects f.native.old
  lower f := motion.lower f.native.old
  upper f := motion.upper f.native.old
  graph f := motion.graph f.native.old

private def earlierRequest {input : Shape P.paths} {entry : Endpoint input} {X Y : (lineNext conditions).models.Obj}
    (f : (lineNext conditions).models.Hom X Y) {A : Context.{u}}
    (request : Request (lineEndpoint conditions entry) f A) : Request entry f.native.old A :=
  ⟨request.base, request.cap, request.full, request.cap_over, request.full_over, request.starts⟩

private def lineCertificate {input : Shape P.paths} {entry : Endpoint input} {motion : Motions entry}
    (known : Certificate (P := P) entry motion) :
    Certificate (P := lineNext conditions) (lineEndpoint conditions entry) (lineMotions conditions motion) where
  naming := {
    value {_ _} f {_} request := known.naming.value f.native.old (earlierRequest conditions f request)
    atBase {_ _} f {_} request := known.naming.atBase f.native.old (earlierRequest conditions f request)
    atCap {_ _} f {_} request := known.naming.atCap f.native.old (earlierRequest conditions f request)
    atFull {_ _} f {_} request := known.naming.atFull f.native.old (earlierRequest conditions f request)
    ext f := known.naming.ext f.native.old }
  support a b fib := known.support a.native.old b.native.old fib.1
  terminal := known.terminal

/-- The actual code-line restriction reads the entire earlier path and
    both regular pullback legs. -/
def codeLine : KeepsCertificates (lineRestriction conditions) := by
  intro input entry motion known
  have shape : (lineRestriction conditions).shape input = lineShape conditions input := by
    apply shape_ext (S := (lineRestriction conditions).shape input) (T := lineShape conditions input) rfl HEq.rfl
    apply heq_of_eq
    funext X Y f
    exact identity_motion (S := input) f.native.old
  have ends : HEq (endpoint (lineRestriction conditions) entry) (lineEndpoint conditions entry) :=
    endpoint_heq shape HEq.rfl HEq.rfl
  refine retag shape ends (motions_heq shape ends ?_) (lineCertificate conditions known)
  apply heq_of_eq
  funext X Y f
  exact identity_motion (S := total entry motion) f.native.old

end Line

section NamedLine

variable {S : Shape P.paths} (ends : Bool → Endpoint S)
  (terminal : ∀ side, SingletonAlong ((ends side).family P.terminal.obj).family.projection
    (Map.identityMap (S.space P.terminal.obj)))
  (motion : ∀ side, Motions (ends side)) (named : ∀ side, Naming (ends side) (motion side))
  (supported : P.Supported S) (matching : ∀ side, EndpointSupport P (ends side))
  (repair : Repairs P ends supported matching)

private abbrev namedNext := withNamed P ends (choice P ends terminal) motion named (cones P ends supported matching repair)

private abbrev namedRestriction := SignatureNativePrefixRestrictions.namedCodeLine ends (choice P ends terminal) motion named
  (cones P ends supported matching repair)

private abbrev namedShape (input : Shape P.paths) :
    Shape (namedNext ends terminal motion named supported matching repair).paths where
  space X := input.space X.old
  change f := input.change f.native.old
  change_id X := input.change_id X.old
  change_comp f g := input.change_comp f.native.old g.native.old
  motion f := input.motion f.native.old
  motion_lower f := input.motion_lower f.native.old
  motion_upper f := input.motion_upper f.native.old
  motion_graph f := input.motion_graph f.native.old

private abbrev namedEndpoint {input : Shape P.paths} (entry : Endpoint input) :
    Endpoint (namedShape ends terminal motion named supported matching repair input) where
  family X := entry.family X.old
  change f := entry.change f.native.old
  map_id X := entry.map_id X.old
  map_comp f g := entry.map_comp f.native.old g.native.old

private abbrev namedMotions {input : Shape P.paths} {entry : Endpoint input} (line : Motions entry) :
    Motions (namedEndpoint ends terminal motion named supported matching repair entry) where
  value f := line.value f.native.old
  projects f := line.projects f.native.old
  lower f := line.lower f.native.old
  upper f := line.upper f.native.old
  graph f := line.graph f.native.old

private def namedRequest {input : Shape P.paths} {entry : Endpoint input}
    {X Y : (namedNext ends terminal motion named supported matching repair).models.Obj}
    (f : (namedNext ends terminal motion named supported matching repair).models.Hom X Y) {A : Context.{u}}
    (request : Request (namedEndpoint ends terminal motion named supported matching repair entry) f A) :
    Request entry f.native.old A :=
  ⟨request.base, request.cap, request.full, request.cap_over, request.full_over, request.starts⟩

private def namedCertificate {input : Shape P.paths} {entry : Endpoint input} {line : Motions entry}
    (known : Certificate (P := P) entry line) :
    Certificate (P := namedNext ends terminal motion named supported matching repair)
      (namedEndpoint ends terminal motion named supported matching repair entry)
      (namedMotions ends terminal motion named supported matching repair line) where
  naming := {
    value {_ _} f {_} request := known.naming.value f.native.old
      (namedRequest ends terminal motion named supported matching repair f request)
    atBase {_ _} f {_} request := known.naming.atBase f.native.old
      (namedRequest ends terminal motion named supported matching repair f request)
    atCap {_ _} f {_} request := known.naming.atCap f.native.old
      (namedRequest ends terminal motion named supported matching repair f request)
    atFull {_ _} f {_} request := known.naming.atFull f.native.old
      (namedRequest ends terminal motion named supported matching repair f request)
    ext f := known.naming.ext f.native.old }
  support a b fib := known.support a.native.old b.native.old fib.1
  terminal := known.terminal

/-- The selected named line has the same inherited earlier certificate
    as its actual old projection, even with different signed fibres. -/
def namedCodeLine : KeepsCertificates (namedRestriction ends terminal motion named supported matching repair) := by
  intro input entry line known
  let restriction := namedRestriction ends terminal motion named supported matching repair
  let output := namedShape ends terminal motion named supported matching repair input
  have shape : restriction.shape input = output := by
    apply shape_ext (S := restriction.shape input) (T := output) rfl HEq.rfl
    apply heq_of_eq
    funext X Y f
    exact identity_motion (S := input) f.native.old
  have same : HEq (endpoint restriction entry) (namedEndpoint ends terminal motion named supported matching repair entry) :=
    endpoint_heq shape HEq.rfl HEq.rfl
  refine retag shape same (motions_heq shape same ?_) (namedCertificate ends terminal motion named supported matching repair known)
  apply heq_of_eq
  funext X Y f
  exact identity_motion (S := total entry line) f.native.old

end NamedLine

section Head

variable {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope} {written : RawType}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
private def checkedNamed {first last : SignatureKaposiKovacsSyntax.RawTerm}
    (available : SignatureNativeRawNamedCodeIdentity.Checked host site first last) :
    KeepsCertificates available.restriction := by
  let terminals (side : Bool) : SingletonAlong ((available.ends side).family P.terminal.obj).family.projection
      (Map.identityMap (site.input.space P.terminal.obj)) := by
    cases side
    · exact available.lowerCertificate.terminal
    · exact available.upperCertificate.terminal
  let supported : P.Supported site.input := P.generated_supported site.generated
  let repair := SignatureNativePrefixCodeLineKanRealignment.repairs P available.ends supported available.matching
  have exactRestriction :
      available.restriction = namedRestriction available.ends terminals available.motion available.named
        supported available.matching repair := rfl
  rw [exactRestriction]
  intro input entry motion known
  exact namedCodeLine available.ends terminals available.motion available.named supported available.matching repair known

/-- Every installed head preserves an earlier certificate at its exact
    original model restriction. This covers both varieties of guarded
    fields, ordinary and lowered universe binders, and code lines. -/
def head (installed : Head host site written) : KeepsCertificates installed.installation.restriction := by
  cases installed with
  | «universe» =>
    let leaf := Leaf.universe (host := host) site
    have result : KeepsCertificates (SignatureNativeMixedHeadInstallation.ancestor leaf) :=
      fun earlier => ancestor_certificate leaf earlier
    have same : SignatureNativeMixedHeadInstallation.ancestor leaf = (Installation.sort site).restriction :=
      thenDo_identity _
    change KeepsCertificates (Installation.sort site).restriction
    rw [← same]
    exact @result
  | lowered checked => exact fun earlier => ancestor_certificate checked.result.leaf earlier
  | represented available =>
    exact guarded available.boundary.rule available.declaration.naming available.declaration.fibres
      (P.generated_supported site.generated) available.declaration.support
  | resolvedEndpoint available =>
    exact guarded available.rule available.names available.fibres available.supported available.matching
  | codeLine available => exact codeLine available.conditions
  | namedCodeLine available => exact checkedNamed available
  | resolvedCodeLine lower upper =>
    let ends := SignatureNativeResolvedCodeIdentityInstallation.ends lower upper
    let terminal := fun side => (SignatureNativeResolvedCodeIdentityInstallation.certificate lower upper side).terminal
    let supported : P.Supported (SignatureNativeResolvedCodeIdentityInstallation.joint lower upper).arity :=
      SignatureNativeResolvedCodeIdentityInstallation.supported lower upper
    let matching := SignatureNativeResolvedCodeIdentityInstallation.matching lower upper
    let motion := SignatureNativeResolvedCodeIdentityInstallation.motion lower upper
    let named := SignatureNativeResolvedCodeIdentityInstallation.names lower upper
    let repair := SignatureNativePrefixCodeLineKanRealignment.repairs P ends supported matching
    have same : (SignatureNativeResolvedCodeIdentityInstallation.installation lower upper).restriction =
        namedRestriction ends terminal motion named supported matching repair := rfl
    change KeepsCertificates (SignatureNativeResolvedCodeIdentityInstallation.installation lower upper).restriction
    rw [same]
    intro input entry earlier known
    exact namedCodeLine ends terminal motion named supported matching repair known

end Head

section Tape

variable {host : Host.{u}} {first current final : Scope.{u}}
  {start : Site P.paths first} {site : Site Q.paths current} {finish : Site R.paths final}
  {written : RawSignature} (tape : Tape host site written finish)

private def replayFrom (prior : Replay start site) (known : KeepsCertificates prior.restriction) :
    KeepsCertificates (tape.replayFrom prior).restriction := by
  induction tape with
  | nil _ => exact known
  | cons installed _ tail =>
    exact tail (prior.extend installed.installation) (thenDo known (head installed))

/-- The actual replay of any installed telescope preserves the original
    naming and matching certificates through every composed ancestor. -/
def tapeKeeps : KeepsCertificates tape.replay.restriction :=
  replayFrom tape (Replay.identity site) identity

end Tape

section Table

variable {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}
  (converts : ConversionReplay host.identity host.identity) (external : Kernel host host Admits)
  (applications : ApplicationReads host host Admits)

/-- Actual compiler state advance, carrying the full certificate through
    every supported installed head without an ancestry callback. -/
def advanceInstalled (known : CertifiedExternalFunctions host site) {written : RawType} (installed : Head host site written)
    (identity : Admits (Map.identityMap scope.base)) : CertifiedExternalFunctions host installed.bound :=
  CertifiedExternalFunctions.advance converts external applications known installed identity
    (tapeKeeps (Tape.cons installed (.nil _)))

theorem advanceInstalled_erases (known : CertifiedExternalFunctions host site) {written : RawType}
    (installed : Head host site written) (identity : Admits (Map.identityMap scope.base)) :
    (advanceInstalled converts external applications known installed identity).functions =
      SignatureNativeFreshExternalUniverseTape.ExternalFunctions.advance
        converts external applications known.functions installed identity :=
  rfl

/-- An accepted manual probe of the installed function at the end of an
    entire suffix has exactly the same full declaration certificate. -/
theorem readAfterTape_certifies {written : RawType} (installed : Head host site written)
    {final : Scope.{u}} {finish : Site Q.paths final} {suffix : RawSignature}
    (tail : Tape host installed.bound suffix finish)
    (identity : Admits (Map.identityMap (scope.bind installed.formation).base))
    {token : Nat} {result : SignatureNativeRawCodeFrontend.Read host finish
      (.externalApply (.variable suffix.length) token)}
    (accepted : SignatureNativeFreshExternalUniverseTape.readAfterTape
      converts external applications installed tail identity token = some result) :
    Nonempty (Certificate (P := Q) result.tree.evaluate.endpoint (result.tree.motions result.leaves)) :=
  SignatureNativeFreshExternalUniverseTape.readAfterTape_certifies
    converts external applications installed tail identity (tapeKeeps tail) accepted

end Table

end
end NatCubical.Glue.Sections.SignatureNativeFreshExternalCertificateAncestry
