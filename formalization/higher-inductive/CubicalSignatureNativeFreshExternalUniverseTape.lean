import CubicalSignatureNativeFreshExternalUniverse
import CubicalSignatureNativeRawMemberSlotTransport
import CubicalSignatureNativeExpandedIntervalProofContinuation
import CubicalSignatureNativePositiveOpeningTransport


namespace NatCubical.Glue.Sections.SignatureNativeFreshExternalUniverseTape

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType RawSignature)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsExternalParameterReplay (ScopeChange)
open SignatureKaposiKovacsDisplayedLocalCodes (ScopeWeakening)
open SignatureNativeExpandedIntervalProofContinuation (weakeningRenaming)
open SignatureNativePrefixExternalBindings (oldInput)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads rechecks)
open SignatureKaposiKovacsRawRenaming (term)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeRawCodeFrontend (Read)
open SignatureNativeRawTapeCompiler (Tape Head)
open SignatureNativePrefixTermExpressions (Substitution)
open SignatureNativePrefixCodeMeaningSubstitution (along along_endpoint)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions)
open SignatureNativeRawRetainedIdentityQueries (retainedCode retainedMotion)
open SignatureNativeFreshExternalUniverse (readInstalled readInstalled_certifies)
open SignatureNativePrefixDecodedDeclarationCertificates (Certificate)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixRestrictions (Restriction)
open SignatureNativeRetainedWrittenBoundaries (endpoint motions)
open SignatureNativeRawRetainedIdentityQueries (retained_endpoint)
open SignatureNativeMixedRecipeCompiler (Positive)

universe u

noncomputable section

variable {B : Context.{u}} {P Q : Prefix B} {host : Host.{u}} {scope final : Scope.{u}}
  {site : Site P.paths scope} {finish : Site Q.paths final}
  {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}
  (converts : ConversionReplay host.identity host.identity) (external : Kernel host host Admits)
  (applications : ApplicationReads host host Admits)

/-- A certified code links the exact successful reader result to its
    whole naming, matching and terminal evidence. -/
structure CertifiedRead {P : Prefix B} {scope : Scope.{u}} (host : Host.{u})
    (site : Site P.paths scope) (source : RawTerm) where
  read : Read host site source
  certificate : Certificate (P := P) read.tree.evaluate.endpoint (read.tree.motions read.leaves)

namespace CertifiedRead

/-- Install a decoded declaration using the original boundary and the
    certificate supplied by the actual code reader. -/
def represented {source : RawTerm} (accepted : CertifiedRead host site source)
    (boundary : SignatureNativePrefixGuardedEndpointSource.Boundary accepted.read.tree.evaluate
      (accepted.read.tree.motions accepted.read.leaves)) :
    SignatureNativeRawTapeCompiler.Represented host site source :=
  ⟨accepted.read.tree, accepted.read.leaves, boundary, accepted.certificate.declaration boundary⟩

end CertifiedRead

private def renameCertificate {source target : RawTerm} (same : source = target)
    (original : Read host site source)
    (known : Certificate (P := P) original.tree.evaluate.endpoint (original.tree.motions original.leaves)) :
    Certificate (P := P) (same ▸ original : Read host site target).tree.evaluate.endpoint
      ((same ▸ original : Read host site target).tree.motions (same ▸ original : Read host site target).leaves) := by
  cases same
  exact known

/-- Transport of a declaration certificate through the retained model
    charts of an actually installed telescope. -/
abbrev KeepsCertificates (restriction : Restriction P Q) :=
  ∀ {input : Shape P.paths} {entry : Endpoint input} {motion : Motions entry},
    Certificate (P := P) entry motion →
      Certificate (P := Q) (endpoint restriction entry) (motions restriction motion)

section Replay

variable {written : RawSignature} (tape : Tape host site written finish)
  (identity : Admits (Map.identityMap scope.base))
  {slot token : Nat} (original : Read host site (.externalApply (.variable slot) token))

private abbrev substitution := Substitution.mk tape.replay.comparison.arity
  tape.replay.move.rename.change tape.replay.comparison.lexical

private theorem source :
    term tape.replay.move.rename.index (.externalApply (.variable slot) token) =
      .externalApply (.variable (slot + written.length)) token :=
  congrArg (fun index => RawTerm.externalApply (.variable index) token) (tape.replay_index slot)

include converts external applications identity in

private theorem replayed :
    ∃ actual : Term final.total russellUniverse.{u},
      RawTerm.code host final (.externalApply (.variable (slot + written.length)) token) = some actual ∧
      actual.name = (substitution tape).lexical.thenMap original.tree.evaluate.code.name := by
  obtain ⟨actual, checked, named⟩ :=
    (rechecks converts external applications (.externalApply (.variable slot) token) tape.replay.move
      (tape.replay_admitted identity)).code _ original.tree.checked
  exact ⟨actual, (congrArg (RawTerm.code host final) (source (token := token) tape)).symm.trans checked, named⟩

private abbrev remembered :=
  retainedCode tape.replay.restriction tape.replay.coordinates original.tree.evaluate

private abbrev rememberedMotion :=
  retainedMotion tape.replay.restriction tape.replay.coordinates original.tree.evaluate
    (original.tree.motions original.leaves)

/-- Transport the checked application from its original installed head.
    The ordinary checker replays that source at the exact shifted index,
    and the result keeps the selected universe and its whole motions. -/
def transportRead : Read host finish (.externalApply (.variable (slot + written.length)) token) :=
  let checks := Classical.choose_spec (replayed converts external applications tape identity original)
  let pulled := along (remembered tape original) (substitution tape) checks.1 checks.2
  Read.known pulled ((along_endpoint (remembered tape original) (substitution tape) checks.1 checks.2).symm ▸
    reindexMotions (remembered tape original).endpoint (substitution tape).arity (rememberedMotion tape original))

theorem transportRead_name :
    (transportRead converts external applications tape identity original).tree.evaluate.code.name =
      tape.replay.move.rename.change.thenMap original.tree.evaluate.code.name :=
  (Classical.choose_spec (replayed converts external applications tape identity original)).2

theorem transportRead_endpoint :
    (transportRead converts external applications tape identity original).tree.evaluate.endpoint =
      SignatureNativePrefixCodeMeaningSubstitution.earlierEndpoint (remembered tape original) (substitution tape) :=
  let checks := Classical.choose_spec (replayed converts external applications tape identity original)
  along_endpoint (remembered tape original) (substitution tape) checks.1 checks.2

/-- Once the installed ancestry has preserved certificates, the actual
    source replay preserves the full certificate by the literal arity
    pieced together by the tape. -/
def transportCertificate (keeps : KeepsCertificates tape.replay.restriction)
    (earlier : Certificate (P := P) original.tree.evaluate.endpoint (original.tree.motions original.leaves)) :
    Certificate (P := Q) (transportRead converts external applications tape identity original).tree.evaluate.endpoint
      ((transportRead converts external applications tape identity original).tree.motions
        (transportRead converts external applications tape identity original).leaves) :=
  let kept := (keeps earlier).changeEndpoint
    (retained_endpoint tape.replay.restriction tape.replay.coordinates original.tree.evaluate).symm
  let pulled := kept.reindex (substitution tape).arity (Q.generated_supported finish.generated)
    (Q.generated_supported (SignatureNativeRetainedWrittenBoundaries.site tape.replay.restriction tape.replay.coordinates
      site).generated)
  pulled.changeEndpoint (transportRead_endpoint converts external applications tape identity original).symm

end Replay

section Installed

variable {first : RawType} (installed : Head host site first)
  {suffix : RawSignature} (tail : Tape host installed.bound suffix finish)
  (identity : Admits (Map.identityMap (scope.bind installed.formation).base))

private def transportFresh {token : Nat}
    (original : Read host installed.bound (.externalApply (.variable 0) token)) :
    Read host finish (.externalApply (.variable suffix.length) token) :=
  (congrArg (fun slot => RawTerm.externalApply (.variable slot) token) (Nat.zero_add suffix.length)) ▸
    transportRead converts external applications tail identity original

/-- Read the actual fresh external function after an arbitrary installed
    suffix. No body or retained-source callback is supplied. -/
def readAfterTape (token : Nat) :
    Option (Read host finish (.externalApply (.variable suffix.length) token)) :=
  (readInstalled site installed token).map (transportFresh converts external applications installed tail identity)

theorem readAfterTape_replays {token : Nat}
    {original : Read host installed.bound (.externalApply (.variable 0) token)}
    (selected : readInstalled site installed token = some original) :
    readAfterTape converts external applications installed tail identity token =
      some (transportFresh converts external applications installed tail identity original) :=
  congrArg (Option.map (transportFresh converts external applications installed tail identity)) selected

/-- A successful transported fresh function retains the certificate of
    the actual selected read at its exact shifted source address. -/
theorem readAfterTape_certifies (keeps : KeepsCertificates tail.replay.restriction) {token : Nat}
    {result : Read host finish (.externalApply (.variable suffix.length) token)}
    (accepted : readAfterTape converts external applications installed tail identity token = some result) :
    Nonempty (Certificate (P := Q) result.tree.evaluate.endpoint (result.tree.motions result.leaves)) := by
  obtain ⟨original, selected, same⟩ := Option.map_eq_some_iff.mp accepted
  cases same
  let known := Classical.choice (readInstalled_certifies site installed selected)
  exact ⟨renameCertificate _ _ (transportCertificate converts external applications tail identity original keeps known)⟩

end Installed

/-- The external function table of an actually reached native scope.
    Each stored source is indexed by its exact literal address. -/
structure ExternalFunctions (host : Host.{u}) (site : Site P.paths scope) where
  atAddress : (slot token : Nat) → Option (Read host site (.externalApply (.variable slot) token))

namespace ExternalFunctions

def empty (host : Host.{u}) (site : Site P.paths scope) : ExternalFunctions host site :=
  ⟨fun _ _ => none⟩

variable (functions : ExternalFunctions host site) {written : RawType} (head : Head host site written)
  (identity : Admits (Map.identityMap scope.base))

private def single : Tape host site [written] head.bound :=
  .cons head (.nil _)

/-- Install the current fresh product and retain all previous entries
    along the actual one-head native tape. -/
def advance : ExternalFunctions host head.bound where
  atAddress
    | 0, token => readInstalled site head token
    | slot + 1, token =>
      (functions.atAddress slot token).map (transportRead converts external applications (single head) identity)

theorem advance_fresh (token : Nat) :
    (advance converts external applications functions head identity).atAddress 0 token =
      readInstalled site head token :=
  rfl

theorem advance_older (slot token : Nat) :
    (advance converts external applications functions head identity).atAddress (slot + 1) token =
      (functions.atAddress slot token).map (transportRead converts external applications (single head) identity) :=
  rfl

/-- Try the installed table only at literal external function addresses. -/
def read (functions : ExternalFunctions host site) :
    (source : RawTerm) → Option (Read host site source)
  | .externalApply (.variable slot) token => functions.atAddress slot token
  | _ => none

section ExternalBinder

variable (domain : Fibrant.{u+1,u} scope.base) (admitted : Admits domain.family.projection)

private def openedChange : ScopeChange scope (scope.underExternal domain) where
  base := domain.family.projection
  rename := weakeningRenaming (ScopeWeakening.external scope domain)
  parameters := Map.equal_of_apply_eq fun point => (domain.family.reindexFamilyMap scope.parameters).over point

private def openedSubstitution : Substitution (site.externalBinder domain) site :=
  ⟨oldInput site.parameter domain, (domain.reindex scope.parameters).family.projection, site.external_chart_old domain⟩

variable {slot token : Nat} (original : Read host site (.externalApply (.variable slot) token))

include converts external applications admitted in
private theorem underExternal_replayed :
    ∃ code : Term (scope.underExternal domain).total russellUniverse.{u},
      RawTerm.code host (scope.underExternal domain) (.externalApply (.variable slot) token) = some code ∧
      code.name = (openedSubstitution (site := site) domain).lexical.thenMap original.tree.evaluate.code.name :=
  (rechecks converts external applications (.externalApply (.variable slot) token) (openedChange domain) admitted).code
    _ original.tree.checked

private def underExternalRead :
    Read host (site.externalBinder domain) (.externalApply (.variable slot) token) :=
  let checked := Classical.choose_spec (underExternal_replayed converts external applications domain admitted original)
  let earlier := original.tree.evaluate
  let sub := openedSubstitution (site := site) domain
  Read.known (along earlier sub checked.1 checked.2) ((along_endpoint earlier sub checked.1 checked.2).symm ▸
    reindexMotions earlier.endpoint sub.arity (original.tree.motions original.leaves))

private def underExternalCertificate
    (known : Certificate (P := P) original.tree.evaluate.endpoint (original.tree.motions original.leaves)) :
    Certificate (P := P) (underExternalRead converts external applications domain admitted original).tree.evaluate.endpoint
      ((underExternalRead converts external applications domain admitted original).tree.motions
        (underExternalRead converts external applications domain admitted original).leaves) :=
  let checked := Classical.choose_spec (underExternal_replayed converts external applications domain admitted original)
  let earlier := original.tree.evaluate
  let sub := openedSubstitution (site := site) domain
  ((known.reindex sub.arity (P.generated_supported (site.externalBinder domain).generated)
    (P.generated_supported site.generated)).changeEndpoint
      (along_endpoint earlier sub checked.1 checked.2).symm)

/-- External binders retain the original addresses and use the actual
    pulled argument and lexical chart of the opened scope. -/
def externalBinder (functions : ExternalFunctions host site) : ExternalFunctions host (site.externalBinder domain) where
  atAddress slot token := (functions.atAddress slot token).map
    (underExternalRead converts external applications domain admitted)

theorem externalBinder_replays (functions : ExternalFunctions host site)
    (found : functions.atAddress slot token = some original) :
    (externalBinder converts external applications domain admitted functions).atAddress slot token =
      some (underExternalRead converts external applications domain admitted original) :=
  congrArg (Option.map (underExternalRead converts external applications domain admitted)) found

/-- A successful outer lexical opening uses the original certificate
    of the function result at that address, pulled along its real chart. -/
theorem externalBinder_certifies (functions : ExternalFunctions host site)
    (certifies : ∀ {slot token} {result : Read host site (.externalApply (.variable slot) token)},
      functions.atAddress slot token = some result →
        Nonempty (Certificate (P := P) result.tree.evaluate.endpoint (result.tree.motions result.leaves)))
    {slot token : Nat} {returned : Read host (site.externalBinder domain) (.externalApply (.variable slot) token)}
    (found : (externalBinder converts external applications domain admitted functions).atAddress slot token = some returned) :
    Nonempty (Certificate (P := P) returned.tree.evaluate.endpoint (returned.tree.motions returned.leaves)) := by
  obtain ⟨original, readAt, same⟩ := Option.map_eq_some_iff.mp found
  cases same
  exact ⟨underExternalCertificate converts external applications domain admitted original (Classical.choice (certifies readAt))⟩

end ExternalBinder

section PositiveBinder

variable {domainSource : RawTerm} {domainCode : Term scope.total russellUniverse.{u}}
  (binder : Positive host site domainSource domainCode) (admitted : Admits (Map.identityMap scope.base))
  {slot token : Nat} (original : Read host site (.externalApply (.variable slot) token))

include converts external applications admitted in
private theorem underPositive_replayed :
    ∃ code : Term (scope.decoded domainCode).total russellUniverse.{u},
      RawTerm.code host (scope.decoded domainCode) (.externalApply (.variable (slot + 1)) token) = some code ∧
      code.name = binder.substitution.lexical.thenMap original.tree.evaluate.code.name :=
  (rechecks converts external applications (.externalApply (.variable slot) token) (Positive.scopeChange scope domainCode)
    admitted).code _ original.tree.checked

/-- Replay the original external call under the actual new recursive
    binder. Its whole endpoint and motion are pulled along the opened site. -/
def underPositiveRead : Read host binder.opened (.externalApply (.variable (slot + 1)) token) :=
  let checked := Classical.choose_spec (underPositive_replayed converts external applications binder admitted original)
  let earlier := original.tree.evaluate
  let sub := binder.substitution
  Read.known (along earlier sub checked.1 checked.2) ((along_endpoint earlier sub checked.1 checked.2).symm ▸
    reindexMotions earlier.endpoint sub.arity (original.tree.motions original.leaves))

theorem underPositiveRead_name :
    (underPositiveRead converts external applications binder admitted original).tree.evaluate.code.name =
      binder.substitution.lexical.thenMap original.tree.evaluate.code.name :=
  (Classical.choose_spec (underPositive_replayed converts external applications binder admitted original)).2

theorem underPositiveRead_endpoint :
    (underPositiveRead converts external applications binder admitted original).tree.evaluate.endpoint =
      SignatureNativePrefixCodeMeaningSubstitution.earlierEndpoint original.tree.evaluate binder.substitution :=
  let checked := Classical.choose_spec (underPositive_replayed converts external applications binder admitted original)
  along_endpoint original.tree.evaluate binder.substitution checked.1 checked.2

private def underPositiveCertificate
    (known : Certificate (P := P) original.tree.evaluate.endpoint (original.tree.motions original.leaves)) :
    Certificate (P := P) (underPositiveRead converts external applications binder admitted original).tree.evaluate.endpoint
      ((underPositiveRead converts external applications binder admitted original).tree.motions
        (underPositiveRead converts external applications binder admitted original).leaves) :=
  let checked := Classical.choose_spec (underPositive_replayed converts external applications binder admitted original)
  let earlier := original.tree.evaluate
  let sub := binder.substitution
  ((known.reindex sub.arity (P.generated_supported binder.opened.generated)
    (P.generated_supported site.generated)).changeEndpoint
      (along_endpoint earlier sub checked.1 checked.2).symm)

def positiveBinder (functions : ExternalFunctions host site) : ExternalFunctions host binder.opened where
  atAddress
    | 0, _ => none
    | slot + 1, token => (functions.atAddress slot token).map
      (underPositiveRead converts external applications binder admitted)

theorem positiveBinder_zero (functions : ExternalFunctions host site) (token : Nat) :
    (positiveBinder converts external applications binder admitted functions).atAddress 0 token = none := rfl

theorem positiveBinder_replays (functions : ExternalFunctions host site)
    (found : functions.atAddress slot token = some original) :
    (positiveBinder converts external applications binder admitted functions).atAddress (slot + 1) token =
      some (underPositiveRead converts external applications binder admitted original) :=
  congrArg (Option.map (underPositiveRead converts external applications binder admitted)) found

end PositiveBinder

section Run

/-- Iterate the actual installed external-function tables along a
    telescope, preserving the exact head selected at every step. -/
def run : {P Q : Prefix B} → {scope final : Scope.{u}} → {site : Site P.paths scope} →
    {finish : Site Q.paths final} → {written : RawSignature} → Tape host site written finish →
    Admits (Map.identityMap scope.base) → ExternalFunctions host site → ExternalFunctions host finish
  | _, _, _, _, _, _, _, .nil _, _, table => table
  | _, _, _, _, _, _, _, .cons installed tail, identity, table =>
    run tail identity (advance converts external applications table installed identity)
termination_by structural _ _ _ _ _ _ _ tape _ _ => tape

theorem run_older {written : RawSignature} (tape : Tape host site written finish)
    (identity : Admits (Map.identityMap scope.base)) (table : ExternalFunctions host site)
    {slot token : Nat} (present : (table.atAddress slot token).isSome) :
    ((run converts external applications tape identity table).atAddress (slot + written.length) token).isSome := by
  induction tape generalizing slot with
  | nil _ => simpa only [run, List.length_nil, Nat.add_zero] using present
  | @cons _ _ _ _ _ _ _ tail installed _ rest =>
    have address : slot + (tail.length + 1) = (slot + 1) + tail.length :=
      (Nat.add_assoc slot tail.length 1).symm.trans (Nat.add_right_comm slot tail.length 1)
    rw [List.length_cons, address]
    exact rest identity (advance converts external applications table installed identity) (slot := slot + 1)
      (by simpa only [advance_older, Option.isSome_map] using present)

theorem run_fresh {written : RawType} (head : Head host site written)
    {suffix : RawSignature} (tail : Tape host head.bound suffix finish)
    (identity : Admits (Map.identityMap scope.base)) (table : ExternalFunctions host site) {token : Nat}
    (present : (readInstalled site head token).isSome) :
    ((run converts external applications (.cons head tail) identity table).atAddress suffix.length token).isSome := by
  have available : ((advance converts external applications table head identity).atAddress 0 token).isSome :=
    present
  have shifted := run_older converts external applications tail identity
    (advance converts external applications table head identity) available
  change ((run converts external applications tail identity
    (advance converts external applications table head identity)).atAddress suffix.length token).isSome
  exact (congrArg (fun address => ((run converts external applications tail identity
    (advance converts external applications table head identity)).atAddress address token).isSome)
    (Nat.zero_add suffix.length)) ▸ shifted

end Run

/-- Every successful function lookup at a retained address has the
    certificate of that very read. -/
def Certifies (functions : ExternalFunctions host site) : Prop :=
  ∀ {slot token : Nat} {returned : Read host site (.externalApply (.variable slot) token)},
    functions.atAddress slot token = some returned →
      Nonempty (Certificate (P := P) returned.tree.evaluate.endpoint (returned.tree.motions returned.leaves))

theorem positiveBinder_certifies {domainSource : RawTerm} {domainCode : Term scope.total russellUniverse.{u}}
    (binder : Positive host site domainSource domainCode) (admitted : Admits (Map.identityMap scope.base))
    (functions : ExternalFunctions host site) (previous : Certifies functions) :
    Certifies (positiveBinder converts external applications binder admitted functions) := by
  intro slot token output found
  cases slot with
  | zero => cases found
  | succ slot =>
    obtain ⟨original, readAt, same⟩ := Option.map_eq_some_iff.mp found
    cases same
    exact ⟨underPositiveCertificate converts external applications binder admitted original (Classical.choice (previous readAt))⟩

theorem advance_certifies (functions : ExternalFunctions host site)
    (previous : Certifies functions) {written : RawType} (head : Head host site written)
    (identity : Admits (Map.identityMap scope.base)) (keeps : KeepsCertificates (single head).replay.restriction) :
    Certifies (advance converts external applications functions head identity) := by
  intro slot token output found
  cases slot with
  | zero => exact readInstalled_certifies site head found
  | succ slot =>
    obtain ⟨original, readAt, same⟩ := Option.map_eq_some_iff.mp found
    cases same
    exact ⟨transportCertificate converts external applications (single head) identity original keeps
      (Classical.choice (previous readAt))⟩

end ExternalFunctions

/-- The executable selection is unchanged. The packet additionally
    proves that each actual answer carries its declaration evidence. -/
structure CertifiedExternalFunctions {P : Prefix B} {scope : Scope.{u}} (host : Host.{u})
    (site : Site P.paths scope) where
  functions : ExternalFunctions host site
  certifies : functions.Certifies

namespace CertifiedExternalFunctions

def empty (host : Host.{u}) (site : Site P.paths scope) : CertifiedExternalFunctions host site :=
  ⟨ExternalFunctions.empty host site, fun impossible => by cases impossible⟩

def externalBinder (domain : Fibrant.{u+1,u} scope.base) (admitted : Admits domain.family.projection)
    (known : CertifiedExternalFunctions host site) : CertifiedExternalFunctions host (site.externalBinder domain) :=
  ⟨ExternalFunctions.externalBinder converts external applications domain admitted known.functions,
    ExternalFunctions.externalBinder_certifies converts external applications domain admitted known.functions known.certifies⟩

/-- Keep each certificate paired with the exact original call after the
    checker has weakened it into the new positive scope. -/
def positiveBinder {domainSource : RawTerm} {domainCode : Term scope.total russellUniverse.{u}}
    (binder : Positive host site domainSource domainCode) (admitted : Admits (Map.identityMap scope.base))
    (known : CertifiedExternalFunctions host site) : CertifiedExternalFunctions host binder.opened :=
  ⟨ExternalFunctions.positiveBinder converts external applications binder admitted known.functions,
    ExternalFunctions.positiveBinder_certifies converts external applications binder admitted known.functions known.certifies⟩

def advance (known : CertifiedExternalFunctions host site) {written : RawType} (head : Head host site written)
    (identity : Admits (Map.identityMap scope.base))
    (keeps : KeepsCertificates (ExternalFunctions.single head).replay.restriction) :
    CertifiedExternalFunctions host head.bound :=
  ⟨ExternalFunctions.advance converts external applications known.functions head identity,
    ExternalFunctions.advance_certifies converts external applications known.functions known.certifies head identity keeps⟩

/-- The actual lookup, paired with its naming and matching certificate. -/
def read (known : CertifiedExternalFunctions host site) :
    (source : RawTerm) → Option (CertifiedRead host site source)
  | .externalApply (.variable slot) token =>
    (known.functions.atAddress slot token).attach.map fun selected =>
      ⟨selected.val, Classical.choice (known.certifies selected.property)⟩
  | _ => none

theorem positiveBinder_read_replays {domainSource : RawTerm} {domainCode : Term scope.total russellUniverse.{u}}
    (binder : Positive host site domainSource domainCode) (admitted : Admits (Map.identityMap scope.base))
    (known : CertifiedExternalFunctions host site) {slot token : Nat}
    {original : Read host site (.externalApply (.variable slot) token)}
    (stored : known.functions.atAddress slot token = some original) :
    ∃ returned : CertifiedRead host binder.opened (.externalApply (.variable (slot + 1)) token),
      (positiveBinder converts external applications binder admitted known).read (.externalApply (.variable (slot + 1)) token) =
        some returned ∧
      returned.read = ExternalFunctions.underPositiveRead converts external applications binder admitted original := by
  let functions := positiveBinder converts external applications binder admitted known
  have found : functions.functions.atAddress (slot + 1) token =
      some (ExternalFunctions.underPositiveRead converts external applications binder admitted original) :=
    ExternalFunctions.positiveBinder_replays converts external applications binder admitted original known.functions stored
  let returned := ExternalFunctions.underPositiveRead converts external applications binder admitted original
  refine ⟨⟨returned, Classical.choice (functions.certifies found)⟩, ?_, rfl⟩
  change ((functions.functions.atAddress (slot + 1) token).attach.map fun selected =>
    (⟨selected.val, Classical.choice (functions.certifies selected.property)⟩ :
      CertifiedRead host binder.opened (.externalApply (.variable (slot + 1)) token))) = _
  rw [Option.attach_eq_some _ ⟨returned, found⟩, Option.map_some]

private theorem erase_attached {A D : Type (u+3)} (answer : Option A)
    (pack : {value // answer = some value} → D) (unpack : D → A)
    (keeps : ∀ selected, unpack (pack selected) = selected.val) :
    (answer.attach.map pack).map unpack = answer := by
  cases answer with
  | none => rfl
  | some value => exact congrArg some (keeps ⟨value, rfl⟩)

theorem read_erases (known : CertifiedExternalFunctions host site) (source : RawTerm) :
    (read known source).map CertifiedRead.read = known.functions.read source := by
  cases source with
  | externalApply function token =>
    cases function <;> try rfl
    case «variable» slot =>
      exact erase_attached (known.functions.atAddress slot token)
        (fun selected => (⟨selected.val, Classical.choice (known.certifies selected.property)⟩ :
          CertifiedRead host site (.externalApply (.variable slot) token))) CertifiedRead.read (fun _ => rfl)
  | _ => rfl

end CertifiedExternalFunctions

end
end NatCubical.Glue.Sections.SignatureNativeFreshExternalUniverseTape
