import CubicalSignatureNativeRawMemberIdentity
import CubicalSignatureNativeWrittenBoundarySubstitution

namespace NatCubical.Glue.Sections.SignatureNativeRawMemberSectionTransport

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term MemberAt)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureLexicalTypeClosure (Value)
open SignatureLexicalChartReindex (MemberChart observeMember)
open SignatureMemberConversionReplay (ConversionReplay member_replays)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Morphism)
open SignatureNativePrefixTermExpressions (Substitution)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions projection)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions)
open SignatureNativePrefixDecodedMemberSites (liftValue liftValue_over lifted_name)
open SignatureNativePrefixCheckedEndpointBoundaries (ValueRead)
open SignatureNativeRawMemberIdentity (SectionRead readFrom)
open SignatureNativePrefixCodeMeaningSubstitution (along along_endpoint)
open SignatureFormedValueReplay (coreReads)
open SignatureKaposiKovacsRecursiveBasedReplay (ValueReplay)
open SignatureKaposiKovacsExternalParameterReplay (ScopeChange)
open SignatureKaposiKovacsRawRenaming (term)

universe u

noncomputable section
set_option maxHeartbeats 1000000

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {old next : Scope.{u}}
  {origin : Site P.paths old} {site : Site P.paths next} {code raw movedCode moved : RawTerm}
  (domain : Meaning host origin code) (motion : Motions domain.endpoint) (sub : Substitution site origin)
  {shifted : Term next.total russellUniverse.{u}}
  (checked : RawTerm.code host next movedCode = some shifted)
  (names : shifted.name = sub.lexical.thenMap domain.code.name)

abbrev pulledCode := along domain sub checked names

abbrev pulledMotion : Motions (pulledCode domain sub checked names).endpoint :=
  (along_endpoint domain sub checked names).symm ▸ reindexMotions domain.endpoint sub.arity motion

/-- Reidentify the exact endpoint of a checked section without
    rebuilding its source read or native payload. -/
def retagRead {entry entry' : Endpoint site.input} (same : entry = entry') {paths : Motions entry}
    (read : ValueRead paths host site moved) (atSite : read.index = Morphism.id site.input) :
    {next : ValueRead (same ▸ paths) host site moved // next.index = Morphism.id site.input} := by
  cases same
  exact ⟨read, atSite⟩

variable (before : SectionRead domain motion raw)

private abbrev payload := sub.arity.thenMap before.value.native

private theorem payload_fits :
    (payload domain motion sub before).thenMap (projection domain.endpoint motion) =
      (Morphism.id site.input).thenMap sub.arity := by
  calc
    _ = sub.arity.thenMap before.value.index := Morphism.ext (funext fun _ => rfl)
    _ = _ := by
      rw [before.sectionAt]
      exact Morphism.ext (funext fun _ => rfl)

private abbrev valueAt := liftValue domain.endpoint motion sub.arity (Morphism.id site.input)
  (payload domain motion sub before) (payload_fits domain motion sub before)

abbrev liftedPayload := @valueAt

variable {outcome : Value next.total} {newCode : Map next.total russellUniverse.{u}}
  {member : MemberAt newCode}
  (found : RawTerm.elaborate host next moved = some outcome)
  (erased : outcome.eraseCore = some (.member newCode member))
  (observed : MemberChart sub.lexical before.value.member member)

private def atPullback : ValueRead (reindexMotions domain.endpoint sub.arity motion) host site moved where
  lexical := outcome
  checked := found
  code := newCode
  member := member
  erased := erased
  native := valueAt domain motion sub before
  observes X := (congrArg (site.chart X).thenMap observed.observed).trans
    ((congrArg (fun map => map.thenMap (observeMember before.value.member)) (sub.chart X)).trans
      ((congrArg (sub.arity.map X).thenMap (before.value.observes X)).trans
        (lifted_name domain.endpoint motion sub.arity (Morphism.id site.input)
          (payload domain motion sub before) (payload_fits domain motion sub before) X).symm))

/-- An already interpreted member is an operand at the actual pulled
    code. Its whole payload is the Cartesian lift of the old section;
    the new lexical read is the source checker's own outcome. -/
def pull : SectionRead (pulledCode domain sub checked names) (pulledMotion domain motion sub checked names) moved := by
  let carried := retagRead (along_endpoint domain sub checked names).symm
    (atPullback domain motion sub before found erased observed)
    (liftValue_over domain.endpoint motion sub.arity (Morphism.id site.input)
      (payload domain motion sub before) (payload_fits domain motion sub before))
  exact ⟨carried.val, carried.property⟩

theorem retagRead_lexical {entry entry' : Endpoint site.input} (same : entry = entry')
    {paths : Motions entry} (read : ValueRead paths host site moved)
    (atSite : read.index = Morphism.id site.input) :
    (retagRead same read atSite).val.lexical = read.lexical := by
  cases same
  rfl

theorem pull_lexical : (pull domain motion sub checked names before found erased observed).value.lexical = outcome :=
  retagRead_lexical _ _ _

private theorem retagRead_native {entry entry' : Endpoint site.input} (same : entry = entry')
    {paths : Motions entry} (read : ValueRead paths host site moved)
    (atSite : read.index = Morphism.id site.input) :
    HEq (retagRead same read atSite).val.native read.native := by
  cases same
  rfl

theorem pull_native :
    HEq (pull domain motion sub checked names before found erased observed).value.native
      (liftValue domain.endpoint motion sub.arity (Morphism.id site.input) (sub.arity.thenMap before.value.native)
        (payload_fits domain motion sub before)) :=
  retagRead_native _ _ _

variable (converts : ConversionReplay host.identity host.identity)

include converts in
/-- The earlier host conversion supplies the selected operand at the
    pulled code. The native lookup need not choose a fresh member. -/
theorem pull_select {first : MemberAt domain.code.name}
    (accepted : host.atMember domain.code before.value.lexical = some first) :
    (pull domain motion sub checked names before found erased observed).select.isSome := by
  have earlier := accepted
  unfold Host.atMember at earlier
  rw [before.value.erased] at earlier
  obtain ⟨next, later, _⟩ := member_replays host.identity host.identity converts sub.lexical observed names earlier
  apply (pull domain motion sub checked names before found erased observed).select_exact.mpr
  have recognized : host.atMember shifted outcome = some next := by
    unfold Host.atMember
    rw [erased]
    exact later
  change (host.atMember shifted
    (pull domain motion sub checked names before found erased observed).value.lexical).isSome
  rw [pull_lexical, recognized]
  rfl

section Recheck

variable {move : ScopeChange old next} (reads : SignatureNativeWrittenBoundarySubstitution.SiteChange move origin site)
  (accepted : RawTerm.code host next (term move.rename.index code) = some shifted)
  (codeNames : shifted.name = move.rename.change.thenMap domain.code.name)

private abbrev substitution := (⟨reads.arity, move.rename.change, reads.lexical⟩ : Substitution site origin)

abbrev recheckedCode := pulledCode domain (substitution reads) accepted codeNames

abbrev recheckedMotion := pulledMotion domain motion (substitution reads) accepted codeNames

include converts in
/-- Reuse an interpreted operand at a structurally rechecked written
    occurrence. The output is a successful native identity-operand
    query in the new scope. -/
theorem find (prior : SectionRead domain motion raw)
    (valueReplay : ValueReplay host host move raw (term move.rename.index raw))
    {oldMember : MemberAt domain.code.name}
    (selected : host.atMember domain.code prior.value.lexical = some oldMember) :
    ∃ next : SectionRead (recheckedCode domain reads accepted codeNames)
        (recheckedMotion domain motion reads accepted codeNames) (term move.rename.index raw),
      next.select.isSome := by
  obtain ⟨outcome, found, observed⟩ := valueReplay prior.value.lexical prior.value.checked
  obtain ⟨_, erased, chart⟩ := coreReads.erase observed _ prior.value.erased
  cases chart with
  | member compared =>
    exact ⟨pull domain motion (substitution reads) accepted codeNames prior found erased compared,
      pull_select domain motion (substitution reads) accepted codeNames prior found erased compared converts selected⟩

include converts in
/-- The ordinary raw identity reader obtains both pulled operands by
    recursion on the original lexical reads. Its output carries the
    actual native family and motion of the transported identity. -/
theorem identity {left right : RawTerm}
    (first : SectionRead domain motion left) (last : SectionRead domain motion right)
    (leftReplay : ValueReplay host host move left (term move.rename.index left))
    (rightReplay : ValueReplay host host move right (term move.rename.index right))
    {a b : MemberAt domain.code.name}
    (leftSelected : host.atMember domain.code first.value.lexical = some a)
    (rightSelected : host.atMember domain.code last.value.lexical = some b) :
    ∃ (first' : SectionRead (recheckedCode domain reads accepted codeNames)
          (recheckedMotion domain motion reads accepted codeNames) (term move.rename.index left))
      (last' : SectionRead (recheckedCode domain reads accepted codeNames)
          (recheckedMotion domain motion reads accepted codeNames) (term move.rename.index right)),
      (readFrom (recheckedCode domain reads accepted codeNames)
        (recheckedMotion domain motion reads accepted codeNames) first' last').isSome := by
  obtain ⟨first', selectedFirst⟩ := find domain motion converts reads accepted codeNames first leftReplay leftSelected
  obtain ⟨last', selectedLast⟩ := find domain motion converts reads accepted codeNames last rightReplay rightSelected
  obtain ⟨_, firstAt⟩ := Option.isSome_iff_exists.mp selectedFirst
  obtain ⟨_, lastAt⟩ := Option.isSome_iff_exists.mp selectedLast
  exact ⟨first', last', by rw [readFrom, firstAt, lastAt]; rfl⟩

end Recheck
end
end NatCubical.Glue.Sections.SignatureNativeRawMemberSectionTransport
