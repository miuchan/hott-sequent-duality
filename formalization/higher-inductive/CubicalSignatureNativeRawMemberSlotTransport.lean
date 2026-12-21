import CubicalSignatureNativeRawRetainedIdentityQueries

namespace NatCubical.Glue.Sections.SignatureNativeRawMemberSlotTransport

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsExternalParameterReplay (ScopeChange)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads rechecks)
open SignatureKaposiKovacsRecursiveBasedReplay (ValueReplay)
open SignatureKaposiKovacsRawRenaming (term)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureFormedValueReplay (coreReads)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixTermExpressions (Substitution)
open SignatureNativeRawMemberIdentity (SectionRead)
open SignatureNativeRawMemberSectionTransport (liftedPayload pulledCode pulledMotion pull pull_native)
open SignatureNativeRawRetainedIdentityQueries (retainedCode retainedMotion retain)
open SignatureNativeCheckedTapeBoundaryReplay (Replay)
open SignatureNativeRawTapeCompiler (Tape)

universe u

noncomputable section

/-- A written member has an actual native section and the complete
    interpretation of its declared family on the same site. -/
structure MemberRead {B : Context.{u}} {P : Prefix B} {scope : Scope.{u}}
    (host : Host.{u}) (site : Site P.paths scope) (source : RawTerm) where
  typeSource : RawTerm
  type : Meaning host site typeSource
  paths : Motions type.endpoint
  sectionRead : SectionRead type paths source

section SectionTransport

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {old next : Scope.{u}}
  {origin : Site P.paths old} {site : Site P.paths next} {code raw movedCode moved : RawTerm}
  (domain : Meaning host origin code) (motion : Motions domain.endpoint)
  (move : ScopeChange old next)
  (sub : Substitution site origin) (same : sub.lexical = move.rename.change)
  {shifted : Term next.total russellUniverse.{u}}
  (checked : RawTerm.code host next movedCode = some shifted)
  (names : shifted.name = sub.lexical.thenMap domain.code.name)
  (prior : SectionRead domain motion raw)

include same in
/-- Reading the weakened member preserves the whole native section.
    Conversion at a subsequently requested operand type remains a
    separate call to the ordinary checker. -/
theorem section_exists (valueReplay : ValueReplay host host move raw moved) :
    ∃ carried : SectionRead (pulledCode domain sub checked names) (pulledMotion domain motion sub checked names) moved,
      HEq carried.value.native (liftedPayload domain motion sub prior) := by
  obtain ⟨outcome, found, observed⟩ := valueReplay prior.value.lexical prior.value.checked
  obtain ⟨_, erased, chart⟩ := coreReads.erase (same.symm ▸ observed) _ prior.value.erased
  cases chart with
  | member compared =>
    exact ⟨pull domain motion sub checked names prior found erased compared,
      pull_native domain motion sub checked names prior found erased compared⟩

end SectionTransport

section Reindex

variable {B : Context.{u}} {P : Prefix B} {old final : Scope.{u}}
  {origin : Site P.paths old} {finish : Site P.paths final} {host : Host.{u}} {raw : RawTerm}
  (prior : MemberRead host origin raw) (move : ScopeChange old final)
  (sub : Substitution finish origin) (same : sub.lexical = move.rename.change)
  {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}
  (converts : ConversionReplay host.identity host.identity) (external : Kernel host host Admits)
  (applications : ApplicationReads host host Admits) (admitted : Admits move.base)

include same converts external applications admitted in
private theorem checked_type :
    ∃ shifted : Term final.total russellUniverse.{u},
      RawTerm.code host final (term move.rename.index prior.typeSource) = some shifted ∧
        shifted.name = sub.lexical.thenMap prior.type.code.name := by
  obtain ⟨shifted, accepted, names⟩ :=
    (rechecks converts external applications prior.typeSource move admitted).code _ prior.type.checked
  exact ⟨shifted, accepted, names.trans
    (congrArg (fun chart : Map final.total old.total => chart.thenMap prior.type.code.name) same.symm)⟩

private abbrev check := (Classical.choose_spec (checked_type prior move sub same converts external applications admitted)).1
private abbrev typeNames := (Classical.choose_spec (checked_type prior move sub same converts external applications admitted)).2

local notation "Check" => check prior move sub same converts external applications admitted
local notation "Names" => typeNames prior move sub same converts external applications admitted

private theorem existing :
    ∃ carried : SectionRead (pulledCode prior.type sub Check Names) (pulledMotion prior.type prior.paths sub Check Names)
        (term move.rename.index raw),
      HEq carried.value.native (liftedPayload prior.type prior.paths sub prior.sectionRead) :=
  section_exists prior.type prior.paths move sub same Check Names prior.sectionRead
    (rechecks converts external applications raw move admitted)

/-- Reindex a member in the actual native scope. The original raw
    checker supplies the new written read and the old payload is
    pulled along the native arity map. -/
def reindex : MemberRead host finish (term move.rename.index raw) where
  typeSource := term move.rename.index prior.typeSource
  type := pulledCode prior.type sub Check Names
  paths := pulledMotion prior.type prior.paths sub Check Names
  sectionRead := Classical.choose (existing prior move sub same converts external applications admitted)

theorem reindex_native :
    HEq (reindex prior move sub same converts external applications admitted).sectionRead.value.native
      (liftedPayload prior.type prior.paths sub prior.sectionRead) :=
  Classical.choose_spec (existing prior move sub same converts external applications admitted)

theorem reindex_type :
    (reindex prior move sub same converts external applications admitted).type.code.name =
      sub.lexical.thenMap prior.type.code.name :=
  Names

end Reindex

section Replay

variable {B : Context.{u}} {P Q : Prefix B} {old final : Scope.{u}}
  {origin : Site P.paths old} {finish : Site Q.paths final} {host : Host.{u}} {raw : RawTerm}
  (prior : MemberRead host origin raw) (replay : Replay origin finish)
  {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}
  (converts : ConversionReplay host.identity host.identity) (external : Kernel host host Admits)
  (applications : ApplicationReads host host Admits) (admitted : Admits replay.move.base)

private abbrev remembered : MemberRead host
    (SignatureNativeRetainedWrittenBoundaries.site replay.restriction replay.coordinates origin) raw where
  typeSource := prior.typeSource
  type := retainedCode replay.restriction replay.coordinates prior.type
  paths := retainedMotion replay.restriction replay.coordinates prior.type prior.paths
  sectionRead := retain replay.restriction replay.coordinates prior.type prior.paths prior.sectionRead

private abbrev substitution :=
  Substitution.mk replay.comparison.arity replay.move.rename.change replay.comparison.lexical

/-- Carry the native member and its type through the actual installed
    restriction and the raw scope renaming. -/
def interpret : MemberRead host finish (term replay.move.rename.index raw) :=
  reindex (remembered prior replay) replay.move (substitution replay) rfl converts external applications admitted

theorem interpret_native :
    HEq (interpret prior replay converts external applications admitted).sectionRead.value.native
      (liftedPayload (remembered prior replay).type (remembered prior replay).paths (substitution replay)
        (remembered prior replay).sectionRead) :=
  reindex_native (remembered prior replay) replay.move (substitution replay) rfl converts external applications admitted

theorem interpret_type :
    (interpret prior replay converts external applications admitted).type.code.name =
      replay.move.rename.change.thenMap prior.type.code.name :=
  reindex_type (remembered prior replay) replay.move (substitution replay) rfl converts external applications admitted

end Replay

section Tape

variable {B : Context.{u}} {P Q : Prefix B} {old final : Scope.{u}}
  {origin : Site P.paths old} {finish : Site Q.paths final} {host : Host.{u}} {written : List SignatureKaposiKovacsSyntax.RawType}
  (tape : Tape host origin written finish) {slot : Nat} (prior : MemberRead host origin (.variable slot))
  {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}
  (converts : ConversionReplay host.identity host.identity) (external : Kernel host host Admits)
  (applications : ApplicationReads host host Admits) (identity : Admits (Map.identityMap old.base))

/-- A supported member lookup after any installed raw tape is at the
    original slot plus the literal number of new binders. -/
def afterTape : MemberRead host finish (.variable (slot + written.length)) :=
  (congrArg RawTerm.variable (tape.replay_index slot)) ▸
    interpret prior tape.replay converts external applications (tape.replay_admitted identity)

end Tape

end
end NatCubical.Glue.Sections.SignatureNativeRawMemberSlotTransport
