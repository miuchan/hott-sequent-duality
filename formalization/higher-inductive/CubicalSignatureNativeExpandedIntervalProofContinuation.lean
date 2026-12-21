import CubicalSignatureNativeDecodedProofContinuation
import CubicalSignatureNativeDecodedPairCompiler
import CubicalSignatureNativeExpandedEndpointIdentity
import CubicalSignatureNativeRawReflexivity
import CubicalSignatureKaposiKovacsGuardScopeCharts

namespace NatCubical.Glue.Sections.SignatureNativeExpandedIntervalProofContinuation

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType RawSignature checkSignature)
open SignatureLexicalTypeClosure (TypeForm Value)
open SignatureSurface (Term)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Morphism)
open SignatureNativeCheckedGuardedTelescope (CheckedHead rule selected selected_face)
open SignatureNativePrefixResolutionDescent (enter)
open SignatureNativePrefixGuardedCellAttachment (oldLeg)
open SignatureNativeExpandedAttachmentSite (memberScope memberSite expandedMeaning expandedMeaning_motion)
open SignatureNativeExpandedAttachmentDownstream (Reflexive)
open SignatureNativeExpandedEndpointIdentity (identitySource rawHead)
open SignatureNativePrefixMemberIdentitySemantics (SelectedMember)
open SignatureNativeDecodedProofContinuation (representedIdentity writtenIdentity)
open SignatureNativeRawTapeCompiler (Represented Head Tape Resolver Result compile)
open SignatureNativePrefixGuardedEndpointSource (bind_old)
open SignatureKaposiKovacsMemberIdentityReplay (CodeReplay IdentitySyntax codeReplay_of_core)
open SignatureKaposiKovacsScopedVariableReplay (Renaming)
open SignatureKaposiKovacsDisplayedLocalCodes (ScopeWeakening)
open SignatureKaposiKovacsGuardScopeCharts (value_weakens)
open SignatureKaposiKovacsDisplayedTelescope (baseProjection)
open SignatureMemberConversionReplay (ConversionReplay)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

universe u v
noncomputable section
set_option maxHeartbeats 900000

/-- The new binder's literal weakening determines both the shifted
    lexical addresses and the native value charts. -/
def weakeningRenaming {scope next : Scope.{u}} (weaken : ScopeWeakening scope next) : Renaming scope next where
  change := weaken.map
  index slot := slot + weaken.offset
  lookup {slot} {value} found :=
    ⟨value.weaken weaken.map, (weaken.locals slot).trans (congrArg (Option.map (Value.weaken weaken.map)) found),
      value_weakens weaken.map value⟩

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {written : RawType} {formed : TypeForm scope.total} (seed : CheckedHead.{u,v} host site written formed)
  {first last : RawTerm}
  (lower : SelectedMember (expandedMeaning seed) (expandedMeaning_motion seed) first)
  (upper : SelectedMember (expandedMeaning seed) (expandedMeaning_motion seed) last)
  (support : P.Supported seed.result)

abbrev intervalHead := rawHead seed lower upper support
abbrev intervalDecl := (SignatureNativeExpandedEndpointIdentity.declaration seed lower upper support).declaration
abbrev intervalSite := (intervalHead seed lower upper support).bound
abbrev intervalScope := (memberScope seed).bind (intervalHead seed lower upper support).formation
abbrev intervalPrefix := (intervalHead seed lower upper support).next

private abbrev forget := baseProjection (intervalHead seed lower upper support).formation

abbrev FirstCodeReplay (shifted : RawTerm) :=
  CodeReplay (old := memberScope seed) (next := intervalScope seed lower upper support) host host
    (forget seed lower upper support) (identitySource first last) shifted

section Syntax

variable (leftSyntax : IdentitySyntax first) (rightSyntax : IdentitySyntax last)

private abbrev fragment := IdentitySyntax.identity (.localVar 1) leftSyntax rightSyntax
private abbrev scopeRename :=
  weakeningRenaming (ScopeWeakening.bind (memberScope seed) (intervalHead seed lower upper support).formation)

/-- The first interval code is written under the actual proof binder
    with every original lexical operand shifted one slot. -/
abbrev shiftedInterval :=
  (fragment leftSyntax rightSyntax).renamed (scopeRename seed lower upper support).index

theorem replayInterval (conversion : ConversionReplay host.identity host.identity) :
    FirstCodeReplay seed lower upper support (shiftedInterval seed lower upper support leftSyntax rightSyntax) :=
  codeReplay_of_core host host _ (IdentitySyntax.rechecks host host conversion (scopeRename seed lower upper support)
    (fragment leftSyntax rightSyntax))

end Syntax

variable {shifted : RawTerm} (replay : FirstCodeReplay seed lower upper support shifted)
  (reflexive : Reflexive host)

abbrev nextHead := SignatureNativeDecodedProofContinuation.head (intervalDecl seed lower upper support) replay reflexive
abbrev finalSite := (nextHead seed lower upper support replay reflexive).bound
abbrev finalPrefix := (nextHead seed lower upper support replay reflexive).next

abbrev writtenTape : RawSignature := [.decode (identitySource first last), .decode (writtenIdentity shifted)]

private abbrev firstRead := SignatureNativeExpandedEndpointIdentity.declaration seed lower upper support
private abbrev nextRead := representedIdentity (intervalDecl seed lower upper support) replay reflexive

/-- One ordinary raw tape run first installs the interval and then
    reuses its complete proof at the actual fresh address. -/
def compiled : Result (SignatureNativeDecodedPairCompiler.resolver
    (firstRead seed lower upper support) (nextRead seed lower upper support replay reflexive))
    (memberSite seed) (writtenTape (first := first) (last := last) (shifted := shifted)) :=
  SignatureNativeDecodedPairCompiler.compiled (firstRead seed lower upper support) (nextRead seed lower upper support replay reflexive)

theorem compiles :
    compile (SignatureNativeDecodedPairCompiler.resolver (firstRead seed lower upper support)
      (nextRead seed lower upper support replay reflexive))
      (memberSite seed) (SignatureNativeDecodedPairCompiler.start (firstRead seed lower upper support)
        (nextRead seed lower upper support replay reflexive)) (writtenTape (first := first) (last := last) (shifted := shifted)) =
      some (compiled seed lower upper support replay reflexive) :=
  SignatureNativeDecodedPairCompiler.compiles (firstRead seed lower upper support) (nextRead seed lower upper support replay reflexive)

abbrev tape : Tape host (memberSite seed) (writtenTape (first := first) (last := last) (shifted := shifted))
    (finalSite seed lower upper support replay reflexive) :=
  (compiled seed lower upper support replay reflexive).tape

theorem checks :
    checkSignature host (memberScope seed) (writtenTape (first := first) (last := last) (shifted := shifted)) =
      some ((intervalScope seed lower upper support).bind (nextHead seed lower upper support replay reflexive).formation) :=
  (tape seed lower upper support replay reflexive).checks

theorem tape_steps : (tape seed lower upper support replay reflexive).models.length = 2 :=
  (tape seed lower upper support replay reflexive).model_length

/-- At every actual interval model, the second declaration admits
    the reflexivity proof of the entire original installed interval. -/
def atReflexivity (X : (intervalPrefix seed lower upper support).models.Obj) :
    (finalPrefix seed lower upper support replay reflexive).models.Obj :=
  SignatureNativeDecodedProofContinuation.atReflexivity (intervalDecl seed lower upper support) replay reflexive X

theorem retains_interval (X : (intervalPrefix seed lower upper support).models.Obj) :
    (atReflexivity seed lower upper support replay reflexive X).old = X :=
  rfl

/-- The final chart forgets its two new binders to the literal
    original expanded chart, including every earlier lexical read. -/
theorem earlier_chart (X : (finalPrefix seed lower upper support replay reflexive).models.Obj) :
    (((finalSite seed lower upper support replay reflexive).chart X).thenMap
        (baseProjection (nextHead seed lower upper support replay reflexive).formation)).thenMap
      (forget seed lower upper support) =
    (memberSite seed).chart X.old.old :=
  (congrArg (fun map => map.thenMap (forget seed lower upper support))
    (bind_old (nextRead seed lower upper support replay reflexive).declaration X)).trans
      (bind_old (intervalDecl seed lower upper support) X.old)

/-- An arbitrary earlier code is checked at its true shifted address
    and denotes exactly its old observation on the original model. -/
theorem earlier_code {slot : Nat} {firstCode : Term (memberScope seed).total russellUniverse.{u}}
    (checked : RawTerm.code host (memberScope seed) (.variable slot) = some firstCode) :
    ∃ lastCode : Term ((intervalScope seed lower upper support).bind
        (nextHead seed lower upper support replay reflexive).formation).total russellUniverse.{u},
      RawTerm.code host ((intervalScope seed lower upper support).bind
        (nextHead seed lower upper support replay reflexive).formation) (.variable (slot + 2)) = some lastCode ∧
      ∀ X : (finalPrefix seed lower upper support replay reflexive).models.Obj,
        ((finalSite seed lower upper support replay reflexive).chart X).thenMap lastCode.name =
          ((memberSite seed).chart X.old.old).thenMap firstCode.name := by
  obtain ⟨middle, middleRead, middleName⟩ := (ScopeWeakening.bind (memberScope seed)
    (intervalHead seed lower upper support).formation).variable_code checked
  obtain ⟨last, lastRead, lastName⟩ := (ScopeWeakening.bind (intervalScope seed lower upper support)
    (nextHead seed lower upper support replay reflexive).formation).variable_code middleRead
  refine ⟨last, lastRead, ?_⟩
  intro X
  let chart := (finalSite seed lower upper support replay reflexive).chart X
  let drop := baseProjection (nextHead seed lower upper support replay reflexive).formation
  exact (congrArg chart.thenMap lastName).trans
    ((congrArg (chart.thenMap drop).thenMap middleName).trans
      (congrArg (fun map => map.thenMap firstCode.name) (earlier_chart seed lower upper support replay reflexive X)))

/-- Each earlier written guard still supplies the original selected
    constructor through its old raw seed map at the final model. -/
theorem earlier_guard (X : (finalPrefix seed lower upper support replay reflexive).models.Obj) (i : seed.clauses) :
    let old := X.old.old
    (((enter seed.terminalSite.parameter seed.boundary.cover i).map old.old).thenMap ((rule seed).includeGuard.map old.old)).thenMap
        ((selected seed).map old) =
      (((seed.boundary.clauses i).read.native.map old.old).thenMap (oldLeg (rule seed) old.old)).thenMap old.name.value :=
  selected_face seed i X.old.old

end
end NatCubical.Glue.Sections.SignatureNativeExpandedIntervalProofContinuation
