import CubicalSignatureNativeInstalledCodePathSpineJ
import CubicalSignatureNativeInstalledUniverseSpineReplay
import CubicalSignatureNativeExternalKernelExample
import CubicalSignatureNativeExternalSlotSupport
import CubicalSignatureNativeSupportedCodeLineResolver
import CubicalSignatureNativeAutomaticPointQueries
import CubicalSignatureNativeCodeJSpineReplay

namespace NatCubical.Glue.Sections.SignatureNativeInstalledCodePathSpineExample

open ConstructorIdentityIntegration (NamedLine)
open SignatureIdentityCompiler (Context Binder CodeIdentity)
open SignatureSurface (Term MemberAt)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType checkSignature)
open SignatureKaposiKovacsSyntax.ExternalTheory (pullArgument)
open SignatureLexicalTypeClosure (TypeForm Value)
open SignatureExternalProducts (Argument)
open SignatureLargeApplication (Over externalArgument externalArgument_at codePathLine)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureKaposiKovacsDisplayedLocalCodes (ScopeWeakening)
open SignatureKaposiKovacsDisplayedTelescope (baseProjection)
open SignatureKaposiKovacsDisplayedTermIdentity (BasedRead)
open SignatureKaposiKovacsScopedVariableReplay (code_iff_erase)
open SignatureDeclaredVariableReplay (hereMap)
open SignatureKaposiKovacsTerminalSpines (Section)
open SignatureKaposiKovacsDisplayedComputedPositiveCodeExample (units singleton units_reindex)
open SignatureKaposiKovacsDisplayedComputedDoubleProductApplyExample (base)
open SignatureNativeExternalKernelExample (host)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Morphism external)
open SignatureNativePrefixExternalBindings (oldInput)
open SignatureNativePrefixDecodedDeclarationCertificates (synthesize)
open SignatureNativeGuardFibreCertificates (FibreCertificate)
open SignatureNativeRawCodeFrontend (CodeSlots Read)
open SignatureNativeRetainedCodeLineCertificates (SupportedSlots)
open SignatureNativeSupportedCodeLineResolver (universeSupport)
open SignatureNativeMixedRecipeCompiler (NamedIdentity Opening)
open SignatureNativeMixedHeadInstallation (freshGraph bind_reads_earlier)
open SignatureNativeRawTapeCompiler (Head Represented Tape Result Resolver compile readHead)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads)
open SignatureNativeFreshPositiveUniverseTape (Route)
open SignatureNativeInstalledUniverseSpines (Operand Operands apply specialize)
open SignatureNativeInstalledUniverseSpineReplay
  (Replay cut ExternalFits externalCursor externalFits_of_parameters externalCursor_prior externalStep_replays)
open SignatureNativeInstalledCodePathSpines
  (Program Functions Entry Packet LexicalPath reachedRestriction specializeProgram recognize_program
    readProgram_replays specialized_application)
open SignatureBoundUniverseReplay (namedCodeProof namedCodeProof_reads)
open SignatureNativePrefixProductBinderSections (fresh_reads)

noncomputable section

private abbrev root := Prefix.native base

private def before : Site root.paths (Scope.empty base) where
  input := external root.paths base
  generated := .fixed _
  parameter := Morphism.id _
  chart _ := Map.identityMap _
  over _ := rfl

private abbrev universeHead : Head host before .typeUniverse := .universe
private abbrev origin := universeHead.bound
private abbrev scope := (Scope.empty base).bind .universeType
private abbrev domain := units scope.base
private abbrev terminalScope := scope.underExternal domain
private abbrev terminalSite := origin.externalBinder domain

private abbrev codes : CodeSlots host origin := (CodeSlots.empty before).underUniverse

private def universeRead : Read host origin (.variable 0) := (codes.variableAt 0).get (by rfl)

private def support : SupportedSlots codes :=
  universeSupport (CodeSlots.empty before) ⟨fun impossible => by cases impossible⟩

private def retained : Read host terminalSite (.variable 0) := ((codes.external domain).variableAt 0).get (by rfl)

private def certificate : FibreCertificate retained.tree.evaluate.endpoint (retained.tree.motions retained.leaves) :=
  let packet := (SignatureNativeExternalSlotSupport.supported domain codes support).evidence
    (show (codes.external domain).variableAt 0 = some retained from rfl)
  FibreCertificate.ofUnit (synthesize retained.tree retained.leaves packet.inputs)

private def ends : SignatureNativeRawNamedCodeIdentity.Checked host terminalSite (.variable 0) (.variable 0) :=
  ⟨retained, retained, certificate, certificate⟩

private def named : NamedIdentity terminalSite ends.header where
  lower := ends.lower.tree.evaluate.action
  upper := ends.upper.tree.evaluate.action
  terminal := ends.terminal
  terminal_old := rfl
  motion := ends.motion
  named := ends.named
  matching := ends.matching
  kan := SignatureNativePrefixCodeLineKanRealignment.repairs universeHead.next _ _ ends.matching

def writtenType : RawType := .externalProduct 7 (.codeIdentity (.variable 0) (.variable 0))

def writtenCall : RawTerm := .externalApply (.variable 0) 7

private abbrev body := Recipe.identity ends.header.lowerRead ends.header.upperRead

private def program : Program host origin writtenType :=
  ⟨_, .external rfl body, terminalScope, terminalSite, _, _, ends.header,
    .external origin rfl body (.done body terminalSite), .named named⟩

private abbrev installed := program.head.bound
private abbrev current := scope.bind program.form
private abbrev route := Route.identity installed
private abbrev restriction := reachedRestriction program route

private def operands : Operands host installed := fun _ => none
private abbrev arguments : List Operand := [.external 7]
private abbrev initial := SignatureNativeInstalledCodePathSpines.initial program route (Map.identityMap scope.base)

private def nativeUnit : Argument (domain.reindex initial.base) :=
  (units_reindex initial.base).symm ▸ singleton current.base

private theorem cast_pair {A : Context.{0}} {F G : Fibrant.{1,0} A} (eq : F = G) (arg : Argument G) :
    (⟨G, arg⟩ : (F : Fibrant.{1,0} A) × Argument F) = ⟨F, eq.symm ▸ arg⟩ := by
  cases eq
  rfl

private theorem checkedArgument : host.external.term current.base 7 = some ⟨_, nativeUnit⟩ :=
  congrArg some (cast_pair (units_reindex initial.base) (singleton current.base))

private theorem fits : ExternalFits restriction initial domain nativeUnit :=
  externalFits_of_parameters restriction initial domain nativeUnit (fun _ => rfl)

private abbrev reached := externalCursor restriction initial domain nativeUnit fits

private theorem specialized :
    specializeProgram program route (Map.identityMap scope.base) operands arguments = some reached := by
  change ((initial.externalStep (host := host) restriction domain 7).bind fun next => some next) = _
  rw [externalStep_replays restriction initial domain nativeUnit fits 7 checkedArgument, Option.bind_some]

private abbrev fresh := Section.fresh (original := scope) program.form

private theorem lexicalDomain : (units current.base).reindex current.parameters =
    (domain.reindex scope.parameters).reindex fresh.parameter :=
  (units_reindex current.parameters).trans
    (((congrArg (fun family : Fibrant.{1,0} scope.total => family.reindex fresh.parameter)
      (units_reindex scope.parameters)).trans (units_reindex fresh.parameter)).symm)

private def lexicalUnit : Argument ((domain.reindex scope.parameters).reindex fresh.parameter) :=
  lexicalDomain ▸ pullArgument current.parameters (singleton current.base)

private abbrev lexicalArg := externalArgument fresh.parameter (domain.reindex scope.parameters) lexicalUnit

private theorem lexicalAt : Over (domain.reindex scope.parameters).family.projection fresh.parameter lexicalArg :=
  externalArgument_at fresh.parameter (domain.reindex scope.parameters) lexicalUnit

private abbrev result := cut (domain := domain.reindex scope.parameters) ends.header.type
  fresh.parameter fresh.term fresh.over lexicalArg lexicalAt

private theorem checkedCut : host.largeApply current fresh.value 7 = some result.value := by
  apply (Host.largeApply_iff host current fresh.parameter (domain.reindex scope.parameters)
    ends.header.type fresh.term fresh.over 7 _).mpr
  exact ⟨units current.base, singleton current.base, lexicalDomain, rfl, rfl⟩

private theorem argumentChart (X : program.head.next.models.Obj) :
    (installed.chart X).thenMap lexicalArg.name = (reached.arity.map X).thenMap (terminalSite.chart X.old) := by
  apply Map.equal_of_apply_eq
  intro d point
  have oldChart := (bind_reads_earlier program.lowered X).trans
    (congrArg (fun map => map.thenMap (origin.chart X.old))
      (externalCursor_prior restriction initial domain nativeUnit fits X)).symm
  apply Sigma.ext
  · exact (lexicalAt ((installed.chart X).apply point)).trans
      ((congrArg (fun map => map.apply point) oldChart).trans
        (congrArg (fun map => map.apply ((reached.arity.map X).apply point))
          (origin.external_chart_old domain X.old)).symm)
  · exact heq_of_eq (Unit.ext _ _)

private def replay (X : program.head.next.models.Obj) :
    Replay host current (installed.chart X) X.old program.opening (.variable 0) arguments
      (Map.identityMap _) (reached.arity.map X) fresh result :=
  .external lexicalArg lexicalAt checkedCut (externalCursor_prior restriction initial domain nativeUnit fits X)
    (argumentChart X) .done

private abbrev lexicalLine := codePathLine result.parameter ends.header.identity result.term result.over

private def lexical : LexicalPath host current writtenCall where
  type := lexicalLine.codeIdentity
  path := namedCodeProof lexicalLine
  checked := by
    change (RawTerm.elaborate host current (apply (.variable 0) arguments)).bind Value.eraseCore = _
    rw [(replay program.head.next.terminal.obj).checked (fresh_reads program.form)]
    rfl

private theorem line_ext {A : Context.{0}} {lower upper : NamedLine A russellUniverse.{0}}
    (whole : ∀ {d} (point : A.At d), lower.value point = upper.value point) : lower = upper := by
  have values : @lower.value = @upper.value := funext fun _ => funext whole
  have boundary : lower.endpoint = upper.endpoint := funext fun side => Map.equal_of_apply_eq fun point =>
    (lower.end_at point side).symm.trans ((congrArg (fun value => russellUniverse.restrict value (BoundSides.CubeSub.close side))
      (whole point)).trans (upper.end_at point side))
  cases lower
  cases upper
  cases values
  cases boundary
  rfl

private theorem observes (X : program.head.next.models.Obj) :
    (SignatureNativeInstalledCodePathSpines.specialized program route reached X).line =
      lexical.line.substitute (installed.chart X) := by
  change _ = (SignatureLexical.largeLine lexicalLine.codeIdentity (namedCodeProof lexicalLine)).substitute (installed.chart X)
  rw [namedCodeProof_reads]
  refine (specialized_application program route reached X).trans (line_ext ?_)
  intro d point
  have read := (replay X).observes (freshGraph program.lowered X) rfl
  exact congrArg (fun value => value.2.value.2) (congrArg (fun map => map.apply point) read.symm)

private def accepted : SignatureNativeInstalledCodePathSpines.Read program route writtenCall :=
  ⟨reached, lexical, observes⟩

private abbrev entry := Entry.install (installed := program.head) ⟨program, rfl⟩

private abbrev functions := (Functions.empty host origin).advance program.head

def packet : Packet host installed writtenCall := ⟨entry, accepted⟩

/-- The concrete written application selects the newly installed named
    function and returns the original checked proof with its whole motion. -/
theorem reads_call : functions.readWith operands writtenCall = some packet := by
  have stored : functions.atAddress 0 = some entry := by
    rw [Functions.advance_fresh, recognize_program, Option.map_some]
  have selected : entry.read operands 0 arguments = some packet := by
    change (SignatureNativeInstalledCodePathSpines.readProgram program route (Map.identityMap scope.base)
      operands 0 arguments).map _ = _
    rw [readProgram_replays program route (Map.identityMap scope.base) operands 0 arguments accepted specialized] <;> rfl
  exact Functions.readWith_replays functions operands 0 (.external 7) [] stored selected

theorem declaration_checks : checkSignature host scope [writtenType] = some current :=
  (Tape.cons program.head (.nil installed)).checks

def shiftedProof : RawTerm := .externalApply (.variable 1) 7

def writtenJ : RawTerm := .codeJ (.variable 2) (.variable 4) (.variable 0) (.variable 2) shiftedProof

private abbrev olderSlots := SignatureNativeCodeSlotResolver.underLowered program.lowered codes

private def olderCode : Read host installed (.variable 1) := (olderSlots.variableAt 1).get (by rfl)

private theorem lower_code_name : ends.header.lower.name =
    (domain.reindex scope.parameters).family.projection.thenMap universeRead.tree.evaluate.code.name := by
  obtain ⟨actual, found, names⟩ := (ScopeWeakening.external scope domain).variable_code universeRead.tree.checked
  exact (congrArg Term.name (Option.some.inj (ends.header.lowerRead.symm.trans found))).trans names

private theorem older_code_name : olderCode.tree.evaluate.code.name =
    fresh.parameter.thenMap universeRead.tree.evaluate.code.name := by
  obtain ⟨actual, found, names⟩ := (ScopeWeakening.bind scope program.form).variable_code universeRead.tree.checked
  exact (congrArg Term.name (Option.some.inj (olderCode.tree.checked.symm.trans found))).trans names

section Shifted

variable (point : Represented host installed (.variable 1))

private abbrev methodHead : Head host installed (.decode (.variable 1)) := .represented point
private abbrev after := (methodHead point).bound
private abbrev later := current.bind (methodHead point).formation
private abbrev movedEntry := entry.advance (methodHead point)
private abbrev laterRoute := (movedEntry point).route
private abbrev laterRestriction := reachedRestriction program (laterRoute point)
private abbrev laterBegin := SignatureNativeInstalledCodePathSpines.initial program (laterRoute point) (Map.identityMap scope.base)
private abbrev pointProjection := baseProjection (scope := current) (methodHead point).formation
private abbrev retainedFunction := fresh.weaken (pointProjection point)
private def laterOperands : Operands host (after point) := fun _ => none

private def laterUnit : Argument (domain.reindex (laterBegin point).base) :=
  (units_reindex (laterBegin point).base).symm ▸ singleton (later point).base

private theorem laterFits : ExternalFits (laterRestriction point) (laterBegin point) domain (laterUnit point) :=
  externalFits_of_parameters (laterRestriction point) (laterBegin point) domain (laterUnit point)
    (methodHead point).installation.profile

private abbrev laterReached := externalCursor (laterRestriction point) (laterBegin point) domain (laterUnit point) (laterFits point)

private theorem laterSpecialized :
    specializeProgram program (laterRoute point) (Map.identityMap scope.base) (laterOperands point) arguments =
      some (laterReached point) := by
  change (((laterBegin point).externalStep (host := host) (laterRestriction point) domain 7).bind
    fun next => some next) = _
  rw [externalStep_replays (laterRestriction point) (laterBegin point) domain (laterUnit point) (laterFits point) 7
    (congrArg some (cast_pair (units_reindex (laterBegin point).base) (singleton (later point).base))), Option.bind_some]

private theorem laterLexicalDomain : (units (later point).base).reindex (later point).parameters =
    (domain.reindex scope.parameters).reindex (retainedFunction point).parameter :=
  (units_reindex (later point).parameters).trans
    (((congrArg (fun family : Fibrant.{1,0} scope.total => family.reindex (retainedFunction point).parameter)
      (units_reindex scope.parameters)).trans (units_reindex (retainedFunction point).parameter)).symm)

private def laterLexicalUnit : Argument ((domain.reindex scope.parameters).reindex (retainedFunction point).parameter) :=
  laterLexicalDomain point ▸ pullArgument (later point).parameters (singleton (later point).base)

private abbrev laterArgument := externalArgument (retainedFunction point).parameter (domain.reindex scope.parameters)
  (laterLexicalUnit point)

private theorem laterArgumentAt : Over (domain.reindex scope.parameters).family.projection
    (retainedFunction point).parameter (laterArgument point) :=
  externalArgument_at (retainedFunction point).parameter (domain.reindex scope.parameters) (laterLexicalUnit point)

private abbrev laterResult := cut (domain := domain.reindex scope.parameters) ends.header.type
  (retainedFunction point).parameter (retainedFunction point).term (retainedFunction point).over
  (laterArgument point) (laterArgumentAt point)

private theorem laterCut : host.largeApply (later point) (retainedFunction point).value 7 = some (laterResult point).value := by
  apply (Host.largeApply_iff host (later point) (retainedFunction point).parameter (domain.reindex scope.parameters)
    ends.header.type (retainedFunction point).term (retainedFunction point).over 7 _).mpr
  exact ⟨units (later point).base, singleton (later point).base, laterLexicalDomain point, rfl, rfl⟩

private theorem laterParameter (X : (methodHead point).next.models.Obj) :
    ((after point).chart X).thenMap (retainedFunction point).parameter =
      ((laterBegin point).arity.map X).thenMap (origin.chart ((laterRestriction point).functor.obj X)) :=
  (congrArg (fun map => map.thenMap fresh.parameter) ((methodHead point).installation.lexical X)).trans
    (congrArg (fun map => ((methodHead point).installation.arity.map X).thenMap map)
      (bind_reads_earlier program.lowered ((laterRoute point).restriction.functor.obj X)))

private theorem laterArgumentChart (X : (methodHead point).next.models.Obj) :
    ((after point).chart X).thenMap (laterArgument point).name =
      ((laterReached point).arity.map X).thenMap (terminalSite.chart ((laterRestriction point).functor.obj X)) := by
  apply Map.equal_of_apply_eq
  intro d probe
  let past := (laterRestriction point).functor.obj X
  have prior := (laterParameter point X).trans
    (congrArg (fun map => map.thenMap (origin.chart past))
      (externalCursor_prior (laterRestriction point) (laterBegin point) domain (laterUnit point) (laterFits point) X)).symm
  apply Sigma.ext
  · exact (laterArgumentAt point (((after point).chart X).apply probe)).trans
      ((congrArg (fun map => map.apply probe) prior).trans
        (congrArg (fun map => map.apply (((laterReached point).arity.map X).apply probe))
          (origin.external_chart_old domain past)).symm)
  · exact heq_of_eq (Unit.ext _ _)

private def laterReplay (X : (methodHead point).next.models.Obj) :
    Replay host (later point) ((after point).chart X) ((laterRestriction point).functor.obj X)
      program.opening (.variable 1) arguments ((laterBegin point).arity.map X) ((laterReached point).arity.map X)
      (retainedFunction point) (laterResult point) :=
  .external (laterArgument point) (laterArgumentAt point) (laterCut point)
    (externalCursor_prior (laterRestriction point) (laterBegin point) domain (laterUnit point) (laterFits point) X)
    (laterArgumentChart point X) .done

private theorem retainedFunction_read : RawTerm.elaborate host (later point) (.variable 1) = some (retainedFunction point).value := by
  change (later point).locals[0 + (ScopeWeakening.bind current (methodHead point).formation).offset]? = _
  rw [(ScopeWeakening.bind current (methodHead point).formation).locals 0]
  rfl

private abbrev laterLine := codePathLine (laterResult point).parameter ends.header.identity
  (laterResult point).term (laterResult point).over

private def laterLexical : LexicalPath host (later point) shiftedProof where
  type := (laterLine point).codeIdentity
  path := namedCodeProof (laterLine point)
  checked := by
    change (RawTerm.elaborate host (later point) (apply (.variable 1) arguments)).bind Value.eraseCore = _
    rw [(laterReplay point (methodHead point).next.terminal.obj).checked (retainedFunction_read point)]
    rfl

private theorem laterObserves (X : (methodHead point).next.models.Obj) :
    (SignatureNativeInstalledCodePathSpines.specialized program (laterRoute point) (laterReached point) X).line =
      (laterLexical point).line.substitute ((after point).chart X) := by
  change _ = (SignatureLexical.largeLine (laterLine point).codeIdentity
    (namedCodeProof (laterLine point))).substitute ((after point).chart X)
  rw [namedCodeProof_reads]
  refine (specialized_application program (laterRoute point) (laterReached point) X).trans (line_ext ?_)
  intro d probe
  have same : ((after point).chart X).thenMap (retainedFunction point).term.name =
      ((laterBegin point).arity.map X).thenMap (freshGraph program.lowered ((laterRoute point).restriction.functor.obj X)).value :=
    congrArg (fun map => map.thenMap fresh.term.name) ((methodHead point).installation.lexical X)
  have read := (laterReplay point X).observes (freshGraph program.lowered ((laterRoute point).restriction.functor.obj X)) same
  exact congrArg (fun value => value.2.value.2) (congrArg (fun map => map.apply probe) read.symm)

private def shiftedRead : SignatureNativeInstalledCodePathSpines.Read program (laterRoute point) shiftedProof :=
  ⟨laterReached point, laterLexical point, laterObserves point⟩

def shiftedPacket : Packet host (after point) shiftedProof := ⟨movedEntry point, shiftedRead point⟩

theorem reads_shifted : ((functions.advance (methodHead point)).readWith (laterOperands point) shiftedProof) =
    some (shiftedPacket point) := by
  have original : functions.atAddress 0 = some entry := by
    rw [Functions.advance_fresh, recognize_program, Option.map_some]
  have shifted : (functions.advance (methodHead point)).atAddress 1 = some (movedEntry point) := by
    rw [Functions.advance_older, original, Option.map_some]
  have selected : (movedEntry point).read (laterOperands point) 1 arguments = some (shiftedPacket point) := by
    change (SignatureNativeInstalledCodePathSpines.readProgram program (laterRoute point) (Map.identityMap scope.base)
      (laterOperands point) 1 arguments).map _ = _
    rw [readProgram_replays program (laterRoute point) (Map.identityMap scope.base) (laterOperands point) 1 arguments
      (shiftedRead point) (laterSpecialized point)] <;> rfl
  exact Functions.readWith_replays _ _ 1 (.external 7) [] shifted selected

private abbrev methodCode := (pointProjection point).thenMap point.tree.evaluate.code.name

private def methodMember : MemberAt (methodCode point) :=
  SignatureLexical.member (pointProjection point) point.tree.evaluate.code.name
    (hereMap (methodHead point).formation).value (hereMap (methodHead point).formation).over

private theorem methodRead : (RawTerm.elaborate host (later point) (.variable 0)).bind Value.eraseCore =
    some (.member (methodCode point) (methodMember point)) := rfl

private theorem basedRead (start : Term (later point).total russellUniverse.{0})
    (startAt : RawTerm.code host (later point) (.variable 2) = some start) (startName : start.name = methodCode point) :
    Nonempty (BasedRead host (later point) (.codes start.name) (.variable 4) (.variable 0)) := by
  let binder : Binder (later point).total := .codes start.name
  obtain ⟨motive, atMotive, motiveName⟩ := (ScopeWeakening.motive (later point) binder).variable_code startAt
  have exactName : binder.refl.thenMap motive.name = methodCode point := by
    refine (congrArg binder.refl.thenMap motiveName).trans ?_
    apply Map.equal_of_apply_eq
    intro d probe
    exact (congrArg start.name.apply (binder.refl_over probe)).trans (congrArg (fun map => map.apply probe) startName)
  have converts : host.identity.converts (methodCode point) (binder.refl.thenMap motive.name) := exactName.symm
  obtain ⟨_, picked⟩ := (host.identity.member_exists (methodMember point)).mpr converts
  have ready : (SignatureSurface.Binding.motive host.identity binder motive
      (.member (methodCode point) (methodMember point))).isSome := by
    unfold SignatureSurface.Binding.motive
    change ((host.identity.member (expected := binder.refl.thenMap motive.name) (methodMember point)).bind _).isSome
    rw [picked, Option.bind_some]
    rfl
  obtain ⟨⟨data, code, reflected⟩, prepared⟩ := Option.isSome_iff_exists.mp ready
  exact ⟨⟨motive, atMotive, _, methodRead point, data, code, reflected, prepared⟩⟩

private theorem proofEndpoint (exactCode : point.tree.evaluate.code = olderCode.tree.evaluate.code) :
    (shiftedPacket point).lexical.type.first = methodCode point := by
  change (laterArgument point).name.thenMap ends.header.lower.name = _
  have argOver : (laterArgument point).name.thenMap (domain.reindex scope.parameters).family.projection =
      (retainedFunction point).parameter := Map.equal_of_apply_eq fun probe => laterArgumentAt point probe
  exact (congrArg (laterArgument point).name.thenMap lower_code_name).trans
    ((congrArg (fun move => move.thenMap universeRead.tree.evaluate.code.name) argOver).trans
      ((congrArg (pointProjection point).thenMap older_code_name.symm).trans
        (congrArg (fun term : Term current.total russellUniverse.{0} => (pointProjection point).thenMap term.name)
          exactCode.symm)))

/-- The ordinary kernel selects the entire retained application as its J proof. -/
theorem shifted_j_available (exactCode : point.tree.evaluate.code = olderCode.tree.evaluate.code) :
    (SignatureNativeCodeJSpineReplay.read (shiftedPacket point) (.variable 2) (.variable 4) (.variable 0) (.variable 2)).isSome := by
  obtain ⟨start, atStart, startName⟩ := (ScopeWeakening.bind current (methodHead point).formation).variable_code olderCode.tree.checked
  have methodName : start.name = methodCode point := startName.trans (congrArg
    (fun term : Term current.total russellUniverse.{0} => (pointProjection point).thenMap term.name) exactCode.symm)
  obtain ⟨ready⟩ := basedRead point start atStart methodName
  have same := (proofEndpoint point exactCode).trans methodName.symm
  exact SignatureNativePrefixCodeJOperandReplay.readOnProof_available _ atStart (code_iff_erase.mp atStart) ready same same

end Shifted

section Compiler

variable (converts : ConversionReplay host.identity host.identity)
  (applications : ApplicationReads host host (fun {_ _} _ => True))

private abbrev ordinary := SignatureNativeAutomaticPointQueries.native (B := base) converts
  SignatureNativeExternalKernelExample.kernel applications (fun _ => True.intro)

private abbrev basic := SignatureNativeRawMemberSlotIdentityCompiler.resolver
  (SignatureNativeAutomaticPointQueries.choices base host) converts SignatureNativeExternalKernelExample.kernel
  applications (fun _ => True.intro)

private abbrev seed := SignatureNativeRawMemberSlotIdentityCompiler.initial (host := host) before

private abbrev seeded := (ordinary converts applications).advance seed universeHead

private abbrev canon := SignatureNativeAutomaticPointQueries.choices base host

private abbrev opened := SignatureNativeScopedNamedProduct.underExternal converts
  SignatureNativeExternalKernelExample.kernel applications (seeded converts applications) (domain := domain) True.intro

private theorem names_found : SignatureNativeRawMemberSlotIdentityCompiler.readNamedLine canon converts
    SignatureNativeExternalKernelExample.kernel applications (opened converts applications) (.variable 0) (.variable 0) = some ends :=
  SignatureNativeRawMemberSlotIdentityCompiler.readNamedLine_replays canon converts SignatureNativeExternalKernelExample.kernel
    applications (opened converts applications) (lower := retained) (upper := retained) rfl rfl rfl rfl

private theorem named_compiles : SignatureNativeScopedNamedProduct.compile canon converts
    SignatureNativeExternalKernelExample.kernel applications (seeded converts applications) writtenType = some program.checked := by
  have terminal := SignatureNativeScopedNamedProduct.lower_terminal_replays canon converts
    SignatureNativeExternalKernelExample.kernel applications (opened converts applications) (names_found converts applications)
  have lowered := SignatureNativeScopedNamedProduct.lower_external_replays canon converts
    SignatureNativeExternalKernelExample.kernel applications (seeded converts applications) (token := 7) rfl body True.intro terminal
  exact SignatureNativeScopedNamedProduct.compile_replays canon converts SignatureNativeExternalKernelExample.kernel
    applications (seeded converts applications) program.recipe lowered

theorem compiler_head : readHead (ordinary converts applications) (seeded converts applications) writtenType =
    some program.head := by
  have ordinaryMissing : SignatureNativeMixedRecipeCompiler.compile (SignatureNativeAutomaticPointQueries.queries host universeHead.next)
      origin writtenType = none := by
    unfold SignatureNativeMixedRecipeCompiler.compile
    split
    · rfl
    · rename_i formation found
      have same : formation = program.form := Option.some.inj (found.symm.trans program.recipe.source_replay)
      subst formation
      rw [Recipe.ofDerives_replay program.recipe]
      rfl
  have searchMissing : SignatureNativeMixedIndexSearch.compile (SignatureNativeAutomaticPointQueries.queries host universeHead.next)
      origin writtenType = none := by
    unfold SignatureNativeMixedIndexSearch.compile
    rw [Option.attach_eq_some _ ⟨program.form, program.recipe.source_replay⟩, Option.bind_some]
    dsimp only
    rw [Recipe.ofDerives_replay program.recipe]
    rfl
  exact SignatureNativeAutomaticPointQueries.keeps_scoped_product converts SignatureNativeExternalKernelExample.kernel
    applications (fun _ => True.intro) (seeded converts applications) (by decide)
    ordinaryMissing searchMissing (named_compiles converts applications)

private def tape : Tape host before [.typeUniverse, writtenType] installed :=
  .cons universeHead (.cons program.head (.nil installed))

def compilation : Result (ordinary converts applications) before [.typeUniverse, writtenType] :=
  ⟨program.head.next, current, installed, tape, (ordinary converts applications).advance (seeded converts applications) program.head⟩

/-- The ordinary native resolver chooses this exact named product head. -/
theorem compiles : compile (ordinary converts applications) before seed [.typeUniverse, writtenType] =
    some (compilation converts applications) :=
  tape.compile_replays (ordinary converts applications) seed ⟨rfl, compiler_head converts applications, True.intro⟩

private theorem seed_paths : (seeded converts applications).codePathSpines = Functions.empty host origin := by
  let current := (seeded converts applications).codePathSpines
  let empty := Functions.empty host origin
  have atAddress : current.atAddress = empty.atAddress := by
    funext slot
    cases slot <;> rfl
  have resolvedAt : current.resolvedAt = empty.resolvedAt := by
    funext slot
    cases slot <;> rfl
  exact (congrArg (fun readAt => Functions.mk readAt current.resolvedAt) atAddress).trans
    (congrArg (Functions.mk empty.atAddress) resolvedAt)

/-- The ordinary compiler's final state reads the literal written call. -/
theorem compiled_call : SignatureNativeRawMemberSlotIdentityCompiler.readCodePathAtState canon converts
    SignatureNativeExternalKernelExample.kernel applications (compilation converts applications).state writtenCall =
      some packet := by
  change ((seeded converts applications).codePathSpines.advance program.head).readWith operands writtenCall = _
  rw [seed_paths converts applications]
  exact reads_call

private theorem readRepresented {B : Context.{0}} {P : Prefix B} {scope : Scope.{0}} {site : Site P.paths scope}
    (resolver : Resolver B host) (state : resolver.State site) {source : RawTerm} {point : Represented host site source}
    (selected : resolver.represented state source = some point) :
    readHead resolver state (.decode source) = some (.represented point) := by
  simp only [readHead, selected]

private theorem method_choice : ∃ point : Represented host installed (.variable 1),
    readHead (ordinary converts applications) (compilation converts applications).state (.decode (.variable 1)) =
      some (methodHead point) ∧ point.tree.evaluate.code = olderCode.tree.evaluate.code := by
  let state := (compilation converts applications).state
  have available : ∃ known : SupportedSlots state.codes, state.certificates = some known := ⟨_, rfl⟩
  obtain ⟨_, supportAt⟩ := available
  obtain ⟨point, atMethod, exactCode⟩ := SignatureNativeRawMemberSlotIdentityCompiler.retained_code_head_exact
    canon converts SignatureNativeExternalKernelExample.kernel applications (fun _ => True.intro) state
    (code := olderCode) rfl supportAt rfl rfl
  have represented : (basic converts applications).represented state (.variable 1) = some point := by
    cases found : (basic converts applications).represented state (.variable 1) with
    | none =>
      change readHead (basic converts applications) state (.decode (.variable 1)) = some (methodHead point) at atMethod
      simp only [readHead, found] at atMethod
      split at atMethod
      · cases atMethod
      · obtain ⟨_, _, impossible⟩ := Option.map_eq_some_iff.mp atMethod
        cases impossible
    | some actual =>
      change readHead (basic converts applications) state (.decode (.variable 1)) = some (methodHead point) at atMethod
      simp only [readHead, found] at atMethod
      cases atMethod
      rfl
  refine ⟨point, ?_, exactCode⟩
  exact readRepresented (ordinary converts applications) state represented

def withMethod (point : Represented host installed (.variable 1)) :
    Result (ordinary converts applications) before [.typeUniverse, writtenType, .decode (.variable 1)] :=
  ⟨(methodHead point).next, later point, after point,
    .cons universeHead (.cons program.head (.cons (methodHead point) (.nil (after point)))),
    (ordinary converts applications).advance (compilation converts applications).state (methodHead point)⟩

private theorem afterCall (point : Represented host installed (.variable 1)) :
    SignatureNativeRawMemberSlotIdentityCompiler.readCodePathAtState canon converts
      SignatureNativeExternalKernelExample.kernel applications (withMethod converts applications point).state shiftedProof =
      some (shiftedPacket point) := by
  change (((seeded converts applications).codePathSpines.advance program.head).advance (methodHead point)).readWith
    (laterOperands point) shiftedProof = _
  rw [seed_paths converts applications]
  exact reads_shifted point

/-- Compile the named function and its method point in the ordinary resolver,
    then elaborate the literal J using the shifted application as its proof. -/
theorem compiled_j : ∃ (point : Represented host installed (.variable 1))
    (found : SignatureNativePrefixCodeJSource.Elimination host (later point)
      (.variable 2) (.variable 4) (.variable 0) (.variable 2) shiftedProof),
    compile (ordinary converts applications) before seed [.typeUniverse, writtenType, .decode (.variable 1)] =
      some (withMethod converts applications point) ∧
    SignatureNativeRawMemberSlotIdentityCompiler.readCodePathAtState canon converts
      SignatureNativeExternalKernelExample.kernel applications (withMethod converts applications point).state shiftedProof =
      some (shiftedPacket point) ∧
    SignatureNativeRawMemberSlotIdentityCompiler.readSpineCodeJAtState canon converts
      SignatureNativeExternalKernelExample.kernel applications (withMethod converts applications point).state
      (.variable 2) (.variable 4) (.variable 0) (.variable 2) shiftedProof = some found ∧
    RawTerm.elaborate host (later point) writtenJ = some found.output := by
  obtain ⟨point, pointAt, exactCode⟩ := method_choice converts applications
  obtain ⟨found, checked⟩ := Option.isSome_iff_exists.mp (shifted_j_available point exactCode)
  have selected := afterCall converts applications point
  refine ⟨point, found, ?_, selected, ?_, found.checks⟩
  · exact (withMethod converts applications point).tape.compile_replays (ordinary converts applications) seed
      ⟨rfl, compiler_head converts applications, pointAt, True.intro⟩
  · exact SignatureNativeRawMemberSlotIdentityCompiler.readSpineCodeJAtState_replays canon converts
      SignatureNativeExternalKernelExample.kernel applications (withMethod converts applications point).state selected checked

end Compiler

end
end NatCubical.Glue.Sections.SignatureNativeInstalledCodePathSpineExample
