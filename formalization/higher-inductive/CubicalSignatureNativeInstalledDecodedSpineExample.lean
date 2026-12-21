import CubicalSignatureNativeInstalledDecodedSpineCarrier
import CubicalSignatureNativeExternalKernelExample
import CubicalSignatureNativePrefixBoundarySystems

namespace NatCubical.Glue.Sections.SignatureNativeInstalledDecodedSpineExample

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Host Scope RawType RawTerm checkSignature)
open SignatureKaposiKovacsSyntax.ExternalTheory (pullArgument)
open SignatureKaposiKovacsDisplayedLocalCodes (ScopeWeakening)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureKaposiKovacsTerminalSpines (Section)
open SignatureKaposiKovacsLargeGuardedFields (universeGraph universeName_graph)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativeMixedRecipeCompiler (Opening)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativePrefixExpressions (Shape indices external)
open SignatureNativePrefixArityLimits (product productProjection)
open SignatureNativePrefixExternalBindings (oldInput)
open SignatureNativeDependentSortDisplays (classify)
open SignatureNativeAlgebraFieldMaps (CodeEntry)
open SignatureKaposiKovacsDisplayedComputedPositiveCodeExample (units singleton units_reindex)
open SignatureKaposiKovacsDisplayedComputedDoubleProductApplyExample (base)
open SignatureNativeExternalKernelExample (host)
open SignatureExternalProducts (Argument)
open SignatureLargeApplication (Over externalArgument externalArgument_at)
open SignatureNativeFreshPositiveUniverseTape (Route)
open SignatureNativeMixedHeadInstallation (bind_reads_earlier)
open SignatureNativeInstalledUniverseSpines (Operand Operands specialize apply)
open SignatureNativeInstalledUniverseSpineReplay
  (Replay cut ExternalFits externalFits_of_parameters externalCursor externalCursor_prior externalStep_replays)
open SignatureNativeInstalledDecodedSpines
  (Program ResultName Entry Functions LexicalMember Observes PreservesCarrier initial specializeProgram nameAt nameAt_replays
    readProgram readFreshProgram_of_cuts observes_of_cuts)
open SignatureNativeInstalledDecodedSpineCarrier (toCarrier memberRead memberRead_selects readStrictProgram_replays)
open SignatureNativePrefixProductBinderSections (fresh_reads)
open SignatureNativePrefixUniverseSource (reads_old)
open SignatureNativeRawAutomaticDomains (domainsAtIndices)
open SignatureNativeRawMemberCarrierBridge (selectDomain)
open SignatureNativePrefixTermExpressions (Member)
open SignatureNativeRawMemberSlotTransport (MemberRead)
open SignatureNativeRawTapeCompiler (Head Tape)

noncomputable section

private abbrev root := Prefix.native base
private abbrev emptyScope := Scope.empty base
private abbrev scope := emptyScope.bind .universeType

private def charts : Bool → Shape root.paths
  | false => indices root.paths
  | true => external root.paths base

private abbrev familyIndex := productProjection charts false
private abbrev parameter := productProjection charts true

private def graph (X : root.models.Obj) :=
  universeGraph (parameter.map X) ((familyIndex.map X).thenMap (classify X))

private def site : Site root.paths scope where
  input := product charts
  generated := .products charts fun | false => .index | true => .fixed base
  parameter := parameter
  chart X := (graph X).lift
  over X := (graph X).lift_over

private def original : CodeRead host site (.variable 0) where
  code := (CodeEntry.fresh emptyScope).code
  checked := (CodeEntry.fresh emptyScope).read host
  index := familyIndex
  agrees X := (CodeEntry.fresh_name (scope := emptyScope) (graph X)).trans (universeName_graph _)

private abbrev domain := units base
private abbrev terminal := scope.underExternal domain
private abbrev terminalSite := site.externalBinder domain

private theorem externalCode_exists : ∃ code : Term terminal.total russellUniverse.{0},
    RawTerm.code host terminal (.variable 0) = some code ∧
      code.name = (domain.reindex scope.parameters).family.projection.thenMap original.code.name :=
  (ScopeWeakening.external scope domain).variable_code original.checked

private def terminalCode : CodeRead host terminalSite (.variable 0) where
  code := Classical.choose externalCode_exists
  checked := (Classical.choose_spec externalCode_exists).1
  index := (oldInput site.parameter domain).thenMap original.index
  agrees X :=
    (congrArg (terminalSite.chart X).thenMap (Classical.choose_spec externalCode_exists).2).trans
      ((congrArg (fun map => map.thenMap original.code.name) (site.external_chart_old domain X)).trans
        (congrArg ((oldInput site.parameter domain).map X).thenMap (original.agrees X)))

private abbrev body : TypeForm terminal.total := .decoded terminalCode.code
private abbrev formation : TypeForm scope.total := .externalProduct (domain.reindex scope.parameters) body

def writtenType : RawType := .externalProduct 7 (.decode (.variable 0))
def writtenCall : RawTerm := .externalApply (.variable 0) 7

private def recipe : Recipe host scope writtenType formation :=
  .external rfl (.decoded terminalCode.checked)

private def program : Program host site writtenType :=
  ⟨formation, recipe, terminal, terminalSite, .variable 0, terminalCode,
    SignatureNativePrefixBoundarySystems.decoded terminalCode [] .nil,
    .external site rfl (.decoded terminalCode.checked) (.done (.decoded terminalCode.checked) terminalSite)⟩

private abbrev installed := program.head.bound
private abbrev current := scope.bind formation
private abbrev route := Route.identity installed
private abbrev restriction := SignatureNativeInstalledDecodedSpines.reachedRestriction program route
private abbrev begin := initial program route (Map.identityMap base)
private def operands : Operands host installed := fun _ => none
private abbrev arguments : List Operand := [.external 7]

private def nativeUnit : Argument (domain.reindex begin.base) :=
  (units_reindex begin.base).symm ▸ singleton current.base

private theorem nativeChecked : host.external.term current.base 7 = some ⟨domain.reindex begin.base, nativeUnit⟩ := by
  change some (⟨domain, singleton current.base⟩ : (family : Fibrant.{1,0} current.base) × Argument family) = _
  let same := units_reindex begin.base
  change some (⟨domain, singleton current.base⟩ : (family : Fibrant.{1,0} current.base) × Argument family) =
    some ⟨domain.reindex begin.base, same.symm ▸ singleton current.base⟩
  generalize domain.reindex begin.base = family at same ⊢
  cases same
  rfl

private theorem fits : ExternalFits restriction begin domain nativeUnit :=
  externalFits_of_parameters restriction begin domain nativeUnit (fun _ => rfl)

private abbrev reached := externalCursor restriction begin domain nativeUnit fits

private theorem specialized : specializeProgram program route (Map.identityMap base) operands arguments = some reached := by
  change ((begin.externalStep (host := host) restriction domain 7).bind fun entered => some entered) = _
  rw [externalStep_replays restriction begin domain nativeUnit fits 7 nativeChecked, Option.bind_some]

private abbrev fresh := Section.fresh (original := scope) formation

private theorem lexicalDomain : domain.reindex current.parameters =
    (domain.reindex scope.parameters).reindex fresh.parameter :=
  (domain.reindex_compose scope.parameters fresh.parameter).symm

private def lexicalUnit : Argument ((domain.reindex scope.parameters).reindex fresh.parameter) :=
  lexicalDomain ▸ pullArgument current.parameters (singleton current.base)

private abbrev operand := externalArgument fresh.parameter (domain.reindex scope.parameters) lexicalUnit

private theorem operandOver : Over (domain.reindex scope.parameters).family.projection fresh.parameter operand :=
  externalArgument_at fresh.parameter (domain.reindex scope.parameters) lexicalUnit

private abbrev result := cut body fresh.parameter fresh.term fresh.over operand operandOver

private theorem lexicalCut : host.largeApply current fresh.value 7 = some result.value :=
  (Host.largeApply_iff host current fresh.parameter (domain.reindex scope.parameters) body fresh.term fresh.over 7 _).mpr
    ⟨domain, singleton current.base, lexicalDomain, rfl, rfl⟩

private theorem operandChart (X : program.head.next.models.Obj) :
    (installed.chart X).thenMap operand.name = (reached.arity.map X).thenMap (terminalSite.chart X.old) := by
  apply Map.equal_of_apply_eq
  intro d point
  have prior := (bind_reads_earlier program.lowered X).trans
    (congrArg (fun map => map.thenMap (site.chart X.old))
      (externalCursor_prior restriction begin domain nativeUnit fits X)).symm
  apply Sigma.ext
  · exact (operandOver ((installed.chart X).apply point)).trans
      ((congrArg (fun map => map.apply point) prior).trans
        (congrArg (fun map => map.apply ((reached.arity.map X).apply point))
          (site.external_chart_old domain X.old)).symm)
  · exact heq_of_eq (Unit.ext _ _)

private def replay (X : program.head.next.models.Obj) :
    Replay host current (installed.chart X) X.old program.steps (.variable 0) arguments
      (Map.identityMap _) (reached.arity.map X) fresh result :=
  .external operand operandOver lexicalCut (externalCursor_prior restriction begin domain nativeUnit fits X) (operandChart X) .done

private theorem hasName : ∃ name : ResultName host current (result.parameter.thenMap terminalCode.code.name),
    name.source = .variable 1 := by
  obtain ⟨code, checked, named⟩ := (ScopeWeakening.bind scope formation).variable_code original.checked
  refine ⟨⟨.variable 1, code, checked, named.trans ?_⟩, rfl⟩
  have pulled : terminalCode.code.name = (domain.reindex scope.parameters).family.projection.thenMap original.code.name :=
    (Classical.choose_spec externalCode_exists).2
  have entireParameter : operand.name.thenMap (domain.reindex scope.parameters).family.projection = fresh.parameter :=
    Map.equal_of_apply_eq operandOver
  exact (congrArg (fun map => map.thenMap original.code.name) entireParameter).symm.trans
    (congrArg operand.name.thenMap pulled.symm)

private abbrev names := nameAt host current (.variable 1)

private theorem applied : ∃ accepted : MemberRead host installed writtenCall,
    readProgram program route (Map.identityMap base) operands names 0 arguments = some accepted := by
  obtain ⟨name, source⟩ := hasName
  have named : names (result.parameter.thenMap terminalCode.code.name) = some name := by
    change nameAt host current (.variable 1) (result.parameter.thenMap terminalCode.code.name) = some name
    rw [← source]
    exact nameAt_replays name
  exact readFreshProgram_of_cuts program arguments operands names specialized replay name named

private def tape : Tape host site [writtenType] installed := .cons program.head (.nil _)

/-- The ordinary raw signature accepts the installed dependent product. -/
theorem declaration_checked : checkSignature host scope [writtenType] = some current := tape.checks

private abbrev functions := (Functions.empty host site).advance program.head

private abbrev selectedProgram : {program' : Program host site writtenType // program'.head = program.head} :=
  ⟨program, rfl⟩

private abbrev entry := Entry.install selectedProgram

private theorem retained : functions.atAddress 0 = some entry := by
  change (SignatureNativeInstalledDecodedSpines.recognize program.head).map Entry.install = _
  rw [SignatureNativeInstalledDecodedSpines.recognize_program, Option.map_some]

/-- The actual final slot is evaluated at its written external argument.
    The result retains the original type and is available as a member. -/
theorem installed_call : ∃ accepted : MemberRead host installed writtenCall,
    functions.readWith operands names writtenCall = some accepted := by
  obtain ⟨accepted, found⟩ := applied
  exact ⟨accepted, Functions.readWith_replays functions operands names 0 (.external 7) [] retained found⟩

/-- The same written call can become the strict positive operand at its
    evaluated native index. The result type is the actual earlier slot. -/
theorem installed_operand : ∃ (accepted : MemberRead host installed writtenCall) (member : Member host installed writtenCall),
    functions.readStrictWith operands names writtenCall = some accepted ∧
      accepted.typeSource = .variable 1 ∧
      (selectDomain accepted (domainsAtIndices accepted.type [member.index])).isSome := by
  let checked : RawTerm.elaborate host current writtenCall = some result.value :=
    (replay program.head.next.terminal.obj).checked (fresh_reads formation)
  let lexical := LexicalMember.ofSection result checked
  have observed : Observes program route reached lexical :=
    observes_of_cuts program route 0 arguments (fun _ => Map.identityMap _) (fun _ => rfl) replay checked
  let member := toCarrier program route reached lexical PreservesCarrier.identity observed
  obtain ⟨name, source⟩ := hasName
  have named : names lexical.code = some name := by
    change (nameAt host current (.variable 1)) (result.parameter.thenMap terminalCode.code.name) = some name
    rw [← source]
    exact nameAt_replays name
  let accepted := memberRead member name
  have applied : entry.readStrict operands names 0 arguments = some accepted :=
    readStrictProgram_replays program route PreservesCarrier.identity (Map.identityMap base) operands names 0 arguments
      specialized observed name named
  exact ⟨accepted, member, Functions.readStrictWith_replays functions operands names 0 (.external 7) [] retained applied,
    source, Option.isSome_iff_exists.mpr (memberRead_selects member name)⟩

section Suffix

private def suffix : Head host installed .typeUniverse := .universe
private abbrev after := suffix.bound
private abbrev afterScope := current.bind .universeType
private abbrev afterRoute := route.advance suffix
private abbrev afterRestriction := SignatureNativeInstalledDecodedSpines.reachedRestriction program afterRoute
private abbrev afterEntry := entry.advance suffix
private abbrev laterFunctions := functions.advance suffix
private abbrev afterBegin := initial program afterRoute (Map.identityMap base)
private def afterOperands : Operands host after := fun _ => none
private abbrev forget := (ScopeWeakening.bind current .universeType).map
private abbrev afterFresh := fresh.weaken forget

private def afterNativeUnit : Argument (domain.reindex afterBegin.base) := nativeUnit

private theorem afterNativeChecked : host.external.term afterScope.base 7 =
    some ⟨domain.reindex afterBegin.base, afterNativeUnit⟩ := nativeChecked

private theorem afterFits : ExternalFits afterRestriction afterBegin domain afterNativeUnit :=
  externalFits_of_parameters afterRestriction afterBegin domain afterNativeUnit (fun _ => rfl)

private abbrev afterReached := externalCursor afterRestriction afterBegin domain afterNativeUnit afterFits

private theorem afterSpecialized :
    specializeProgram program afterRoute (Map.identityMap base) afterOperands arguments = some afterReached := by
  change ((afterBegin.externalStep (host := host) afterRestriction domain 7).bind fun entered => some entered) = _
  rw [externalStep_replays afterRestriction afterBegin domain afterNativeUnit afterFits 7 afterNativeChecked, Option.bind_some]

private theorem afterLexicalDomain : domain.reindex afterScope.parameters =
    (domain.reindex scope.parameters).reindex afterFresh.parameter :=
  (domain.reindex_compose scope.parameters afterFresh.parameter).symm

private def afterLexicalUnit : Argument ((domain.reindex scope.parameters).reindex afterFresh.parameter) :=
  afterLexicalDomain ▸ pullArgument afterScope.parameters (singleton afterScope.base)

private abbrev afterOperand := externalArgument afterFresh.parameter (domain.reindex scope.parameters) afterLexicalUnit

private theorem afterOperandOver : Over (domain.reindex scope.parameters).family.projection afterFresh.parameter afterOperand :=
  externalArgument_at afterFresh.parameter (domain.reindex scope.parameters) afterLexicalUnit

private abbrev afterResult := cut body afterFresh.parameter afterFresh.term afterFresh.over afterOperand afterOperandOver

private theorem afterLexicalCut : host.largeApply afterScope afterFresh.value 7 = some afterResult.value :=
  (Host.largeApply_iff host afterScope afterFresh.parameter (domain.reindex scope.parameters) body
    afterFresh.term afterFresh.over 7 _).mpr ⟨domain, singleton afterScope.base, afterLexicalDomain, rfl, rfl⟩

private theorem afterPrior (X : suffix.next.models.Obj) :
    (after.chart X).thenMap afterFresh.parameter = site.chart X.old.old :=
  (congrArg (fun map => map.thenMap fresh.parameter) (reads_old installed X)).trans (bind_reads_earlier program.lowered X.old)

private theorem afterOperandChart (X : suffix.next.models.Obj) :
    (after.chart X).thenMap afterOperand.name = (afterReached.arity.map X).thenMap (terminalSite.chart X.old.old) := by
  apply Map.equal_of_apply_eq
  intro d point
  have prior := (afterPrior X).trans
    (congrArg (fun map => map.thenMap (site.chart X.old.old))
      (externalCursor_prior afterRestriction afterBegin domain afterNativeUnit afterFits X)).symm
  apply Sigma.ext
  · exact (afterOperandOver ((after.chart X).apply point)).trans
      ((congrArg (fun map => map.apply point) prior).trans
        (congrArg (fun map => map.apply ((afterReached.arity.map X).apply point))
          (site.external_chart_old domain X.old.old)).symm)
  · exact heq_of_eq (Unit.ext _ _)

private def afterReplay (X : suffix.next.models.Obj) :
    Replay host afterScope (after.chart X) X.old.old program.steps (.variable 1) arguments
      (Map.identityMap _) (afterReached.arity.map X) afterFresh afterResult :=
  .external afterOperand afterOperandOver afterLexicalCut
    (externalCursor_prior afterRestriction afterBegin domain afterNativeUnit afterFits X) (afterOperandChart X) .done

def retainedCall : RawTerm := .externalApply (.variable 1) 7

private theorem afterName : ∃ name : ResultName host afterScope (afterResult.parameter.thenMap terminalCode.code.name),
    name.source = .variable 2 := by
  obtain ⟨beforeCode, checked, named⟩ := (ScopeWeakening.bind scope formation).variable_code original.checked
  obtain ⟨code, read, moved⟩ := (ScopeWeakening.bind current .universeType).variable_code checked
  refine ⟨⟨.variable 2, code, read, moved.trans ((congrArg forget.thenMap named).trans ?_)⟩, rfl⟩
  have pulled : terminalCode.code.name = (domain.reindex scope.parameters).family.projection.thenMap original.code.name :=
    (Classical.choose_spec externalCode_exists).2
  have entireParameter : afterOperand.name.thenMap (domain.reindex scope.parameters).family.projection = afterFresh.parameter :=
    Map.equal_of_apply_eq afterOperandOver
  exact (congrArg (fun map => map.thenMap original.code.name) entireParameter).symm.trans
    (congrArg afterOperand.name.thenMap pulled.symm)

private abbrev afterNames := nameAt host afterScope (.variable 2)

private def retainedTape : Tape host site [writtenType, .typeUniverse] after :=
  .cons program.head (.cons suffix (.nil _))

theorem retained_declaration_checked : checkSignature host scope [writtenType, .typeUniverse] = some afterScope :=
  retainedTape.checks

/-- After another actual declaration, both lexical addresses shift by
    one and the stored method still supplies a strict positive operand. -/
theorem retained_operand : ∃ (accepted : MemberRead host after retainedCall) (member : Member host after retainedCall),
    laterFunctions.readStrictWith afterOperands afterNames retainedCall = some accepted ∧
      accepted.typeSource = .variable 2 ∧
      (selectDomain accepted (domainsAtIndices accepted.type [member.index])).isSome := by
  let checked : RawTerm.elaborate host afterScope retainedCall = some afterResult.value :=
    (afterReplay suffix.next.terminal.obj).checked rfl
  let lexical := LexicalMember.ofSection afterResult checked
  have initialName (X : suffix.next.models.Obj) : (after.chart X).thenMap afterFresh.term.name =
      (Map.identityMap _).thenMap (SignatureNativeMixedHeadInstallation.freshGraph program.lowered X.old).value :=
    congrArg (fun map => map.thenMap fresh.term.name) (reads_old installed X)
  have observed : Observes program afterRoute afterReached lexical :=
    observes_of_cuts program afterRoute 1 arguments (fun _ => Map.identityMap _) initialName afterReplay checked
  let member := toCarrier program afterRoute afterReached lexical afterEntry.carrier observed
  obtain ⟨name, source⟩ := afterName
  have named : afterNames lexical.code = some name := by
    change (nameAt host afterScope (.variable 2)) (afterResult.parameter.thenMap terminalCode.code.name) = some name
    rw [← source]
    exact nameAt_replays name
  let accepted := memberRead member name
  have applied : afterEntry.readStrict afterOperands afterNames 1 arguments = some accepted :=
    readStrictProgram_replays program afterRoute afterEntry.carrier (Map.identityMap base)
      afterOperands afterNames 1 arguments afterSpecialized observed name named
  have stored : laterFunctions.atAddress 1 = some afterEntry := by
    change (functions.atAddress 0).map (fun previous => previous.advance suffix) = _
    rw [retained, Option.map_some]
  exact ⟨accepted, member, Functions.readStrictWith_replays laterFunctions afterOperands afterNames 1 (.external 7) [] stored applied,
    source, Option.isSome_iff_exists.mpr (memberRead_selects member name)⟩

end Suffix

end
end NatCubical.Glue.Sections.SignatureNativeInstalledDecodedSpineExample
