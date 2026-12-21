import CubicalSignatureKaposiKovacsExternalParameterReplay
import CubicalSignatureNativeCheckedDependentProductJ
import CubicalSignatureKaposiKovacsMemberIdentityReplay
import CubicalSignatureNativeCheckedJLineReplay

namespace NatCubical.Glue.Sections.SignatureNativeNonmonicExternalReplayExample

open SignatureIdentityCompiler (Context)
open SignatureSurface (Synthesized Term)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsExternalParameterReplay (ScopeChange ExternalCode)
open SignatureKaposiKovacsScopedVariableReplay (Renaming)
open SignatureFormedValueReplay (CoreChart ValueChart coreReads)
open SignatureLexicalChartReindex (observe_weaken)
open SignatureKaposiKovacsDisplayedTermIdentity (JRead codeJ_replay)
open SignatureNativeCheckedJLine
open SignatureKaposiKovacsDisplayedComputedDoubleProductApplyExample (base)
open SignatureNativeCheckedDependentProductJ
  (host scope call startCode external second second_reads motiveSource written)

noncomputable section

def targetBase : Context.{0} where
  At _ := ULift Bool
  restrict point _ := point
  identity _ := rfl
  compose _ _ _ := rfl
  congruent := by intros; rfl

/-- Both actual Boolean parameters substitute the one original
    external parameter. This really changes the external base. -/
def collapse : Map targetBase base := ⟨fun _ => ⟨()⟩, fun _ _ => rfl⟩

theorem collapse_noninjective : ¬ Function.Injective (@collapse.apply 0) := by
  intro injective
  have impossible : (⟨false⟩ : ULift Bool) = ⟨true⟩ := injective rfl
  cases congrArg ULift.down impossible

def targetScope : Scope.{0} :=
  ⟨targetBase, targetBase, Map.identityMap _, scope.locals.map (Value.weaken collapse)⟩

private theorem endpoint_code_weakens (term : Term scope.total russellUniverse.{0}) :
    ValueChart collapse (.core (.code term)) ((Value.core (.code term)).weaken collapse) :=
  .core (.code rfl)

private theorem member_weakens {code : Map scope.total russellUniverse.{0}}
    (member : SignatureSurface.MemberAt code) :
    ValueChart collapse (.core (.member code member)) ((Value.core (.member code member)).weaken collapse) :=
  .core (.member ⟨rfl, observe_weaken collapse member⟩)

private theorem locals_chart {slot : Nat} {value : Value scope.total} (read : scope.locals[slot]? = some value) :
    ValueChart collapse value (value.weaken collapse) := by
  cases slot with
  | zero =>
    have chosen : value = .core (.member (SignatureNativeCheckedDependentProductJ.binder.refl.thenMap
        SignatureNativeCheckedDependentProductJ.product.form.name) SignatureNativeCheckedDependentProductJ.method) :=
      (Option.some.inj read).symm
    subst value
    exact member_weakens _
  | succ k =>
    cases k with
    | zero =>
      have chosen : value = .core (.code startCode) := (Option.some.inj read).symm
      subst value
      exact endpoint_code_weakens _
    | succ k =>
      have absent : scope.locals[k + 2]? = none := by
        change [_, _][k + 1 + 1]? = _
        rfl
      cases absent.symm.trans read

def change : ScopeChange scope targetScope where
  base := collapse
  rename := ⟨collapse, id, fun {_slot value} read =>
    ⟨value.weaken collapse, List.getElem?_map.trans (congrArg (Option.map (Value.weaken collapse)) read),
      locals_chart read⟩⟩
  parameters := rfl

abbrev newFirst := external.reindex collapse
abbrev newSecond := second.reindex (external.family.reindexFamilyMap collapse).value

/-- The target host chooses the two actual pulled external types at the
    two different reached external contexts. The inner one still
    depends on the preceding local numeral. -/
def targetHost : Host.{0} := by
  classical
  exact {
    external := ⟨fun X token =>
      if token = 7 then
        if named : targetBase = X then some (named ▸ newFirst) else none
      else if token = 8 then
        if named : newFirst.family.total = X then some (named ▸ newSecond) else none
      else none, fun _ _ => none⟩
    identity := {
      lookup := fun _ _ => none
      names := fun _ _ _ => False
      lookup_exact := by simp
      converts := Eq
      decide := fun _ _ => Classical.propDecidable _
      sound := id }
    smallProduct := fun _ _ => none }

theorem target_first : targetHost.external.type targetBase 7 = some newFirst := by
  classical
  change (if named : targetBase = targetBase then some (named ▸ newFirst) else none) = _
  exact dite_eq_left rfl

theorem target_second : targetHost.external.type newFirst.family.total 8 = some newSecond := by
  classical
  change (if named : newFirst.family.total = newFirst.family.total then some (named ▸ newSecond) else none) = _
  exact dite_eq_left rfl

theorem target_second_fibre {d : Nat} (argument : newFirst.family.total.At d) :
    newSecond.family.fibre argument = Fin ((SignatureNativeCheckedDependentProductJ.firstIndex.apply
      ((external.family.reindexFamilyMap collapse).value.apply argument)) + 1) := rfl

def shape : ExternalCode motiveSource := .product 7 (.product 8 (.var 1))

theorem selected_domains : ExternalCode.TokenReads host targetHost (change.underMotive call.binder) shape := by
  intro first read
  have same : first = external := Option.some.inj (read.symm.trans (rfl : _ = some external))
  subst first
  refine ⟨target_first, ?_⟩
  intro inner innerRead
  have equal : inner = second := Option.some.inj (innerRead.symm.trans second_reads)
  subst inner
  exact ⟨target_second, True.intro⟩

abbrev movedBinder := SignatureBasedSourceReindex.binderOf change.rename.change call.binder

/-- The nested Π body itself rechecks after the actual changed motive
    binders, with the complete strict code change. -/
theorem motive_rechecks :
    ∃ body : Term (targetScope.underMotive movedBinder).total russellUniverse.{0},
      RawTerm.code targetHost (targetScope.underMotive movedBinder) motiveSource = some body ∧
        body.name = (change.underMotive call.binder).rename.change.thenMap call.premises.code.name :=
  ExternalCode.recheck host targetHost shape (change.underMotive call.binder) selected_domains call.premises.codeAt

private theorem proof_rechecks :
    ∃ proof, (RawTerm.elaborate targetHost targetScope (.codeRefl (.variable 1))).bind Value.eraseCore = some proof ∧
      CoreChart collapse call.proof proof := by
  have codeReplay : SignatureKaposiKovacsMemberIdentityReplay.CodeReplay host targetHost collapse (.variable 1) (.variable 1) :=
    fun _ code => change.rename.codeVariable host targetHost code
  have accepted : RawTerm.elaborate host scope (.codeRefl (.variable 1)) = some (.core call.proof) := rfl
  obtain ⟨value, reads, chart⟩ := SignatureKaposiKovacsMemberIdentityReplay.codeRefl_rechecks
    host targetHost collapse codeReplay _ accepted
  obtain ⟨proof, erased, exactChart⟩ := coreReads.erase chart call.proof rfl
  exact ⟨proof, Option.bind_eq_some_iff.mpr ⟨value, reads, erased⟩, exactChart⟩

/-- Recheck the original written code-J after the noninjective change.
    The whole native fill, rather than only its emitted value, descends. -/
theorem whole_rechecks :
    ∃ (point : Term targetScope.total russellUniverse.{0})
      (moved : JRead targetHost targetScope (.code point) motiveSource (.variable 0) (.variable 1) (.codeRefl (.variable 1))),
      RawTerm.elaborate targetHost targetScope written = some (.core moved.result.output) ∧
        Kernel.line moved.result = (Kernel.line call.result).substitute collapse := by
  obtain ⟨point, pointAt, pointName⟩ := change.rename.codeVariable host targetHost
    (show RawTerm.code host scope (.variable 1) = some startCode from rfl)
  obtain ⟨body, bodyAt, bodyName⟩ := motive_rechecks
  obtain ⟨method, methodAt, methodName⟩ := change.rename.coreVariable host targetHost call.premises.methodAt
  obtain ⟨endpoint, endpointAt, endpointName⟩ := change.rename.coreVariable host targetHost call.endpointAt
  obtain ⟨proof, proofAt, proofName⟩ := proof_rechecks
  have converts : SignatureMemberConversionReplay.ConversionReplay host.identity targetHost.identity :=
    SignatureMemberConversionReplay.ConversionReplay.of_reflexive (fun _ _ => rfl)
  obtain ⟨moved, _, line⟩ := SignatureNativeCheckedJLineReplay.recheck call converts (.code pointName)
    bodyAt (.code bodyName) methodAt methodName endpointAt endpointName proofAt proofName
  exact ⟨point, moved, codeJ_replay pointAt moved, line⟩

/-- The emitted member is the upper endpoint of the transported whole line. -/
theorem rechecks :
    ∃ output, RawTerm.elaborate targetHost targetScope written = some (.core output) ∧
      CoreChart collapse call.result.output output := by
  obtain ⟨_, moved, accepted, line⟩ := whole_rechecks
  exact ⟨moved.result.output, accepted, SignatureNativeCheckedJLineReplay.result_along call.result moved.result line⟩

end
end NatCubical.Glue.Sections.SignatureNativeNonmonicExternalReplayExample
