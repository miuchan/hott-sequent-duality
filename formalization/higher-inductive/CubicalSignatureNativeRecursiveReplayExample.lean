import CubicalSignatureKaposiKovacsRecursiveConstructorReplay
import CubicalSignatureNativeExternalKernelExample

namespace NatCubical.Glue.Sections.SignatureNativeRecursiveReplayExample

open SignatureIdentityCompiler (Context Binder CodeIdentity)
open SignatureSurface (Term MemberAt LargePathAt)
open SignatureLexicalTypeClosure (Value TypeForm)
open SignatureKaposiKovacsSyntax (Host Scope RawType RawTerm RawSignature checkSignature)
open SignatureKaposiKovacsExternalParameterReplay (ScopeChange)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads rechecks)
open SignatureKaposiKovacsRecursiveBasedReplay (WholeReplay ValueReplay MotiveReplay codeJ_whole)
open SignatureKaposiKovacsRecursiveConstructorReplay (declaration)
open SignatureKaposiKovacsRecursiveSignatureReplay (Rechecked)
open SignatureKaposiKovacsRawRenaming (term_id signature_id finalAddresses)
open SignatureKaposiKovacsDisplayedComputedPositiveCodeExample (units units_reindex)
open SignatureKaposiKovacsDisplayedComputedDoubleProductApplyExample (base)
open SignatureNativeNonmonicExternalReplayExample (targetBase collapse collapse_noninjective)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureKaposiKovacsDisplayedTermIdentity (BasedRead JRead codeJ_replay)
open SignatureBasedJReplay (kernelCheck)
open SignatureBasedSourceReindex (kernel_output)
open SignatureLexicalChartReindex (MemberChart)
open SignatureFormedValueReplay (ValueChart)

noncomputable section

/-- Both checkers name the canonical unit family at every external type
    token. This signature has no external term tokens. -/
def host : Host.{0} :=
  { SignatureNativeExternalKernelExample.host with
    external := ⟨fun X _ => some (units X), fun _ _ => none⟩ }

abbrev Admitted {D C : Context.{0}} (_ : Map D C) : Prop := True

theorem kernel : Kernel host host Admitted where
  domains {D C} {change} _ {token domain} accepted := by
    have chosen : domain = units C := Option.some.inj accepted.symm
    subst domain
    exact congrArg some (units_reindex change).symm
  arguments := by
    intro _ _ _ _ _ _ _ written
    cases written
  underExternal := fun {_ _ _} _ {_ _} _ => True.intro

theorem conversions : ConversionReplay host.identity host.identity :=
  ConversionReplay.of_reflexive (fun _ _ => rfl)

private theorem no_argument {X : Context.{0}} {token : Nat} : host.external.term X token = none := rfl

theorem applications : ApplicationReads host host Admitted where
  large := by
    intro old _ _ _ fn _ token _ _ accepted
    rw [host.largeApply_no_external old fn no_argument] at accepted
    cases accepted
  small := by
    intro old _ _ _ _ fn _ token _ _ _ value accepted
    change ((host.smallApplyWithOrigin old fn token).orElse fun _ => host.smallApplyComputed old fn token _) =
      some value at accepted
    rw [host.smallApplyWithOrigin_no_external old fn no_argument, Option.orElse_none,
      host.smallApplyComputed_no_external old fn _ no_argument] at accepted
    cases accepted

abbrev sourceInitial := Scope.empty base
abbrev targetInitial := Scope.empty targetBase

def change : ScopeChange sourceInitial targetInitial :=
  ⟨collapse, ⟨collapse, id, fun impossible => by cases impossible⟩, rfl⟩

def productSource : RawTerm := .infinitaryProduct 7 (.infinitaryProduct 8 (.variable 1))

def written : RawSignature := [.typeUniverse, .decode (.variable 0), .decode productSource]

abbrev afterUniverse := sourceInitial.bind (.universeType : TypeForm base)

private theorem universe_named : (RawTerm.code host afterUniverse (.variable 0)).isSome := rfl

def firstCode : Term afterUniverse.total russellUniverse.{0} :=
  Option.get _ universe_named

abbrev afterMember := afterUniverse.bind (.decoded firstCode)

private theorem product_named : (RawTerm.code host afterMember productSource).isSome := rfl

def productCode : Term afterMember.total russellUniverse.{0} :=
  Option.get _ product_named

abbrev finish := afterMember.bind (.decoded productCode)

theorem sourceSignature : checkSignature host sourceInitial written = some finish := rfl

def result : RawTerm := .variable 2
def motive : RawTerm := .variable 1
def method : RawTerm := .variable 1
def proof : RawTerm := .codeRefl result
def boundary : RawTerm := .codeJ result motive method result proof

private theorem result_named : (RawTerm.code host finish result).isSome := rfl

def resultCode : Term finish.total russellUniverse.{0} :=
  Option.get _ result_named

theorem sourceResult : RawTerm.code host finish result = some resultCode :=
  (Option.some_get result_named).symm

abbrev binder := Binder.codes resultCode.name

def motiveCode : Term (finish.underMotive binder).total russellUniverse.{0} :=
  Term.named ((SignatureLexical.boundCodeLine resultCode.name).endpoint true)

private theorem motive_read : RawTerm.code host (finish.underMotive binder) motive = some motiveCode := rfl

private theorem methodReads : ∃ member : MemberAt resultCode.name,
    (RawTerm.elaborate host finish method).bind Value.eraseCore = some (.member resultCode.name member) :=
  ⟨_, rfl⟩

def nativeMethod : MemberAt resultCode.name := Classical.choose methodReads

private theorem method_read :
    (RawTerm.elaborate host finish method).bind Value.eraseCore = some (.member resultCode.name nativeMethod) :=
  Classical.choose_spec methodReads

private theorem motive_lower : binder.refl.thenMap motiveCode.name = resultCode.name :=
  Map.equal_of_apply_eq fun point =>
    congrArg (fun (entry : binder.pointed.total.At _) => entry.2) (binder.refl_endpoint point)

private theorem basedExists : Nonempty (BasedRead host finish binder motive method) := by
  obtain ⟨⟨data, body, chosen⟩, prepared⟩ :=
    (SignatureSurface.Binding.motive_succeeds host.identity binder motiveCode (.member resultCode.name nativeMethod)).mpr
      motive_lower.symm
  exact ⟨⟨motiveCode, motive_read, .member resultCode.name nativeMethod, method_read, data, body, chosen, prepared⟩⟩

def based : BasedRead host finish binder motive method := Classical.choice basedExists

abbrev reflType := CodeIdentity.reflexive resultCode.name

def reflProof : LargePathAt reflType :=
  ⟨Term.named (CodeIdentity.refl resultCode.name), fun _ => rfl⟩

private theorem proof_read :
    (RawTerm.elaborate host finish proof).bind Value.eraseCore = some (.codePath reflType reflProof) := rfl

private theorem kernel_present :
    (kernelCheck host.identity (.code resultCode) rfl based.data based.body based.converted (.code resultCode)
      (.codePath reflType reflProof)).isSome :=
  (SignatureNativeOccurrenceChecks.kernel_accepts_iff host.identity (.code resultCode) rfl based.data based.body
    based.converted (.code resultCode) (.codePath reflType reflProof)).mpr ⟨rfl, rfl⟩

def call : JRead host finish (.code resultCode) motive method result proof :=
  ⟨binder, rfl, based, .code resultCode, rfl, .codePath reflType reflProof, proof_read,
    Option.get _ kernel_present, (Option.some_get kernel_present).symm⟩

theorem sourceTerm : RawTerm.elaborate host finish boundary = some (.core call.result.output) :=
  codeJ_replay sourceResult call

open SignatureNativeCheckedJLine

private theorem emittedType : Kernel.emittedCode call.result = resultCode.name := by
  obtain ⟨converted, convertedAt⟩ := (host.identity.conversion_exists resultCode.name resultCode.name).mpr rfl
  have arguments := SignatureKaposiKovacsDisplayedGeneralCodeMotive.kernel_code_arguments
    host.identity resultCode resultCode reflType reflProof based.data based.body based.converted
    convertedAt convertedAt call.kernelAt
  have selectedCode : based.code = motiveCode := Option.some.inj (based.codeAt.symm.trans motive_read)
  have names := based.code_exact.trans (congrArg Term.name selectedCode)
  change call.result.arguments.identity.thenMap based.data.code = resultCode.name
  rw [names]
  apply Map.equal_of_apply_eq
  intro d point
  exact (congrArg (fun (entry : binder.pointed.total.At d) => entry.2) (call.result.arguments.endpoint_at point)).trans
    (congrArg (fun args => (args.endpoint.apply point).2) arguments)

theorem sourceBoundary :
    ∃ member : MemberAt resultCode.name,
      (RawTerm.elaborate host finish boundary).bind (host.atMember resultCode) = some member := by
  obtain ⟨converted, accepted⟩ := (host.identity.member_exists (Kernel.emitted call.result)).mpr emittedType
  exact ⟨converted, Option.bind_eq_some_iff.mpr ⟨_, sourceTerm.trans
    (congrArg (fun output => some (Value.core output)) (kernel_output call.result)), accepted⟩⟩

private theorem addresses_fixed : finalAddresses id written = id := by
  funext slot
  rcases slot with _ | _ | _ | slot <;> rfl

/-- The whole structural compiler rechecks the original list and its
    written J constructor, yielding the transported result chart. -/
theorem checkedAfterCollapse :
    ∃ (compiled : Rechecked host Admitted finish targetInitial written id)
      (code : Term compiled.finish.total russellUniverse.{0})
      (original : MemberAt resultCode.name) (moved : MemberAt code.name),
      HEq compiled.move.base collapse ∧
      RawTerm.code host compiled.finish result = some code ∧
      (RawTerm.elaborate host compiled.finish boundary).bind (host.atMember code) = some moved ∧
      (RawTerm.elaborate host finish boundary).bind (host.atMember resultCode) = some original ∧
      MemberChart compiled.move.rename.change original moved := by
  obtain ⟨original, originalAt⟩ := sourceBoundary
  have rechecked := declaration conversions kernel applications change True.intro sourceSignature sourceResult originalAt
  change ∃ compiled : Rechecked host Admitted finish targetInitial
      (SignatureKaposiKovacsRawRenaming.signature id written) (finalAddresses id written), _ at rechecked
  obtain ⟨selected, code, codeAt, moved, movedAt, chart⟩ := rechecked
  let compiled : Rechecked host Admitted finish targetInitial written id :=
    ⟨selected.finish, selected.move, selected.admitted,
      by simpa only [signature_id] using selected.checked, selected.addresses_eq.trans addresses_fixed⟩
  have nextBase : compiled.finish.base = targetBase :=
    SignatureKaposiKovacsSyntax.signature_preserves_external host compiled.checked
  have exactCollapse {X : Context.{0}} (same : X = targetBase) (actual : Map X base) :
      HEq actual collapse := by
    subst X
    apply heq_of_eq
    apply Map.equal_of_apply_eq
    intro d point
    change (actual.apply point : ULift Unit) = ⟨()⟩
    exact ULift.ext (Unit.ext _ _)
  have selectedAddresses : finalAddresses change.rename.index written = id := addresses_fixed
  refine ⟨compiled, code, original, moved, exactCollapse nextBase compiled.move.base, ?_, ?_, originalAt, chart⟩
  · simpa only [selectedAddresses, term_id] using codeAt
  · simpa only [selectedAddresses, term_id] using movedAt

/-- The transported terminal scope also rechecks the unchanged raw
    constructor before the final result conversion. -/
theorem termAfterCollapse (compiled : Rechecked host Admitted finish targetInitial written id) :
    ∃ value, RawTerm.elaborate host compiled.finish boundary = some value ∧
      ValueChart compiled.move.rename.change (.core call.result.output) value := by
  have moved := rechecks conversions kernel applications boundary compiled.move compiled.admitted _ sourceTerm
  simpa only [compiled.addresses_eq, term_id] using moved


/-- The same structural child rechecks preserve the full Russell line
    of the accepted written constructor in the terminal scope. -/
theorem wholeAfterCollapse (compiled : Rechecked host Admitted finish targetInitial written id) :
    WholeReplay host host compiled.move boundary boundary (.core call.result.output) := by
  have child (written : RawTerm) : ValueReplay host host compiled.move written written := by
    simpa only [compiled.addresses_eq, term_id] using rechecks conversions kernel applications written
      compiled.move compiled.admitted
  have opened : MotiveReplay host host compiled.move motive motive :=
    MotiveReplay.ofValues host host compiled.move fun selected =>
      rechecks conversions kernel applications motive (compiled.move.underMotive selected) compiled.admitted
  exact codeJ_whole host host compiled.move conversions (child result) opened (child method) (child result)
    (child proof) sourceTerm

theorem collapse_not_injective : ¬ Function.Injective (@change.base.apply 0) :=
  collapse_noninjective

end
end NatCubical.Glue.Sections.SignatureNativeRecursiveReplayExample
