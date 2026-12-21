import CubicalSignatureNativeInstalledCodePathSpineExample
import CubicalSignatureNativeNestedCodeJLexicalReplay
import CubicalSignatureNativeReboundCodeJSyntax

namespace NatCubical.Glue.Sections.SignatureNativeIteratedReboundCodeJExample

open SignatureIdentityCompiler (Binder CodeIdentity MotiveJudgement)
open SignatureSurface (Term MemberAt)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsDisplayedLocalCodes (ScopeWeakening)
open SignatureKaposiKovacsDisplayedTermIdentity (BasedRead)
open SignatureKaposiKovacsScopedVariableReplay (code_iff_erase)
open SignatureKaposiKovacsRawRenaming (term)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureLexicalChartReindex (eraseCore_weaken_member observeMember observe_weaken)
open SignatureBasedJReplay (kernel_reflexivity)
open SignatureNativeExternalKernelExample (host)
open SignatureNativePrefixCodeJSource (Elimination)
open SignatureNativePrefixCodeJOperandReplay (PathRead readOnProof_available readOnProof_eq_readCodeJ)
open SignatureNativePrefixRawCodeElimination (jCode jMember)
open SignatureNativeNestedCodeJLexicalReplay (MethodSelection nestedMethod outputAt)
open SignatureNativeInstalledCodePathSpineExample (compiled_j writtenJ shiftedProof)
open SignatureNativeReboundCodeJSyntax (bindEarlier)

noncomputable section

private def call (slot : Nat) (method : RawTerm) : RawTerm :=
  .codeJ (.variable slot) (.variable 1) method (.variable slot) (.codeRefl (.variable slot))

def firstWritten : RawTerm := bindEarlier id writtenJ (call 2 writtenJ)

def secondWritten : RawTerm := bindEarlier id firstWritten (call 3 firstWritten)

def laterWritten : RawTerm := call 4 (term (· + 1) firstWritten)

theorem first_syntax : firstWritten = call 3 (.variable 0) := rfl

theorem second_syntax : secondWritten = call 4 (.variable 0) := rfl

theorem retained_syntax : term (· + 1) firstWritten = call 4 (.variable 1) := rfl

variable {scope : Scope.{0}}

private abbrev codeBinder (code : Term scope.total russellUniverse.{0}) := Binder.codes code.name

private abbrev moving (code : Term scope.total russellUniverse.{0}) : Term (codeBinder code).scope russellUniverse.{0} :=
  Term.named ((SignatureLexical.boundCodeLine code.name).endpoint true)

private theorem moving_at (code : Term scope.total russellUniverse.{0}) :
    RawTerm.code host (scope.underMotive (codeBinder code)) (.variable 1) = some (moving code) := rfl

private theorem moving_refl (code : Term scope.total russellUniverse.{0}) :
    (codeBinder code).refl.thenMap (moving code).name = code.name := by
  apply Map.equal_of_apply_eq
  intro d point
  exact congrArg (fun value : (codeBinder code).pointed.total.At d => value.2) ((codeBinder code).refl_endpoint point)

private def reflexiveProof {raw : RawTerm} {code : Term scope.total russellUniverse.{0}}
    (checked : RawTerm.code host scope raw = some code) : PathRead host scope (.codeRefl raw) where
  type := CodeIdentity.reflexive code.name
  path := ⟨Term.named (CodeIdentity.refl code.name), fun _ => rfl⟩
  checked := by
    change ((RawTerm.code host scope raw).bind fun start =>
      (SignatureSurface.Binding.reflectReflexivity (.code start)).map Value.core).bind Value.eraseCore = _
    rw [checked, Option.bind_some]
    rfl

private theorem moving_emitted {start method : RawTerm}
    (found : Elimination host scope start (.variable 1) method start (.codeRefl start)) : jCode found = found.first.name := by
  let prior := found.fixed.premises
  let path := reflexiveProof found.startAt
  have reached : found.call.endpoint = .code found.first := Option.some.inj
    (found.call.endpointAt.symm.trans (code_iff_erase.mp found.startAt))
  have proof : found.call.proof = path.value := Option.some.inj (found.call.proofAt.symm.trans path.checked)
  have checked := found.fixed.read
  rw [reached, proof] at checked
  have args := kernel_reflexivity host.identity (.code found.first) rfl prior.data prior.body prior.converted
    (show SignatureSurface.Binding.reflectReflexivity (.code found.first) = some path.value from rfl) checked
  have name : prior.code = moving found.first := Option.some.inj (prior.codeAt.symm.trans (moving_at found.first))
  change prior.data.atArguments found.fixed.result.arguments.identity = _
  rw [args, MotiveJudgement.atArguments, prior.code_exact, name]
  exact moving_refl found.first

private theorem moving_available {start method : RawTerm} {code : Term scope.total russellUniverse.{0}}
    {type : Map scope.total russellUniverse.{0}} {member : MemberAt type}
    (startAt : RawTerm.code host scope start = some code)
    (methodAt : (RawTerm.elaborate host scope method).bind Value.eraseCore = some (.member type member))
    (fits : type = code.name) : ∃ found : Elimination host scope start (.variable 1) method start (.codeRefl start),
      found.first = code := by
  have converts : host.identity.converts type ((codeBinder code).refl.thenMap (moving code).name) :=
    fits.trans (moving_refl code).symm
  obtain ⟨⟨data, body, converted⟩, prepared⟩ := (SignatureSurface.Binding.motive_succeeds host.identity
    (codeBinder code) (moving code) (.member type member)).mpr converts
  let based : BasedRead host scope (codeBinder code) (.variable 1) method :=
    ⟨moving code, moving_at code, _, methodAt, data, body, converted, prepared⟩
  have available := readOnProof_available (reflexiveProof startAt) startAt (code_iff_erase.mp startAt) based rfl rfl
  obtain ⟨found, _⟩ := Option.isSome_iff_exists.mp available
  exact ⟨found, Option.some.inj (found.startAt.symm.trans startAt)⟩

section Bind

variable {start motive method endpoint proof : RawTerm}
  (earlier : Elimination host scope start motive method endpoint proof)

abbrev opened := scope.decoded (Term.named (jCode earlier))

private abbrev forget := (Russell.decodeFibrant (jCode earlier)).family.projection

private abbrev freshName := (forget earlier).thenMap (jCode earlier)

private def fresh : MemberAt (freshName earlier) :=
  SignatureLexical.member (forget earlier) (jCode earlier) (Map.identityMap _) (fun _ => rfl)

private theorem fresh_at : (RawTerm.elaborate host (opened earlier) (.variable 0)).bind Value.eraseCore =
    some (.member (freshName earlier) (fresh earlier)) := rfl

private theorem fresh_step {slot : Nat} {code : Term scope.total russellUniverse.{0}}
    (atCode : RawTerm.code host scope (.variable slot) = some code) (compatible : jCode earlier = code.name) :
    ∃ found : Elimination host (opened earlier) (.variable (slot + 1)) (.variable 1) (.variable 0)
      (.variable (slot + 1)) (.codeRefl (.variable (slot + 1))), found.first.name = freshName earlier := by
  obtain ⟨chosen, checked, named⟩ := (ScopeWeakening.decoded scope (Term.named (jCode earlier))).variable_code atCode
  have same : freshName earlier = chosen.name := (congrArg (forget earlier).thenMap compatible).trans named.symm
  obtain ⟨found, first⟩ := moving_available checked (fresh_at earlier) same
  exact ⟨found, (congrArg Term.name first).trans same.symm⟩

end Bind

private theorem initial_code {scope : Scope.{0}}
    (found : Elimination host scope (.variable 2) (.variable 4) (.variable 0) (.variable 2) shiftedProof) :
    jCode found = found.first.name := by
  let body := found.fixed.premises
  obtain ⟨weakened, checked, names⟩ := (ScopeWeakening.motive scope (codeBinder found.first)).variable_code found.startAt
  have chosen := congrArg Term.name (Option.some.inj (body.codeAt.symm.trans checked))
  have codeName : body.data.code = (codeBinder found.first).forget.thenMap found.first.name :=
    body.code_exact.trans (chosen.trans names)
  change found.fixed.result.arguments.identity.thenMap body.data.code = _
  rw [codeName]
  apply Map.equal_of_apply_eq
  intro d point
  exact congrArg found.first.name.apply (found.fixed.result.arguments.parameter_at point)

/-- Both extensions are actual decoded lexical scopes. The final call
    takes the earlier rebound call as its literal written method. -/
structure Iterated where
  scope : Scope.{0}
  earlier : Elimination host scope (.variable 2) (.variable 4) (.variable 0) (.variable 2) shiftedProof
  first : Elimination host (opened earlier) (.variable 3) (.variable 1) (.variable 0) (.variable 3) (.codeRefl (.variable 3))
  second : Elimination host (opened first) (.variable 4) (.variable 1) (.variable 0) (.variable 4) (.codeRefl (.variable 4))
  retained : Elimination host (opened first) (.variable 4) (.variable 1) (.variable 1) (.variable 4) (.codeRefl (.variable 4))
  later : Elimination host (opened first) (.variable 4) (.variable 1) (term (· + 1) firstWritten) (.variable 4) (.codeRefl (.variable 4))

theorem selected (converts : ConversionReplay host.identity host.identity)
    (applications : ApplicationReads host host (fun {_ _} _ => True)) : Nonempty Iterated := by
  obtain ⟨_, earlier, _, _, _, _⟩ := compiled_j converts applications
  obtain ⟨first, firstName⟩ := fresh_step earlier earlier.startAt (initial_code earlier)
  obtain ⟨second, _⟩ := fresh_step first first.startAt (moving_emitted first)
  obtain ⟨code, codeAt, codeName⟩ := (ScopeWeakening.decoded (opened earlier) (Term.named (jCode first))).variable_code first.startAt
  let old := Value.core (.member (freshName earlier) (fresh earlier))
  have retainedAt : RawTerm.elaborate host (opened first) (.variable 1) = some (old.weaken (forget first)) := rfl
  obtain ⟨_, shifted, erased, chart⟩ := eraseCore_weaken_member (forget first)
    (show old.eraseCore = some (.member (freshName earlier) (fresh earlier)) from rfl)
  have fits := chart.code_exact.trans ((congrArg (forget first).thenMap firstName.symm).trans codeName.symm)
  obtain ⟨retained, retainedName⟩ := moving_available codeAt
    (Option.bind_eq_some_iff.mpr ⟨_, retainedAt, erased⟩) fits
  obtain ⟨later, _⟩ := moving_available codeAt (outputAt retained)
    ((moving_emitted retained).trans (congrArg Term.name retainedName))
  exact ⟨⟨_, earlier, first, second, retained, later⟩⟩

theorem Iterated.checks (result : Iterated) :
    RawTerm.elaborate host (opened result.earlier) firstWritten = some result.first.output ∧
      RawTerm.elaborate host (opened result.first) secondWritten = some result.second.output ∧
      RawTerm.elaborate host (opened result.first) laterWritten = some result.later.output ∧
      MethodSelection result.later.fixed.premises (jMember result.retained) :=
  ⟨result.first.checks, result.second.checks, result.later.checks, nestedMethod result.retained result.later⟩

/-- Substitute both actual selected kernel members into the successive decoded binders. -/
def Iterated.selectedScope (result : Iterated) : Map result.scope.total (opened result.first).total :=
  (jMember result.earlier).term.name.thenMap (jMember result.first).term.name

theorem Iterated.selectedScope_over (result : Iterated) :
    (result.selectedScope.thenMap (forget result.first)).thenMap (forget result.earlier) = Map.identityMap result.scope.total := by
  apply Map.equal_of_apply_eq
  intro d point
  exact (congrArg (forget result.earlier).apply ((jMember result.first).atParameter
    ((jMember result.earlier).term.name.apply point))).trans ((jMember result.earlier).atParameter point)

def Iterated.closed (result : Iterated) : MemberAt (result.selectedScope.thenMap (jCode result.later)) :=
  SignatureLexical.member result.selectedScope (jCode result.later)
    (result.selectedScope.thenMap (jMember result.later).term.name)
    (fun point => (jMember result.later).atParameter (result.selectedScope.apply point))

/-- The complete later payload pulls back through both selected sections in their original order. -/
theorem Iterated.closed_observes (result : Iterated) :
    observeMember result.closed = (jMember result.earlier).term.name.thenMap
      ((jMember result.first).term.name.thenMap (observeMember (jMember result.later))) :=
  observe_weaken result.selectedScope (jMember result.later)

end
end NatCubical.Glue.Sections.SignatureNativeIteratedReboundCodeJExample
