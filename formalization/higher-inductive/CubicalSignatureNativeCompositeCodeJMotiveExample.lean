import CubicalSignatureNativeCompositeCodeJMotive
import CubicalSignatureNativeCodeJSpineEndpointExample
import CubicalSignatureNativePositiveOpeningTransport

namespace NatCubical.Glue.Sections.SignatureNativeCompositeCodeJMotiveExample

open SignatureIdentityCompiler (Binder CodeIdentity)
open SignatureSurface (Term MemberAt)
open SignatureSurface.Binding (memberMeaning)
open SignatureExternalProducts (Product)
open SignatureKaposiKovacsSyntax (Scope RawTerm)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsDisplayedLocalCodes (ScopeWeakening)
open SignatureKaposiKovacsScopedVariableReplay (Renaming code_iff_erase)
open SignatureKaposiKovacsRawRenaming (term term_id)
open SignatureKaposiKovacsExternalParameterReplay (ScopeChange)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads rechecks)
open SignatureKaposiKovacsDisplayedTermIdentity (BasedRead codeBeta_replay)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureNativeExpandedIntervalProofContinuation (weakeningRenaming)
open SignatureNativeInstalledUniverseSpines (Operand)
open SignatureKaposiKovacsDisplayedComputedPositiveCodeExample
  (host units chosenMethod operandSource operandMethodCode operand_reads operand_code)
open SignatureNativeComputedOperandSpineExample (scope retainedProducer actualOperand literalOuter literal_replays operand_exact)
open SignatureKaposiKovacsOrderedOperandReplay (selected_code)
open SignatureNativeCompositeCodeJMotive (Trace)
open SignatureNativeMixedRecipeCompiler.Positive (scopeChange)
open SignatureBasedSourceReindex (binderOf refl_square)
open SignatureNativePrefixCodeJSource (Elimination readCodeJ)
open SignatureNativePrefixCodeJOperandReplay (PathRead readOnProof_available readOnProof_eq_readCodeJ)

noncomputable section

private structure PairRead (here : Scope.{0}) (source member : RawTerm) where
  code : Term here.total russellUniverse.{0}
  codeAt : RawTerm.code host here source = some code
  memberCode : Map here.total russellUniverse.{0}
  value : MemberAt memberCode
  memberAt : (RawTerm.elaborate host here member).bind Value.eraseCore = some (.member memberCode value)
  same : memberCode = code.name

variable (converts : ConversionReplay host.identity host.identity) (external : Kernel host host (fun {_ _} _ => True))
  (applications : ApplicationReads host host (fun {_ _} _ => True))

include converts external applications in
private theorem transport {here next : Scope.{0}} {source member : RawTerm} (prior : PairRead here source member)
    (move : ScopeChange here next) :
    Nonempty (PairRead next (term move.rename.index source) (term move.rename.index member)) := by
  obtain ⟨code, checked, name⟩ := (rechecks converts external applications source move True.intro).code _ prior.codeAt
  obtain ⟨_, valueAt, chart⟩ := (rechecks converts external applications member move True.intro).core _ prior.memberAt
  cases chart with
  | member reads =>
    exact ⟨⟨code, checked, _, _, valueAt,
      reads.code_exact.trans ((congrArg move.rename.change.thenMap prior.same).trans name.symm)⟩⟩

private theorem PairRead.convert {here : Scope.{0}} {source member : RawTerm} (prior : PairRead here source member) :
    ∃ selected, (RawTerm.elaborate host here member).bind (host.atMember prior.code) = some selected := by
  obtain ⟨selected, converted⟩ := (host.identity.member_exists (expected := prior.code.name) prior.value).mpr prior.same
  obtain ⟨inferred, atRaw, erased⟩ := Option.bind_eq_some_iff.mp prior.memberAt
  refine ⟨selected, Option.bind_eq_some_iff.mpr ⟨inferred, atRaw, ?_⟩⟩
  unfold SignatureKaposiKovacsSyntax.Host.atMember
  rw [erased]
  exact converted

private def motiveMove (start : Term scope.total russellUniverse.{0}) : ScopeChange scope (scope.underMotive (.codes start.name)) :=
  ⟨Map.identityMap _, weakeningRenaming (ScopeWeakening.motive scope (.codes start.name)), rfl⟩

private def externalMove (here : Scope.{0}) (domain : Fibrant.{1,0} here.base) : ScopeChange here (here.underExternal domain) :=
  ⟨domain.family.projection, weakeningRenaming (ScopeWeakening.external here domain),
    Map.equal_of_apply_eq fun point => (domain.family.reindexFamilyMap here.parameters).over point⟩

private def operands : List Operand := [.positive (term (· + 2) operandSource), .external 4, .positive (.variable 8)]

def motive : RawTerm := SignatureNativeCompositeCodeJMotive.written 7 9 operands
  (term (· + 2) operandSource) (term (· + 2) operandSource)

include converts external applications in
/-- The retained mixed producer and literal J member are checked under
    the actual endpoint/proof binders and the actual external Π binder. -/
theorem motive_checks : ∃ (start : Term scope.total russellUniverse.{0})
    (body : Term (scope.underMotive (.codes start.name)).total russellUniverse.{0}),
    RawTerm.code host scope literalOuter = some start ∧
      RawTerm.code host (scope.underMotive (.codes start.name)) motive = some body := by
  obtain ⟨start, atStart, provenance⟩ := literal_replays
  have name : start.name = operandMethodCode := (selected_code provenance).symm.trans operand_exact
  have memberAt : (RawTerm.elaborate host scope operandSource).bind Value.eraseCore =
      some (.member actualOperand.code actualOperand.member) := by
    rw [operand_reads chosenMethod retainedProducer, Option.bind_some]
    rfl
  let initial : PairRead scope literalOuter operandSource :=
    ⟨start, atStart, _, actualOperand.member, memberAt, (operand_code chosenMethod retainedProducer).trans name.symm⟩
  let current := scope.underMotive (.codes start.name)
  obtain ⟨atMotive⟩ := transport converts external applications initial (motiveMove start)
  let domain := units current.base
  have selected : host.external.type current.base 7 = some domain := rfl
  have opened := transport converts external applications atMotive (externalMove current domain)
  change Nonempty (PairRead (current.underExternal domain) (term id (term (· + 2) literalOuter))
    (term id (term (· + 2) operandSource))) at opened
  simp only [term_id] at opened
  obtain ⟨opened⟩ := opened
  obtain ⟨member, atMember⟩ := opened.convert
  let output := Product.form ⟨domain.reindex current.parameters, Term.named (memberMeaning member member).code⟩
  let trace : Trace host current 7 9 operands (term (· + 2) operandSource) (term (· + 2) operandSource) output :=
    ⟨domain, selected, opened.code, opened.codeAt, member, member, atMember, atMember, rfl⟩
  exact ⟨start, output, atStart, trace.replays⟩

def shiftedStart : RawTerm := term (· + 1) literalOuter

def shiftedMotive : RawTerm := term (Renaming.underIndex (· + 1)) motive

def written : RawTerm := .codeJ shiftedStart shiftedMotive (.variable 0) shiftedStart (.codeRefl shiftedStart)

theorem shifted_shape : shiftedMotive = SignatureNativeCompositeCodeJMotive.written 7 10
    [.positive (term (· + 3) operandSource), .external 4, .positive (.variable 9)]
    (term (· + 3) operandSource) (term (· + 3) operandSource) := rfl

private def methodCode (start : Term scope.total russellUniverse.{0})
    (body : Term (scope.underMotive (.codes start.name)).total russellUniverse.{0}) : Term scope.total russellUniverse.{0} :=
  Term.named ((Binder.codes start.name).refl.thenMap body.name)

abbrev methodScope (start : Term scope.total russellUniverse.{0})
    (body : Term (scope.underMotive (.codes start.name)).total russellUniverse.{0}) : Scope.{0} :=
  scope.decoded (methodCode start body)

private theorem retagMotive {current : Scope.{0}} {prior later : Binder current.total} (same : prior = later)
    {body : Term prior.scope russellUniverse.{0}} {target : Map current.total russellUniverse.{0}}
    (checked : RawTerm.code host (current.underMotive prior) shiftedMotive = some body)
    (name : prior.refl.thenMap body.name = target) :
    ∃ shifted : Term later.scope russellUniverse.{0},
      RawTerm.code host (current.underMotive later) shiftedMotive = some shifted ∧
      later.refl.thenMap shifted.name = target := by
  cases same
  exact ⟨body, checked, name⟩

private def reflexiveProof {current : Scope.{0}} {code : Term current.total russellUniverse.{0}}
    (checked : RawTerm.code host current shiftedStart = some code) : PathRead host current (.codeRefl shiftedStart) where
  type := CodeIdentity.reflexive code.name
  path := ⟨Term.named (CodeIdentity.refl code.name), fun _ => rfl⟩
  checked := by
    change ((RawTerm.code host current shiftedStart).bind fun start =>
      (SignatureSurface.Binding.reflectReflexivity (.code start)).map Value.core).bind Value.eraseCore = _
    rw [checked, Option.bind_some]
    rfl

include converts external applications in
private theorem after_method (start : Term scope.total russellUniverse.{0})
    (body : Term (scope.underMotive (.codes start.name)).total russellUniverse.{0})
    (atStart : RawTerm.code host scope literalOuter = some start)
    (atMotive : RawTerm.code host (scope.underMotive (.codes start.name)) motive = some body) :
    ∃ found : Elimination host (methodScope start body) shiftedStart shiftedMotive (.variable 0) shiftedStart
      (.codeRefl shiftedStart),
      readCodeJ host (methodScope start body) shiftedStart shiftedMotive (.variable 0) shiftedStart
        (.codeRefl shiftedStart) = some found := by
  let current := methodScope start body
  let prior := Binder.codes start.name
  let lift := scopeChange scope (methodCode start body)
  let opening := lift.underMotive prior
  obtain ⟨next, atNext, name⟩ := (rechecks converts external applications literalOuter lift True.intro).code _ atStart
  obtain ⟨newBody, bodyAt, bodyName⟩ := (rechecks converts external applications motive opening True.intro).code _ atMotive
  let carried := binderOf lift.rename.change prior
  have same : carried = Binder.codes next.name := (congrArg Binder.codes name).symm
  let projection := (Russell.decodeFibrant (methodCode start body).name).family.projection
  let methodName := projection.thenMap (methodCode start body).name
  have reads : carried.refl.thenMap newBody.name = methodName :=
    (congrArg carried.refl.thenMap bodyName).trans
      (congrArg (fun map => map.thenMap body.name) (refl_square lift.rename.change prior))
  obtain ⟨moved, atMoved, expected⟩ := retagMotive same bodyAt reads
  let method : MemberAt methodName := SignatureLexical.member projection (methodCode start body).name (Map.identityMap _) (fun _ => rfl)
  have methodAt : (RawTerm.elaborate host current (.variable 0)).bind Value.eraseCore = some (.member methodName method) := rfl
  have compatible : host.identity.converts methodName ((Binder.codes next.name).refl.thenMap moved.name) := expected.symm
  obtain ⟨⟨data, bodyRead, converted⟩, selected⟩ := (SignatureSurface.Binding.motive_succeeds host.identity
    (Binder.codes next.name) moved (.member methodName method)).mpr compatible
  let based : BasedRead host current (Binder.codes next.name) shiftedMotive (.variable 0) :=
    ⟨moved, atMoved, _, methodAt, data, bodyRead, converted, selected⟩
  have available := readOnProof_available (reflexiveProof atNext) atNext (code_iff_erase.mp atNext) based rfl rfl
  rw [readOnProof_eq_readCodeJ] at available
  exact Option.isSome_iff_exists.mp available

include converts external applications in
/-- Bind the actual reflexivity method type and check the full later J
    with the original elaborator in that decoded scope. -/
theorem checks : ∃ (start : Term scope.total russellUniverse.{0})
    (body : Term (scope.underMotive (.codes start.name)).total russellUniverse.{0})
    (found : Elimination host (methodScope start body) shiftedStart shiftedMotive (.variable 0) shiftedStart (.codeRefl shiftedStart)),
    RawTerm.code host scope literalOuter = some start ∧
      RawTerm.code host (scope.underMotive (.codes start.name)) motive = some body ∧
      readCodeJ host (methodScope start body) shiftedStart shiftedMotive (.variable 0) shiftedStart
        (.codeRefl shiftedStart) = some found ∧
      RawTerm.elaborate host (methodScope start body) written = some found.output := by
  obtain ⟨start, body, atStart, atMotive⟩ := motive_checks converts external applications
  obtain ⟨found, selected⟩ := after_method converts external applications start body atStart atMotive
  exact ⟨start, body, found, atStart, atMotive, selected, found.checks⟩

theorem kernel_method {start : Term scope.total russellUniverse.{0}}
    {body : Term (scope.underMotive (.codes start.name)).total russellUniverse.{0}}
    (found : Elimination host (methodScope start body) shiftedStart shiftedMotive (.variable 0) shiftedStart
      (.codeRefl shiftedStart)) :
    found.fixed.premises.method = SignatureLargeFormations.genericArgument (methodCode start body) :=
  Option.some.inj (found.fixed.premises.methodAt.symm.trans rfl)

def writtenBeta : RawTerm := .codeBeta shiftedStart shiftedMotive (.variable 0)

/-- The same checked composite motive and method also prepare its original β proof. -/
theorem beta_checks {start : Term scope.total russellUniverse.{0}}
    {body : Term (scope.underMotive (.codes start.name)).total russellUniverse.{0}}
    (found : Elimination host (methodScope start body) shiftedStart shiftedMotive (.variable 0) shiftedStart
      (.codeRefl shiftedStart)) :
    RawTerm.elaborate host (methodScope start body) writtenBeta =
      some (.core (SignatureSurface.Binding.beta found.fixed.premises.data found.fixed.premises.body
        found.fixed.premises.converted)) :=
  codeBeta_replay found.startAt found.fixed.premises

include converts external applications in
theorem beta_available : ∃ (start : Term scope.total russellUniverse.{0})
    (body : Term (scope.underMotive (.codes start.name)).total russellUniverse.{0})
    (output : Value (methodScope start body).total),
    RawTerm.elaborate host (methodScope start body) writtenBeta = some output := by
  obtain ⟨start, body, found, _, _, _, _⟩ := checks converts external applications
  exact ⟨start, body, _, beta_checks found⟩

end
end NatCubical.Glue.Sections.SignatureNativeCompositeCodeJMotiveExample
