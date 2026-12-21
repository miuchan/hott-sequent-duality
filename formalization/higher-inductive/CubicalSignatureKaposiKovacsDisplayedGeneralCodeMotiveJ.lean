import CubicalSignatureKaposiKovacsDisplayedGeneralCodeMotive
import CubicalSignatureKaposiKovacsDisplayedRecursiveIdentity

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedGeneralCodeMotive

open SignatureIdentityCompiler (Context Binder CodeIdentity Arguments MotiveJudgement Expr)
open SignatureSurface (Term LargePathAt MemberAt Synthesized)
open SignatureLexicalTypeClosure (Value)
open SignatureBasedJReplay (KernelResult kernelCheck)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode CodeWitness)
open SignatureKaposiKovacsDisplayedTermIdentity (JRead)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading CoreRead)
open SignatureKaposiKovacsDisplayedInfinitaryCodes (abstractWitness)
open SignatureKaposiKovacsDisplayedDerivedJ (realizedMember_universal)
open SignatureKaposiKovacsDisplayedRecursiveArgument (nativeIdentityArgument)
open SignatureKaposiKovacsDisplayedVaryingJ
  (binder displayedPointed displayedPointedMap relativePointedMap universalPredicates universalBody
   apply_universal_body evaluate_universal_agrees)
open BasedIdentity (PointedFamily)

universe u

noncomputable section

private theorem endpoints_equal {X : Context.{u}} (first next : CodeIdentity X)
    (low : first.first = next.first) (high : first.next = next.next) : first = next := by
  cases first
  cases next
  cases low
  cases high
  rfl

section Kernel

variable {X : Context.{u}} (host : SignatureSurface.Host.{u})
  (start reached : Term X russellUniverse.{u}) (written : CodeIdentity X) (proof : LargePathAt written)

abbrev codePathType : CodeIdentity X := ⟨start.name, reached.name⟩

def retaggedPath (low : written.first = start.name) (high : written.next = reached.name) :
    LargePathAt (codePathType start reached) :=
  endpoints_equal written (codePathType start reached) low high ▸ proof

abbrev codePathArguments (low : written.first = start.name) (high : written.next = reached.name) :=
  let checked := retaggedPath start reached written proof low high
  (codePathType start reached).arguments checked.term.name checked.atParameter

variable (motive : MotiveJudgement (Binder.codes start.name)) (body : Expr motive.code) (method : Expr motive.method)

private def nativeCall (low : SignatureSurface.Host.RealizedConversion written.first start.name)
    (high : SignatureSurface.Host.RealizedConversion written.next reached.name) : KernelResult motive :=
  let checked := retaggedPath start reached written proof low.equal high.equal
  ⟨codePathArguments start reached written proof low.equal high.equal,
    Expr.codeJ (codePathType start reached) motive checked.atParameter body method
      (.named (codePathType start reached).endpoint) checked.term.expr⟩

/-- The code kernel uses both actual host conversions to interpret the
whole argument proof. Its substitution is the retagged full path, not
merely the underlying universe endpoint. -/
theorem kernel_code_arguments
    {low : SignatureSurface.Host.RealizedConversion written.first start.name}
    (lower : host.conversion written.first start.name = some low)
    {high : SignatureSurface.Host.RealizedConversion written.next reached.name}
    (upper : host.conversion written.next reached.name = some high)
    {result : KernelResult motive}
    (found : kernelCheck host (.code start) rfl motive body method (.code reached) (.codePath written proof) = some result) :
    result.arguments = codePathArguments start reached written proof low.equal high.equal := by
  change ((host.conversion written.first start.name).bind fun low =>
    (host.conversion written.next reached.name).bind fun high =>
      some (nativeCall start reached written proof motive body method low high)) = some result at found
  rw [lower, Option.bind_some, upper, Option.bind_some] at found
  exact congrArg KernelResult.arguments (Option.some.inj found).symm

end Kernel


section Arguments

variable {host : Host.{u}} {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total}
  {domainSource endpointSource : RawTerm}
  (domain : CheckedCode host over domainSource)
  (endpoint : CheckedCode host over endpointSource)

/-- A code path read from the actual syntax, together with its full
displayed based substitution over that same checked path. -/
structure PathInput (proofSource : RawTerm) where
  type : CodeIdentity scope.total
  proof : LargePathAt type
  checked : (RawTerm.elaborate host scope proofSource).bind Value.eraseCore = some (.codePath type proof)
  lower : host.identity.converts type.first domain.code.name
  upper : host.identity.converts type.next endpoint.code.name
  displayed : Map P (openedDisplay domain)
  projects : displayed.thenMap (openedErase domain) = over.thenMap
    (codePathArguments domain.code endpoint.code type proof (host.identity.sound lower) (host.identity.sound upper)).identity

private theorem erased_code {source : RawTerm} (code : CheckedCode host over source) :
    (RawTerm.elaborate host scope source).bind Value.eraseCore = some (.code code.code) := by
  obtain ⟨value, found, elaborates⟩ := Option.bind_eq_some_iff.mp code.checked
  refine Option.bind_eq_some_iff.mpr ⟨value, found, ?_⟩
  unfold Host.asCode at elaborates
  cases seen : value.eraseCore with
  | none => simp [seen] at elaborates
  | some named =>
    cases named <;> simp_all

/-- The exact displayed universe reflexivity section forgets to the
ordinary based reflexivity, including the entire constant code line. -/
theorem erase_reflexive :
    (displayedPointed domain).reflexivity.thenMap (openedErase domain) =
      over.thenMap (binder domain).refl := by
  apply Map.equal_of_apply_eq
  intro d entry
  exact (congrArg (relativePointedMap domain).basedMap.apply ((displayedPointedMap domain).refl entry)).trans
    ((relativePointedMap domain).refl entry)

private def nativeRefl : LargePathAt (CodeIdentity.reflexive domain.code.name) :=
  ⟨Term.named (CodeIdentity.refl domain.code.name), fun _ => rfl⟩

private theorem erased_reflexive_proof :
    (RawTerm.elaborate host scope (.codeRefl domainSource)).bind Value.eraseCore =
      some (.codePath (CodeIdentity.reflexive domain.code.name) (nativeRefl domain)) := by
  rw [RawTerm.elaborate]
  simp only [Option.bind_eq_bind, domain.checked, Option.bind_some]
  rfl

/-- Read the written universe reflexivity proof along with the
actual displayed code predicate. -/
def PathInput.reflexive (converts : host.identity.converts domain.code.name domain.code.name) :
    PathInput domain domain (.codeRefl domainSource) := by
  refine ⟨CodeIdentity.reflexive domain.code.name, nativeRefl domain, erased_reflexive_proof domain,
    converts, converts, (displayedPointed domain).reflexivity, ?_⟩
  have simultaneous :
      (codePathArguments domain.code domain.code (CodeIdentity.reflexive domain.code.name) (nativeRefl domain)
        (host.identity.sound converts) (host.identity.sound converts)).identity = (binder domain).refl := by
    apply Map.equal_of_apply_eq
    intro d entry
    exact PointedFamily.Based.equal rfl rfl
  exact (erase_reflexive domain).trans (congrArg over.thenMap simultaneous.symm)

end Arguments


section CodeMotive

variable {host : Host.{u}} {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total}
  {domainSource bodySource methodSource endpointSource proofSource : RawTerm}
  (domain : CheckedCode host over domainSource)
  (body : CheckedCode host (scope := openedScope domain) (openedErase domain) bodySource)
  (method : Reading host over methodSource)

namespace Checked

variable {domain body method} (selected : Checked domain body method)
  (endpoint : CheckedCode host over endpointSource)
  (input : PathInput domain endpoint proofSource)

/-- The code eliminator executes on the original checked endpoint and
path with the exact motive prepared by the ordinary host. -/
structure JCall where
  result : KernelResult selected.native.data
  accepted : kernelCheck host.identity (.code domain.code) rfl selected.native.data
    selected.native.body selected.native.converted (.code endpoint.code) (.codePath input.type input.proof) = some result

namespace JCall

variable {selected endpoint input} (call : JCall selected endpoint input)

def kernel : JRead host scope (.code domain.code) bodySource methodSource endpointSource proofSource :=
  ⟨binder domain, rfl, selected.native, .code endpoint.code, erased_code endpoint, .codePath input.type input.proof,
    input.checked, call.result, call.accepted⟩

def core : CoreRead host scope (.codeJ domainSource bodySource methodSource endpointSource proofSource) :=
  CoreRead.codeJ domain.checked call.kernel

abbrev argument (_ : JCall selected endpoint input) := input.displayed

theorem argument_projects :
    call.argument.thenMap (openedErase domain) = over.thenMap call.result.arguments.identity := by
  obtain ⟨lower, lowerAt⟩ := (host.identity.conversion_exists input.type.first domain.code.name).mpr input.lower
  obtain ⟨upper, upperAt⟩ := (host.identity.conversion_exists input.type.next endpoint.code.name).mpr input.upper
  have selectedEq := kernel_code_arguments host.identity domain.code endpoint.code input.type input.proof selected.native.data
    selected.native.body selected.native.converted lowerAt upperAt call.accepted
  exact input.projects.trans (congrArg (fun argument => over.thenMap argument.identity) selectedEq.symm)

abbrev output := selected.eliminate call.argument
private abbrev jointAt := call.output.thenMap selected.displayed.family.family.projection

theorem output_native :
    (call.output.thenMap selected.displayed.motiveProjection.values.value).thenMap
      (relativeMotiveMap domain selected.native).values.value =
      over.thenMap call.result.expression.compile.code.execute :=
  (selected.eliminate_projects call.argument).trans
    ((congrArg (fun map => map.thenMap (originalMotive domain selected.native).eliminateMap) call.argument_projects).trans
      (congrArg over.thenMap call.result.expression.compile.exactName.symm))

abbrev atResult := call.argument.thenMap (shownCode domain body)

theorem result_code :
    call.atResult.thenMap (universalPredicates.{u}).family.projection = over.thenMap call.core.code :=
  (congrArg call.argument.thenMap body.witness.over).trans
    ((congrArg (fun map => map.thenMap body.code.name) call.argument_projects).trans
      (congrArg (fun name => over.thenMap (call.result.arguments.identity.thenMap name))
        (original_code domain body selected.native).symm))

/-- Recover the body predicate at the full simultaneous substitution.
This predicate may vary with both the endpoint and the proof. -/
def witness : CodeWitness (over.thenMap call.core.code) :=
  abstractWitness _ (universalBody _ call.atResult call.result_code)

private theorem result_predicate :
    call.jointAt.thenMap (endpointPredicate domain body selected.native) = call.atResult :=
  Map.equal_of_apply_eq fun entry =>
    congrArg (shownCode domain body).apply (selected.displayed.totalMotive.eliminate_at (call.argument.apply entry))

private theorem native_read :
    call.jointAt.thenMap (originalMember domain selected.native) = (call.core.domain call.witness).universal := by
  let code := selected.native.data.code
  let decoded := (Russell.decoded.reindexFamilyMap code).value
  have output := congrArg (fun name => name.thenMap decoded) call.output_native
  have evaluates := CoreRead.j_member_evaluates call.kernel
  change call.core.member.term.name.thenMap _ = _ at evaluates
  have member : call.result.expression.compile.code.execute.thenMap decoded =
      call.core.member.term.name.thenMap (Russell.decoded.reindexFamilyMap call.core.code).value :=
    (congrArg (fun name => name.thenMap decoded) evaluates.symm).trans
      (congrArg call.core.member.term.name.thenMap (realizedMember_universal call.result.arguments.identity code))
  exact output.trans ((congrArg over.thenMap member).trans
    (congrArg (fun name => (over.thenMap name).thenMap (Russell.decoded.reindexFamilyMap call.core.code).value)
      (nativeIdentityArgument call.core.type call.core.member).symm))

private theorem display_code :
    call.jointAt.thenMap (predicateCode domain body selected.native) = (call.core.domain call.witness).codeAt := by
  let actual := over.thenMap call.core.code
  let site := call.core.domain call.witness
  let evaluates := apply_universal_body actual call.atResult call.result_code (Map.identityMap P)
    site.universal site.universal_over
  have compares := evaluate_universal_agrees call.result_predicate call.native_read
    (congrArg call.jointAt.thenMap (evaluation_fits domain body selected.native))
    (site.universal_over.trans call.result_code.symm)
  exact compares.trans evaluates.symm

private def resultSection : MemberAt (call.core.domain call.witness).codeAt :=
  call.display_code ▸ SignatureLexical.member call.jointAt (predicateCode domain body selected.native)
    call.output (fun _ => rfl)

/-- Keep the actual raw J derivation and its displayed eliminated
value at an arbitrary checked opened motive. -/
def reading : Reading host over (.codeJ domainSource bodySource methodSource endpointSource proofSource) :=
  call.core.withDisplay call.witness call.resultSection.term.name
    (Map.equal_of_apply_eq fun entry => call.resultSection.atParameter entry)

theorem reading_native : call.reading.lexical = .core (.member call.core.code call.core.member) := rfl

theorem reading_displayed_code :
    call.reading.displayedCode = call.jointAt.thenMap (predicateCode domain body selected.native) := by
  let site := call.core.domain call.witness
  have projects : call.resultSection.term.name.thenMap site.family.projection = Map.identityMap P :=
    Map.equal_of_apply_eq fun entry => call.resultSection.atParameter entry
  exact (congrArg (fun parameter => parameter.thenMap site.codeAt) projects).trans call.display_code.symm

theorem reading_displayed_value :
    call.reading.displayedMember.term.name.thenMap (Russell.decoded.reindexFamilyMap call.reading.displayedCode).value =
      call.output.thenMap (Russell.decoded.reindexFamilyMap (predicateCode domain body selected.native)).value := by
  have selectedValue := member_universe_chart call.reading.parameter call.reading.domain.codeAt call.reading.displayed
    (fun _ => rfl)
  have carried := transported_member_read call.display_code
    (SignatureLexical.member call.jointAt (predicateCode domain body selected.native) call.output (fun _ => rfl))
  exact selectedValue.trans (carried.trans
    (member_universe_chart call.jointAt (predicateCode domain body selected.native) call.output (fun _ => rfl)))

end JCall

/-- Execute the native code kernel at the independently checked inputs. -/
def readJCall : Option (JCall selected endpoint input) :=
  (kernelCheck host.identity (.code domain.code) rfl selected.native.data selected.native.body selected.native.converted
    (.code endpoint.code) (.codePath input.type input.proof)).attach.map
      fun result => ⟨result.val, result.property⟩

def readJ : Option (Reading host over (.codeJ domainSource bodySource methodSource endpointSource proofSource)) :=
  (selected.readJCall endpoint input).map JCall.reading

/-- A path input certifies the original two code conversions, so the
ordinary kernel and the full displayed elimination both succeed. -/
theorem read_j_accepts : (selected.readJ endpoint input).isSome := by
  obtain ⟨lower, lowerAt⟩ := (host.identity.conversion_exists input.type.first domain.code.name).mpr input.lower
  obtain ⟨upper, upperAt⟩ := (host.identity.conversion_exists input.type.next endpoint.code.name).mpr input.upper
  simp only [readJ, readJCall, Option.isSome_map, Option.isSome_attach]
  change ((host.identity.conversion input.type.first domain.code.name).bind fun low =>
    (host.identity.conversion input.type.next endpoint.code.name).bind fun high => some (nativeCall domain.code
      endpoint.code input.type input.proof selected.native.data selected.native.body selected.native.converted low high)).isSome
  rw [lowerAt, Option.bind_some, upperAt, Option.bind_some]
  rfl

theorem read_reflexive_j (converts : host.identity.converts domain.code.name domain.code.name) :
    (selected.readJ domain (PathInput.reflexive domain converts)).isSome :=
  selected.read_j_accepts domain (PathInput.reflexive domain converts)

end Checked

variable (endpoint : CheckedCode host over endpointSource) (input : PathInput domain endpoint proofSource)

/-- Read a code J at an arbitrary checked body's displayed motive and
the supplied native and displayed universe path. -/
def readJ : Option (Reading host over (.codeJ domainSource bodySource methodSource endpointSource proofSource)) :=
  (check domain body method).bind fun selected => selected.readJ endpoint input

theorem read_j_replays (selected : Checked domain body method) :
    readJ domain body method endpoint input = selected.readJ endpoint input := by
  unfold readJ
  rw [selected.replay, Option.bind_some]

theorem read_reflexive_j_accepts (selected : Checked domain body method)
    (converts : host.identity.converts domain.code.name domain.code.name) :
    (readJ domain body method domain (PathInput.reflexive domain converts)).isSome := by
  rw [read_j_replays domain body method domain (PathInput.reflexive domain converts) selected]
  exact selected.read_reflexive_j converts

theorem read_j_checks {value : Reading host over (.codeJ domainSource bodySource methodSource endpointSource proofSource)}
    (_found : readJ domain body method endpoint input = some value) :
    RawTerm.elaborate host scope (.codeJ domainSource bodySource methodSource endpointSource proofSource) = some value.lexical :=
  value.checked

end CodeMotive

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedGeneralCodeMotive
