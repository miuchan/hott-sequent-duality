import CubicalSignatureKaposiKovacsDisplayedScopedEvaluation

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedCodeJCompleteness

open SignatureIdentityCompiler (Context)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open SignatureKaposiKovacsDisplayedTermIdentity (BasedRead)
open SignatureKaposiKovacsDisplayedGeneralCodeMotive
  (openedScope openedErase Checked PathInput check methodCode shownCode method_code_evaluates erase_reflexive
    readJ read_j_replays readBeta read_beta_replays)
open SignatureKaposiKovacsDisplayedVaryingJ
  (binder displayedPointed universalPredicates promotedPoint evaluateUniversal)
open SignatureKaposiKovacsDisplayedCodePathField (DeclaredPath)
open SignatureKaposiKovacsDisplayedCodeMotiveScope (readReflexivePath read_reflexive_path_replays)
open SignatureKaposiKovacsDisplayedScopedEvaluation
  (Reader readCode readMember readCodePath readMember_codeJ_succ readMember_codeBeta_succ)
open SignatureKaposiKovacsDisplayedRecursiveAtoms (Readback readCodeBeta)
open SignatureKaposiKovacsDisplayedExternal (retain)
open SignatureKaposiKovacsDisplayedInfinitaryCodes (compile)

universe u

noncomputable section

variable {host : Host.{u}} {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total}
  {start motive method endpoint proof : RawTerm}
  (domain : CheckedCode host over start)
  (body : CheckedCode host (scope := openedScope domain) (openedErase domain) motive)
  (actualMethod : Reading host over method)

abbrev expectedNative := (binder domain).refl.thenMap body.code.name

abbrev MethodConversion := host.identity.converts actualMethod.ordinaryCode (expectedNative domain body)

private def reflexivePredicate : Map P (universalPredicates.{u}).family.total :=
  (displayedPointed domain).reflexivity.thenMap (shownCode domain body)

private theorem method_projection : actualMethod.universal.thenMap Russell.decoded.projection =
    over.thenMap actualMethod.ordinaryCode :=
  (congrArg (fun map => map.thenMap Russell.decoded.projection) actualMethod.universal_reads).trans
    (Map.equal_of_apply_eq fun point => congrArg actualMethod.code.name.apply (actualMethod.atChange (over.apply point)))

private theorem predicate_projection :
    (reflexivePredicate domain body).thenMap (universalPredicates.{u}).family.projection =
      over.thenMap (expectedNative domain body) :=
  (congrArg (displayedPointed domain).reflexivity.thenMap body.witness.over).trans
    (congrArg (fun map => map.thenMap body.code.name) (erase_reflexive domain))

private theorem method_fits (admitted : MethodConversion domain body actualMethod) :
    actualMethod.universal.thenMap Russell.decoded.projection =
      (reflexivePredicate domain body).thenMap (universalPredicates.{u}).family.projection :=
  (method_projection actualMethod).trans ((congrArg over.thenMap (host.identity.sound admitted)).trans
    (predicate_projection domain body).symm)

/-- Compute the required displayed method directly from the independently read motive,
    the actual reflexivity substitution and the original method's universal member. -/
def expectedDisplayed (admitted : MethodConversion domain body actualMethod) : Map P russellUniverse.{u} :=
  evaluateUniversal (reflexivePredicate domain body) actualMethod.universal (method_fits domain body actualMethod admitted)

private theorem method_prepares (admitted : MethodConversion domain body actualMethod) :
    ∃ selected, SignatureSurface.Binding.motive host.identity (binder domain) body.code
      (.member actualMethod.ordinaryCode actualMethod.ordinaryMember) = some selected :=
  (SignatureSurface.Binding.motive_succeeds host.identity (binder domain) body.code
    (.member actualMethod.ordinaryCode actualMethod.ordinaryMember)).mpr admitted

/-- The native method preparation is built from the proper child reads, without
    assuming that an eliminator, a beta or a displayed method check has succeeded. -/
def nativeMethod (admitted : MethodConversion domain body actualMethod) : BasedRead host scope (binder domain) motive method :=
  let selected := Classical.choose (method_prepares domain body actualMethod admitted)
  ⟨body.code, body.checked, .member actualMethod.ordinaryCode actualMethod.ordinaryMember,
    Option.bind_eq_some_iff.mpr ⟨actualMethod.lexical, actualMethod.checked, actualMethod.erases⟩,
    selected.1, selected.2.1, selected.2.2, Classical.choose_spec (method_prepares domain body actualMethod admitted)⟩

theorem expected_code (admitted : MethodConversion domain body actualMethod) :
    methodCode domain body (nativeMethod domain body actualMethod admitted) = expectedDisplayed domain body actualMethod admitted :=
  method_code_evaluates domain body actualMethod (nativeMethod domain body actualMethod admitted)

def selectedMethod (admitted : MethodConversion domain body actualMethod)
    (compatible : actualMethod.displayedCode = expectedDisplayed domain body actualMethod admitted) :
    Checked domain body actualMethod :=
  ⟨nativeMethod domain body actualMethod admitted, compatible.trans (expected_code domain body actualMethod admitted).symm⟩

structure MethodCompatibility : Prop where
  admitted : MethodConversion domain body actualMethod
  displayed : actualMethod.displayedCode = expectedDisplayed domain body actualMethod admitted

theorem check_method_iff : (check domain body actualMethod).isSome ↔ MethodCompatibility domain body actualMethod := by
  constructor
  · intro accepted
    obtain ⟨selected, _⟩ := Option.isSome_iff_exists.mp accepted
    have typed := (SignatureSurface.Binding.motive_succeeds host.identity (binder domain) selected.native.code
      selected.native.method).mp ⟨_, selected.native.prepared⟩
    have sameCode := Option.some.inj (selected.native.codeAt.symm.trans body.checked)
    have methodRead := Option.bind_eq_some_iff.mpr ⟨actualMethod.lexical, actualMethod.checked, actualMethod.erases⟩
    have sameMethod := Option.some.inj (selected.native.methodAt.symm.trans methodRead)
    rw [sameCode, sameMethod] at typed
    exact ⟨typed, selected.compatible.trans (method_code_evaluates domain body actualMethod selected.native)⟩
  · intro ready
    exact Option.isSome_of_eq_some (selectedMethod domain body actualMethod ready.admitted ready.displayed).replay

variable (reached : CheckedCode host over endpoint) (path : DeclaredPath (host := host) (over := over) proof)

structure PathCompatibility : Prop where
  lower : host.identity.converts path.native.codeIdentity.first domain.code.name
  upper : host.identity.converts path.native.codeIdentity.next reached.code.name
  sameLower : path.face false = promotedPoint domain
  sameUpper : path.face true = promotedPoint reached

theorem path_checks_iff : (path.checkInput domain reached).isSome ↔ PathCompatibility domain reached path := by
  classical
  constructor
  · unfold DeclaredPath.checkInput
    split
    next lower =>
      split
      next upper =>
        split
        next sameLower =>
          split
          next sameUpper => exact fun _ => ⟨lower, upper, sameLower, sameUpper⟩
          next => simp
        next => simp
      next => simp
    next => simp
  · intro ready
    rw [path.checkInput_replays domain reached ready.lower ready.upper ready.sameLower ready.sameUpper]
    rfl

theorem selected_j_iff (input : PathInput domain reached proof) :
    (readJ domain body actualMethod reached input).isSome ↔ MethodCompatibility domain body actualMethod := by
  constructor
  · intro accepted
    obtain ⟨value, found⟩ := Option.isSome_iff_exists.mp accepted
    obtain ⟨_, chosen, _⟩ := Option.bind_eq_some_iff.mp found
    exact (check_method_iff domain body actualMethod).mp (Option.isSome_of_eq_some chosen)
  · intro ready
    let selected := selectedMethod domain body actualMethod ready.admitted ready.displayed
    rw [read_j_replays domain body actualMethod reached input selected]
    exact selected.read_j_accepts reached input

variable (reader : Reader host over) (depth : Nat)

private theorem production_option
    (startRead : readCode (depth+1) reader start = some domain)
    (methodRead : readMember (depth+1) reader method = some actualMethod)
    (endpointRead : readCode (depth+1) reader endpoint = some reached)
    (bodyRead : readCode depth (reader.openCode domain) motive = some body)
    (pathRead : readCodePath (depth+1) reader proof = some path)
    (atomicMiss : readReflexivePath domain reached proof = none)
    (noCode : reader.codes (.codeJ start motive method endpoint proof) = none)
    (noMember : reader.members (.codeJ start motive method endpoint proof) = none) :
    readMember (depth+1) reader (.codeJ start motive method endpoint proof) =
      (path.checkInput domain reached).bind (readJ domain body actualMethod reached) := by
  unfold readCode SignatureKaposiKovacsDisplayedScopedEvaluation.evaluate at startRead endpointRead
  unfold readMember SignatureKaposiKovacsDisplayedScopedEvaluation.evaluate at methodRead ⊢
  simp only [SignatureKaposiKovacsDisplayedRecursiveAtoms.evaluateWith, Option.bind_eq_bind, startRead,
    Option.bind_some, methodRead, endpointRead, Option.pure_def]
  change (((((readCode depth (reader.openCode domain) motive).bind fun chosen =>
    ((readReflexivePath domain reached proof).orElse (fun _ =>
      (readCodePath (depth+1) reader proof).bind (fun actual => actual.checkInput domain reached))).bind
      (readJ domain chosen actualMethod reached)).bind (fun value => some (Readback.member value))).orElse
        (fun _ => ((reader.codes (.codeJ start motive method endpoint proof)).map Readback.code).orElse
          (fun _ => (reader.members (.codeJ start motive method endpoint proof)).map Readback.member))).bind Readback.asMember) = _
  rw [bodyRead, Option.bind_some, atomicMiss, Option.orElse_none, pathRead, Option.bind_some, noCode, noMember]
  cases (path.checkInput domain reached).bind (readJ domain body actualMethod reached) <;> rfl

/-- With the genuine structural branch selected, both failure and success are
    determined by its explicit local compatibility conditions. Stored results remain separate. -/
theorem production_accepts_iff
    (startRead : readCode (depth+1) reader start = some domain)
    (methodRead : readMember (depth+1) reader method = some actualMethod)
    (endpointRead : readCode (depth+1) reader endpoint = some reached)
    (bodyRead : readCode depth (reader.openCode domain) motive = some body)
    (pathRead : readCodePath (depth+1) reader proof = some path)
    (atomicMiss : readReflexivePath domain reached proof = none)
    (noCode : reader.codes (.codeJ start motive method endpoint proof) = none)
    (noMember : reader.members (.codeJ start motive method endpoint proof) = none) :
    (readMember (depth+1) reader (.codeJ start motive method endpoint proof)).isSome ↔
      MethodCompatibility domain body actualMethod ∧ PathCompatibility domain reached path := by
  rw [production_option domain body actualMethod reached path reader depth startRead methodRead endpointRead bodyRead
    pathRead atomicMiss noCode noMember]
  constructor
  · intro accepted
    obtain ⟨value, selected⟩ := Option.isSome_iff_exists.mp accepted
    obtain ⟨input, inputAt, resultAt⟩ := Option.bind_eq_some_iff.mp selected
    exact ⟨(selected_j_iff domain body actualMethod reached input).mp (Option.isSome_of_eq_some resultAt),
      (path_checks_iff domain reached path).mp (Option.isSome_of_eq_some inputAt)⟩
  · rintro ⟨methodReady, pathReady⟩
    obtain ⟨input, inputAt⟩ := Option.isSome_iff_exists.mp ((path_checks_iff domain reached path).mpr pathReady)
    rw [inputAt, Option.bind_some]
    exact (selected_j_iff domain body actualMethod reached input).mpr methodReady

/-- Either proof producer reaches the same unannotated syntax rule once the actual
    path choice and both independent method checks are known. -/
theorem codeJ_at_selected_path (target : CheckedCode host over endpoint) (input : PathInput domain target proof)
    (startRead : readCode (depth+1) reader start = some domain)
    (methodRead : readMember (depth+1) reader method = some actualMethod)
    (endpointRead : readCode (depth+1) reader endpoint = some target)
    (bodyRead : readCode depth (reader.openCode domain) motive = some body)
    (pathSelected : (readReflexivePath domain target proof).orElse (fun _ =>
      (readCodePath (depth+1) reader proof).bind (fun actual => actual.checkInput domain target)) = some input)
    (ready : MethodCompatibility domain body actualMethod) :
    ∃ value, readMember (depth+1) reader (.codeJ start motive method endpoint proof) = some value ∧
      RawTerm.elaborate host scope (.codeJ start motive method endpoint proof) = some value.lexical := by
  obtain ⟨value, computed⟩ := Option.isSome_iff_exists.mp ((selected_j_iff domain body actualMethod target input).mpr ready)
  exact ⟨value, readMember_codeJ_succ reader depth startRead methodRead endpointRead bodyRead pathSelected computed, value.checked⟩

/-- Complete the original unannotated code elimination from independent proper children
    and the two native conversions and displayed predicate checks on the selected path. -/
theorem codeJ_complete
    (startRead : readCode (depth+1) reader start = some domain)
    (methodRead : readMember (depth+1) reader method = some actualMethod)
    (endpointRead : readCode (depth+1) reader endpoint = some reached)
    (bodyRead : readCode depth (reader.openCode domain) motive = some body)
    (pathRead : readCodePath (depth+1) reader proof = some path)
    (atomicMiss : readReflexivePath domain reached proof = none)
    (admitted : MethodConversion domain body actualMethod)
    (compatible : actualMethod.displayedCode = expectedDisplayed domain body actualMethod admitted)
    (pathReady : PathCompatibility domain reached path) :
    ∃ value, readMember (depth+1) reader (.codeJ start motive method endpoint proof) = some value ∧
      RawTerm.elaborate host scope (.codeJ start motive method endpoint proof) = some value.lexical := by
  let input := path.toInput domain reached pathReady.lower pathReady.upper pathReady.sameLower
  have pathSelected : (readReflexivePath domain reached proof).orElse (fun _ =>
      (readCodePath (depth+1) reader proof).bind (fun actual => actual.checkInput domain reached)) = some input := by
    rw [atomicMiss, Option.orElse_none, pathRead, Option.bind_some]
    exact path.checkInput_replays domain reached pathReady.lower pathReady.upper pathReady.sameLower pathReady.sameUpper
  exact codeJ_at_selected_path domain body actualMethod reader depth reached input
    startRead methodRead endpointRead bodyRead pathSelected ⟨admitted, compatible⟩

/-- The atomic reflexive route selects its actual constant code line and
    can use any independently checked opened motive. -/
theorem codeJ_reflexive_complete
    (startRead : readCode (depth+1) reader start = some domain)
    (methodRead : readMember (depth+1) reader method = some actualMethod)
    (bodyRead : readCode depth (reader.openCode domain) motive = some body)
    (reflexive : host.identity.converts domain.code.name domain.code.name)
    (ready : MethodCompatibility domain body actualMethod) :
    ∃ value, readMember (depth+1) reader (.codeJ start motive method start (.codeRefl start)) = some value ∧
      RawTerm.elaborate host scope (.codeJ start motive method start (.codeRefl start)) = some value.lexical := by
  apply codeJ_at_selected_path domain body actualMethod reader depth domain (PathInput.reflexive domain reflexive)
    startRead methodRead startRead bodyRead _ ready
  rw [read_reflexive_path_replays domain reflexive, Option.orElse_some]

/-- At a syntax where the specialized beta reader declines, the same local
    completeness conditions give the checked propositional beta witness. -/
theorem codeBeta_complete
    (startRead : readCode (depth+1) reader start = some domain)
    (methodRead : readMember (depth+1) reader method = some actualMethod)
    (bodyRead : readCode depth (reader.openCode domain) motive = some body)
    (builtinMiss : readCodeBeta domain actualMethod motive = none)
    (ready : MethodCompatibility domain body actualMethod) :
    ∃ value, readMember (depth+1) reader (.codeBeta start motive method) = some value ∧
      RawTerm.elaborate host scope (.codeBeta start motive method) = some value.lexical := by
  let selected := selectedMethod domain body actualMethod ready.admitted ready.displayed
  exact ⟨selected.beta, readMember_codeBeta_succ reader depth startRead methodRead bodyRead builtinMiss
    (read_beta_replays domain body actualMethod selected), selected.beta.checked⟩

section InfinitaryMotive

variable {token : Nat} {motiveBody : RawTerm} {A : Fibrant.{u+1,u} (openedScope domain).base}
  (external : host.external.type (openedScope domain).base token = some A)
  {selected : CheckedCode host (scope := (openedScope domain).underExternal A)
    (retain (openedScope domain) A (openedErase domain)).value motiveBody}

/-- A small external product can be formed inside the genuinely opened code-J motive.
    The actual external body read is one more proper recursive read. -/
theorem codeJ_complete_infinitary_motive (actual : Reading host over method)
    (startRead : readCode (depth+2) reader start = some domain)
    (methodRead : readMember (depth+2) reader method = some actual)
    (endpointRead : readCode (depth+2) reader endpoint = some reached)
    (bodyRead : readCode depth ((reader.openCode domain).openExternal A) motiveBody = some selected)
    (pathRead : readCodePath (depth+2) reader proof = some path)
    (atomicMiss : readReflexivePath domain reached proof = none)
    (ready : MethodCompatibility domain (compile (openedErase domain) external selected) actual)
    (pathReady : PathCompatibility domain reached path) :
    ∃ value, readMember (depth+2) reader (.codeJ start (.infinitaryProduct token motiveBody) method endpoint proof) = some value ∧
      RawTerm.elaborate host scope (.codeJ start (.infinitaryProduct token motiveBody) method endpoint proof) = some value.lexical :=
  codeJ_complete domain (compile (openedErase domain) external selected) actual reached path reader (depth+1)
    startRead methodRead endpointRead
    (SignatureKaposiKovacsDisplayedScopedEvaluation.readCode_infinitaryProduct_succ (reader.openCode domain) depth external bodyRead)
    pathRead atomicMiss ready.admitted ready.displayed pathReady

end InfinitaryMotive

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedCodeJCompleteness
