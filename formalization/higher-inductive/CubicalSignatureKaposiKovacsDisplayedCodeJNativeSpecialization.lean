import CubicalSignatureKaposiKovacsDisplayedOpenedCodeJExample

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedCodeJNativeSpecialization

open SignatureIdentityCompiler (Context Binder MotiveJudgement Arguments)
open SignatureBasedJReplay (KernelResult)
open BasedIdentity (PointedFamily PointedMap MotiveMap)
open SignatureSurface (Term MemberAt)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open SignatureKaposiKovacsDisplayedTermIdentity (BasedRead)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsDisplayedDerivedJ (realizedMember_universal)
open BoundSides (CubeSub)

universe u

noncomputable section

abbrev universeRead {Γ : Context.{u}} (name : Map Γ russellUniverse.{u}) :=
  (Russell.decoded.reindexFamilyMap name).value

/-- A code frame map preserves the actual universe cube and changes only its parameter. -/
def codePointedMap {Γ Δ : Context.{u}} (change : Map Δ Γ)
    (old : Map Γ russellUniverse.{u}) (next : Map Δ russellUniverse.{u})
    (names : change.thenMap old = next) :
    PointedMap (Binder.codes next).pointed (Binder.codes old).pointed change where
  values := ⟨⟨fun value => ⟨change.apply value.1, value.2⟩,
    fun value sub => Sigma.ext (change.natural value.1 sub) (heq_of_eq rfl)⟩, fun _ => rfl⟩
  point entry := Sigma.ext rfl (heq_of_eq (congrArg (fun map => map.apply entry) names).symm)

private theorem reindex_preserves {X Y : Context.{u}} (change : Map Y X)
    (old : Fibrant.{u+1,u} X) (next : Fibrant.{u+1,u} Y) (same : old.reindex change = next) :
    (old.family.realizedMap change (congrArg Fibrant.family same)).Preserves next.kan old.kan := by
  cases same
  exact (old.family.reindexLift change).liftKan_preserves old.kan

section Comparison

variable {Γ Δ : Context.{u}} {before : Map Γ russellUniverse.{u}} {after : Map Δ russellUniverse.{u}}
  (change : Map Δ Γ) (start : change.thenMap before = after)
  (old : MotiveJudgement (Binder.codes before)) (next : MotiveJudgement (Binder.codes after))

abbrev based := codePointedMap change before after start

variable (codes : (based change start).basedMap.thenMap old.code = next.code)

include codes in
private theorem motive_reindexes :
    old.family.reindex (based change start).basedMap = next.family :=
  (old.decoded.decode_substitute _).trans (congrArg Russell.decodeFibrant codes)

abbrev values :=
  old.family.family.realizedMap (based change start).basedMap
    (congrArg Fibrant.family (motive_reindexes change start old next codes))

theorem values_read :
    (values change start old next codes).value.thenMap (universeRead old.code) =
      universeRead next.code := by
  apply Map.equal_of_apply_eq
  intro d entry
  let actual := values change start old next codes
  have name := congrArg (fun map => map.apply entry.1) codes
  exact Sigma.ext ((congrArg old.code.apply (actual.over entry)).trans name)
    (old.family.family.realizedMap_value _ (congrArg Fibrant.family (motive_reindexes change start old next codes)) entry)

variable (methods : next.method.thenMap (universeRead next.code) =
  (change.thenMap old.method).thenMap (universeRead old.code))

/-- Exact code and native method comparison suffice for strict naturality of native J. -/
def motiveMap : MotiveMap (based change start) next.decoded.motive old.decoded.motive where
  values := values change start old next codes
  preserves := reindex_preserves _ old.family next.family (motive_reindexes change start old next codes)
  method entry := by
    let map := values change start old next codes
    apply (Russell.decoded.reindexLift old.code).ext
    · exact (map.over (next.method.apply entry)).trans
        ((congrArg (based change start).basedMap.apply (next.method_at entry)).trans
          (((based change start).refl entry).trans (old.method_at (change.apply entry)).symm))
    · exact (congrArg (fun name => name.apply (next.method.apply entry)) (values_read change start old next codes)).trans
        (congrArg (fun name => name.apply entry) methods)

abbrev nativeValue {X : Context.{u}} {binder : Binder X} (motive : MotiveJudgement binder) (result : KernelResult motive) :=
  result.expression.compile.code.execute.thenMap (universeRead motive.code)

include codes methods in
/-- Read the actual ordinary kernel result at a restricted argument map.
The comparison keeps the kernel expression and the complete substitution. -/
theorem restricted_kernel_value {E : Context.{u}} (restriction : Map E Δ)
    (first : KernelResult old) (second : KernelResult next)
    (arguments : (restriction.thenMap second.arguments.identity).thenMap (based change start).basedMap =
      (restriction.thenMap change).thenMap first.arguments.identity) :
    restriction.thenMap (nativeValue next second) =
      (restriction.thenMap change).thenMap (nativeValue old first) := by
  apply Map.equal_of_apply_eq
  intro d entry
  let mapped := motiveMap change start old next codes methods
  let a := second.arguments.identity.apply (restriction.apply entry)
  let b := first.arguments.identity.apply (change.apply (restriction.apply entry))
  have same := congrArg (fun map => map.apply entry) arguments
  have nextResult := congrArg (fun map => (universeRead next.code).apply (map.apply (restriction.apply entry)))
    second.expression.compile.exactName
  have oldResult := congrArg (fun map => (universeRead old.code).apply (map.apply (change.apply (restriction.apply entry))))
    first.expression.compile.exactName
  have projection := congrArg (fun map => map.apply (next.decoded.motive.eliminate a))
    (values_read change start old next codes)
  exact nextResult.trans (projection.symm.trans
    ((congrArg (universeRead old.code).apply ((mapped.eliminate a).trans
      (congrArg old.decoded.motive.eliminate same))).trans oldResult.symm))

end Comparison
section CheckedCall

open SignatureKaposiKovacsDisplayedGeneralCodeMotive (Checked PathInput openedScope openedErase readJ codePathArguments kernel_code_arguments)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode)
open SignatureKaposiKovacsDisplayedVaryingJ (binder)
open SignatureKaposiKovacsDisplayedDecodedSpine (CoreRead)
open SignatureSurface (LargePathAt)

variable {host : Host.{u}} {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total}
  {source bodySource methodSource endpointSource proofSource : RawTerm}
  (domain : CheckedCode host over source)
  (body : CheckedCode host (scope := openedScope domain) (openedErase domain) bodySource)
  (method : Reading host over methodSource) (endpoint : CheckedCode host over endpointSource)
  (input : PathInput domain endpoint proofSource)

theorem read_j_call {value : Reading host over (.codeJ source bodySource methodSource endpointSource proofSource)}
    (found : readJ domain body method endpoint input = some value) :
    ∃ (checked : Checked domain body method) (call : Checked.JCall checked endpoint input),
      checked.readJCall endpoint input = some call ∧ value = call.reading := by
  unfold readJ at found
  obtain ⟨checked, _, next⟩ := Option.bind_eq_some_iff.mp found
  unfold Checked.readJ at next
  obtain ⟨call, exactCall, exactValue⟩ := Option.map_eq_some_iff.mp next
  exact ⟨checked, call, exactCall, exactValue.symm⟩

private theorem retagged_argument_cube {X : Context.{u}} (start reached : Term X russellUniverse.{u})
    (type : SignatureIdentityCompiler.CodeIdentity X) (proof : LargePathAt type)
    (lower : type.first = start.name) (upper : type.next = reached.name)
    {d : Nat} (point : X.At d) :
    ((codePathArguments start reached type proof lower upper).identity.apply point).path.2 =
      (proof.term.name.apply point).2.value.2 := by
  cases type
  cases start
  cases reached
  cases lower
  cases upper
  rfl

variable {domain body method endpoint input} {checked : Checked domain body method}
  (call : Checked.JCall checked endpoint input)

theorem argument_cube {d : Nat} (point : scope.total.At d) :
    (call.result.arguments.identity.apply point).path.2 = (input.proof.term.name.apply point).2.value.2 := by
  obtain ⟨lower, lowerAt⟩ := (host.identity.conversion_exists input.type.first domain.code.name).mpr input.lower
  obtain ⟨upper, upperAt⟩ := (host.identity.conversion_exists input.type.next endpoint.code.name).mpr input.upper
  have agrees := kernel_code_arguments host.identity domain.code endpoint.code input.type input.proof checked.native.data
    checked.native.body checked.native.converted lowerAt upperAt call.accepted
  exact (congrArg (fun (args : Arguments (binder domain)) => (args.identity.apply point).path.2) agrees).trans
    (retagged_argument_cube domain.code endpoint.code input.type input.proof lower.equal upper.equal point)

abbrev readingValue (value : Reading host over (.codeJ source bodySource methodSource endpointSource proofSource)) :=
  value.ordinaryMember.term.name.thenMap (universeRead value.ordinaryCode)

theorem call_value :
    nativeValue checked.native.data call.result = readingValue call.reading := by
  have computes := CoreRead.j_member_evaluates call.kernel
  change call.core.member.term.name.thenMap _ = _ at computes
  exact (congrArg (fun name => name.thenMap (universeRead checked.native.data.code)) computes.symm).trans
    (congrArg call.core.member.term.name.thenMap (realizedMember_universal call.result.arguments.identity checked.native.data.code))

end CheckedCall

private theorem cast_member_read {X : Context.{u}} {prior next : Map X russellUniverse.{u}}
    (same : prior = next) (value : MemberAt prior) :
    (show MemberAt next from same ▸ value).term.name.thenMap (universeRead next) =
      value.term.name.thenMap (universeRead prior) := by
  cases same
  rfl

private theorem based_method_reading {H : SignatureSurface.Host.{u}} {X : Context.{u}} {bound : Binder X}
    {term : Term bound.scope russellUniverse.{u}} {actual : Map X russellUniverse.{u}} {input : MemberAt actual}
    {data : MotiveJudgement bound} {body : SignatureIdentityCompiler.Expr data.code} {method : SignatureIdentityCompiler.Expr data.method}
    (prepared : SignatureSurface.Binding.motive H bound term (.member actual input) = some ⟨data, body, method⟩) :
    data.method.thenMap (universeRead data.code) = input.term.name.thenMap (universeRead actual) := by
  unfold SignatureSurface.Binding.motive at prepared
  change (H.member (expected := bound.refl.thenMap term.name) input).bind _ = _ at prepared
  obtain ⟨converted, found, ready⟩ := Option.bind_eq_some_iff.mp prepared
  cases Option.some.inj ready
  obtain ⟨compatibility, equal⟩ := (H.member_eq_some input converted).mp found
  exact (congrArg converted.term.name.thenMap (realizedMember_universal bound.refl term.name)).trans
    ((congrArg (fun value : MemberAt (bound.refl.thenMap term.name) =>
        value.term.name.thenMap (universeRead (bound.refl.thenMap term.name))) equal).trans
      (cast_member_read (H.sound compatibility) input))

theorem native_method_chart {host : Host.{u}} {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total}
    {binder : Binder scope.total} {bodySource methodSource : RawTerm}
    (prepared : BasedRead host scope binder bodySource methodSource) (read : Reading host over methodSource) :
    prepared.data.method.thenMap (universeRead prepared.data.code) =
      read.term.name.thenMap (universeRead read.code.name) := by
  have found := Option.bind_eq_some_iff.mpr ⟨read.lexical, read.checked, read.erases⟩
  have same := Option.some.inj (prepared.methodAt.symm.trans found)
  have proof := prepared.prepared
  rw [same] at proof
  exact (based_method_reading proof).trans
    ((congrArg read.ordinaryMember.term.name.thenMap (realizedMember_universal read.change read.code.name)).symm.trans
      (congrArg (fun map => map.thenMap (universeRead read.code.name)) read.ordinary_reads))

section Actual

open SignatureKaposiKovacsDisplayedRecursiveJ.Example (host previous erase domain observedPoint)
open SignatureKaposiKovacsDisplayedGeneralCodeMotive.Example (inheritedBody actual_code_j)
open SignatureKaposiKovacsDisplayedOpenedCodeJExample (boundInput actual_bound_code_j)
open SignatureKaposiKovacsDisplayedGeneralCodeMotive (Checked PathInput openedScope openedErase original_code)
open SignatureKaposiKovacsDisplayedCodeMotiveScope (motiveParameter opening_square boundEndpointCode)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode ScopeWeakening)
open SignatureKaposiKovacsDisplayedVaryingJ (binder)
open SignatureBasedJReplay (kernel_reflexivity)

private abbrev outer := binder domain
private abbrev restriction := outer.refl
private abbrev forget := outer.forget
private abbrev innerDomain := inheritedBody

def innerBody : CheckedCode host (openedErase innerDomain) (.variable 5) :=
  innerDomain.weaken (ScopeWeakening.motive (openedScope domain) (binder innerDomain))
    (motiveParameter innerDomain) (opening_square innerDomain)

def innerMethod : Reading host (openedErase domain) (.variable 2) :=
  observedPoint.weakenVariable (ScopeWeakening.motive previous outer) (motiveParameter domain) (opening_square domain)

private abbrev endpoint := boundEndpointCode domain

def reflexiveInput : PathInput domain domain (.codeRefl (.variable 1)) := PathInput.reflexive domain rfl

private theorem inherited_name : inheritedBody.code.name = forget.thenMap domain.code.name :=
  (Classical.choose_spec ((ScopeWeakening.motive previous outer).variable_code domain.checked)).2

private theorem inner_body_name : innerBody.code.name = (binder innerDomain).forget.thenMap innerDomain.code.name :=
  (Classical.choose_spec ((ScopeWeakening.motive (openedScope domain) (binder innerDomain)).variable_code innerDomain.checked)).2

private abbrev frameChange := codePointedMap forget domain.code.name innerDomain.code.name inherited_name.symm

variable (old : Checked domain inheritedBody observedPoint)
  (next : Checked innerDomain innerBody innerMethod)

theorem native_codes :
    frameChange.basedMap.thenMap old.native.data.code = next.native.data.code := by
  have earlier := (original_code domain inheritedBody old.native).trans inherited_name
  have later := (original_code innerDomain innerBody next.native).trans inner_body_name
  exact (congrArg frameChange.basedMap.thenMap earlier).trans
    ((congrArg ((binder innerDomain).forget).thenMap inherited_name.symm).trans later.symm)

theorem native_methods :
    next.native.data.method.thenMap (universeRead next.native.data.code) =
      (forget.thenMap old.native.data.method).thenMap (universeRead old.native.data.code) :=
  (native_method_chart next.native innerMethod).trans (congrArg forget.thenMap (native_method_chart old.native observedPoint).symm)

variable (oldCall : Checked.JCall old domain reflexiveInput) (newCall : Checked.JCall next endpoint boundInput)

private theorem old_reflexive :
    oldCall.result.arguments = Arguments.reflexivity outer :=
  kernel_reflexivity host.identity (.code domain.code) rfl old.native.data old.native.body old.native.converted
    rfl oldCall.accepted

private theorem inherited_at_reflexivity {d : Nat} (entry : previous.total.At d) :
    innerDomain.code.name.apply (restriction.apply entry) = domain.code.name.apply entry :=
  (congrArg (fun name => name.apply (restriction.apply entry)) inherited_name).trans
    (congrArg domain.code.name.apply (outer.refl_over entry))

private theorem new_argument_at_reflexivity {d : Nat} (entry : previous.total.At d) :
    newCall.result.arguments.identity.apply (restriction.apply entry) = (binder innerDomain).refl.apply (restriction.apply entry) := by
  let base := restriction.apply entry
  let shown := newCall.result.arguments.identity.apply base
  have atParameter : shown.parameter = base := newCall.result.arguments.parameter_at base
  have codeLine : shown.path.2 = ((binder innerDomain).refl.apply base).path.2 :=
    (argument_cube newCall base).trans
      (congrArg (fun value => russellUniverse.restrict value CubeSub.weaken) (inherited_at_reflexivity entry).symm)
  exact PointedFamily.Based.equal atParameter
    (Sigma.ext (shown.along.trans (congrArg (fun value => (openedScope domain).total.restrict value CubeSub.weaken) atParameter))
      (heq_of_eq codeLine))

private theorem restricted_arguments :
    (restriction.thenMap newCall.result.arguments.identity).thenMap frameChange.basedMap =
      (restriction.thenMap forget).thenMap oldCall.result.arguments.identity := by
  apply Map.equal_of_apply_eq
  intro d entry
  exact (congrArg frameChange.basedMap.apply (new_argument_at_reflexivity next newCall entry)).trans
    ((frameChange.refl (restriction.apply entry)).trans
      (congrArg (fun (args : Arguments outer) => args.identity.apply (forget.apply (restriction.apply entry)))
        (old_reflexive old oldCall).symm))

private theorem reflexive_result_read :
    restriction.thenMap (readingValue newCall.reading) = readingValue oldCall.reading := by
  have collapse : restriction.thenMap forget = Map.identityMap previous.total :=
    Map.equal_of_apply_eq outer.refl_over
  have reflexive := restricted_kernel_value forget inherited_name.symm old.native.data next.native.data
    (native_codes old next) (native_methods old next) restriction oldCall.result newCall.result
    (restricted_arguments old next oldCall newCall)
  exact (congrArg restriction.thenMap (call_value newCall).symm).trans
    (reflexive.trans ((congrArg (fun map => map.thenMap (nativeValue old.native.data oldCall.result)) collapse).trans
      (call_value oldCall)))

/-- Compare the complete actual kernel values for the opened inner code J and
the original code J at the written reflexive substitution. -/
theorem actual_reflexive_specialization :
    ∃ (nested : Reading host (openedErase domain) SignatureKaposiKovacsDisplayedOpenedCodeJExample.written)
      (reflexive : Reading host erase SignatureKaposiKovacsDisplayedGeneralCodeMotive.Example.written),
      SignatureKaposiKovacsDisplayedGeneralCodeMotive.readJ innerDomain innerBody innerMethod endpoint boundInput = some nested ∧
      SignatureKaposiKovacsDisplayedGeneralCodeMotive.readJ domain inheritedBody observedPoint domain reflexiveInput = some reflexive ∧
      restriction.thenMap (readingValue nested) = readingValue reflexive ∧
      RawTerm.elaborate host (openedScope domain) SignatureKaposiKovacsDisplayedOpenedCodeJExample.written = some nested.lexical ∧
      RawTerm.elaborate host previous SignatureKaposiKovacsDisplayedGeneralCodeMotive.Example.written = some reflexive.lexical := by
  obtain ⟨nested, nestedAt, nestedNative⟩ := actual_bound_code_j
  obtain ⟨reflexive, reflexiveAt, reflexiveNative⟩ := actual_code_j
  obtain ⟨next, call, _, nestedEq⟩ := read_j_call innerDomain innerBody innerMethod endpoint boundInput nestedAt
  obtain ⟨old, oldCall, _, reflexiveEq⟩ := read_j_call domain inheritedBody observedPoint domain reflexiveInput reflexiveAt
  refine ⟨nested, reflexive, nestedAt, reflexiveAt, ?_, nestedNative, reflexiveNative⟩
  rw [nestedEq, reflexiveEq]
  exact reflexive_result_read old next oldCall call

private theorem same_native_chart {H : Host.{u}} {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total}
    {source body method endpoint proof : RawTerm}
    (first next : Reading H over (.codeJ source body method endpoint proof)) (same : first.lexical = next.lexical) :
    readingValue first = readingValue next := by
  let chart : Option (SignatureSurface.Synthesized scope.total) → Option (Map scope.total Russell.decoded.{u}.total)
    | some (.member code value) => some (value.term.name.thenMap (universeRead code))
    | _ => none
  have erased := first.erases.symm.trans ((congrArg Value.eraseCore same).trans next.erases)
  exact Option.some.inj (congrArg chart erased)

/-- The native equality applies to any readings accepted for the two
written terms, independently of their displayed witnesses. -/
theorem native_checked_specialization
    (nested : Reading host (openedErase domain) SignatureKaposiKovacsDisplayedOpenedCodeJExample.written)
    (reflexive : Reading host erase SignatureKaposiKovacsDisplayedGeneralCodeMotive.Example.written)
    (nestedAt : RawTerm.elaborate host (openedScope domain) SignatureKaposiKovacsDisplayedOpenedCodeJExample.written = some nested.lexical)
    (reflexiveAt : RawTerm.elaborate host previous SignatureKaposiKovacsDisplayedGeneralCodeMotive.Example.written = some reflexive.lexical) :
    restriction.thenMap (readingValue nested) = readingValue reflexive := by
  obtain ⟨first, next, _, _, equal, firstAt, nextAt⟩ := actual_reflexive_specialization
  exact (congrArg restriction.thenMap (same_native_chart nested first (Option.some.inj (nestedAt.symm.trans firstAt)))).trans
    (equal.trans (same_native_chart next reflexive (Option.some.inj (nextAt.symm.trans reflexiveAt))))

end Actual

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedCodeJNativeSpecialization

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedDecodedSpine.Reading

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (ScopeWeakening)
open SignatureKaposiKovacsDisplayedCodeJNativeSpecialization (universeRead)
open SignatureKaposiKovacsDisplayedDerivedJ (realizedMember_universal)

universe u

noncomputable section

variable {host : Host.{u}} {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total} {source : RawTerm}

/-- Read the entire displayed member in the universal decoded family. -/
abbrev displayedValue (reading : Reading host over source) :=
  reading.displayedMember.term.name.thenMap (universeRead reading.displayedCode)

theorem displayedValue_reads (reading : Reading host over source) :
    reading.displayedValue = reading.displayed.thenMap (universeRead reading.domain.codeAt) := by
  let member := reading.displayedMember.term.name
  have recovered : member.thenMap (SignatureLexical.decodedMap reading.parameter reading.domain.codeAt).value =
      reading.displayed :=
    Map.equal_of_apply_eq (SignatureLexical.member_reads reading.parameter reading.domain.codeAt reading.displayed
      (fun _ => rfl))
  exact (congrArg member.thenMap (realizedMember_universal reading.parameter reading.domain.codeAt)).symm.trans
    (congrArg (fun name => name.thenMap (universeRead reading.domain.codeAt)) recovered)

/-- Weakening a variable reads its complete displayed value along the
actual displayed projection. -/
theorem weakenVariable_displayedValue {next : Scope.{u}} {Q : Context.{u}} {nextOver : Map Q next.total}
    {slot : Nat} (reading : Reading host over (.variable slot)) (binding : ScopeWeakening scope next)
    (projection : Map Q P) (square : projection.thenMap over = nextOver.thenMap binding.map) :
    (reading.weakenVariable binding projection square).displayedValue = projection.thenMap reading.displayedValue :=
  (displayedValue_reads (reading.weakenVariable binding projection square)).trans
    (congrArg projection.thenMap (displayedValue_reads reading).symm)

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedDecodedSpine.Reading

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedCodeJNativeSpecialization

export SignatureKaposiKovacsDisplayedDecodedSpine.Reading
  (displayedValue displayedValue_reads weakenVariable_displayedValue)

open SignatureKaposiKovacsDisplayedRecursiveJ.Example (host previous domain observedPoint)
open SignatureKaposiKovacsDisplayedCodeMotiveScope (motiveParameter opening_square)
open SignatureKaposiKovacsDisplayedLocalCodes (ScopeWeakening)
open SignatureKaposiKovacsDisplayedVaryingJ (binder)

theorem inner_method_displayed :
    innerMethod.displayedValue = (motiveParameter domain).thenMap observedPoint.displayedValue :=
  observedPoint.weakenVariable_displayedValue (ScopeWeakening.motive previous (binder domain))
    (motiveParameter domain) (opening_square domain)

end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedCodeJNativeSpecialization
