import CubicalSignatureKaposiKovacsDisplayedNestedMemberMotiveExample
import CubicalSignatureKaposiKovacsDisplayedCodeJNativeSpecialization
import CubicalSignatureKaposiKovacsDisplayedPathOverChange
import CubicalSignatureKaposiKovacsDisplayedNativeOpeningChange

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedMemberJNativeSpecialization

open SignatureIdentityCompiler (Context Binder MotiveJudgement Arguments MemberIdentity)
open SignatureBasedJReplay (KernelResult kernel_member_arguments)
open SignatureSurface (MemberAt Term)
open SignatureKaposiKovacsSyntax (RawTerm Scope Host)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading CoreRead)
open SignatureKaposiKovacsDisplayedCodeJNativeSpecialization (universeRead nativeValue native_method_chart)
open SignatureKaposiKovacsDisplayedDerivedJ (realizedMember_universal binder)
open SignatureKaposiKovacsDisplayedRecursiveJ (ConstantCall)
open SignatureKaposiKovacsDisplayedSmallIdentity (LiftedMember)
open SignatureKaposiKovacsDisplayedProofMotive (opened eraseOpening)
open BasedIdentity (PointedFamily PointedMap MotiveMap)
open BoundSides (CubeSub)

universe u

noncomputable section

abbrev memberRead {X : Context.{u}} {code : Map X russellUniverse.{u}} (sectionValue : MemberAt code) :=
  sectionValue.term.name.thenMap (universeRead code)

section BetaType

variable {X : Context.{u}} {binder : Binder X} (motive : MotiveJudgement binder)

private theorem native_beta_endpoint_at (side : Bool) (entry : X.At d) :
    ((motive.decoded.motive.betaLine.endpoint side).apply entry).1 = binder.refl.apply entry :=
  (motive.decoded.motive.betaLine.endpoint_at side entry).trans (restrict_weaken_close binder.scope (binder.refl.apply entry) side)

private def nativeBetaEndpoint (side : Bool) : MemberAt (binder.refl.thenMap motive.code) :=
  SignatureLexical.member binder.refl motive.code (motive.decoded.motive.betaLine.endpoint side)
    (native_beta_endpoint_at motive side)

/-- The native beta has the ordinary small identity type between
the actual elimination result at reflexivity and its method. -/
def nativeBetaIdentity : MemberIdentity X :=
  ⟨binder.refl.thenMap motive.code, (nativeBetaEndpoint motive false).term.name, (nativeBetaEndpoint motive true).term.name,
    (nativeBetaEndpoint motive false).atParameter, (nativeBetaEndpoint motive true).atParameter⟩

theorem native_beta_endpoints (side : Bool) :
    ((nativeBetaIdentity motive).line.endpoint side).thenMap (universeRead (nativeBetaIdentity motive).type) =
      (motive.decoded.motive.betaLine.endpoint side).thenMap (universeRead motive.code) := by
  let selected := nativeBetaEndpoint motive side
  have read : selected.term.name.thenMap (SignatureLexical.decodedMap binder.refl motive.code).value =
      motive.decoded.motive.betaLine.endpoint side :=
    Map.equal_of_apply_eq (SignatureLexical.member_reads binder.refl motive.code
      (motive.decoded.motive.betaLine.endpoint side) (native_beta_endpoint_at motive side))
  have aligned := (congrArg selected.term.name.thenMap (realizedMember_universal binder.refl motive.code)).symm.trans
    (congrArg (fun map => map.thenMap (universeRead motive.code)) read)
  cases side <;> exact aligned

theorem native_beta_code : motive.betaCode = (nativeBetaIdentity motive).code := by
  let next := nativeBetaIdentity motive
  have aligns : motive.family.reindex binder.refl = next.ambient := motive.decoded.decode_substitute binder.refl
  have family := SignatureKaposiKovacsDisplayedPathOverChange.equal motive.family next.ambient binder.refl aligns
    motive.decoded.motive.betaLine next.line
    (fun entry => (binder.refl.natural entry CubeSub.weaken).symm) (by
      intro d entry side
      cases side
      · exact SignatureLexical.member_reads binder.refl motive.code (motive.decoded.motive.betaLine.endpoint false)
          (native_beta_endpoint_at motive false) entry
      · exact SignatureLexical.member_reads binder.refl motive.code (motive.decoded.motive.betaLine.endpoint true)
          (native_beta_endpoint_at motive true) entry)
  exact congrArg Fibrant.classify family

end BetaType

section MapComparison

variable {X Y : Context.{u}} {first : Binder X} {second : Binder Y}
  {change : Map Y X} (base : PointedMap second.pointed first.pointed change)
  (old : MotiveJudgement first) (next : MotiveJudgement second)
  (codes : base.basedMap.thenMap old.code = next.code)

include codes in
private theorem motive_reindexes : old.family.reindex base.basedMap = next.family :=
  (old.decoded.decode_substitute _).trans (congrArg Russell.decodeFibrant codes)

private abbrev motiveValues :=
  old.family.family.realizedMap base.basedMap
    (congrArg Fibrant.family (motive_reindexes base old next codes))

theorem native_values_read :
    (motiveValues base old next codes).value.thenMap (universeRead old.code) = universeRead next.code := by
  apply Map.equal_of_apply_eq
  intro d entry
  let actual := motiveValues base old next codes
  exact Sigma.ext ((congrArg old.code.apply (actual.over entry)).trans (congrArg (fun name => name.apply entry.1) codes))
    (old.family.family.realizedMap_value _ (congrArg Fibrant.family (motive_reindexes base old next codes)) entry)

private theorem native_preserves {X Y : Context.{u}} (change : Map Y X)
    (old : Fibrant.{u+1,u} X) (next : Fibrant.{u+1,u} Y) (same : old.reindex change = next) :
    (old.family.realizedMap change (congrArg Fibrant.family same)).Preserves next.kan old.kan := by
  cases same
  exact (old.family.reindexLift change).liftKan_preserves old.kan

variable (methods : next.method.thenMap (universeRead next.code) =
  (change.thenMap old.method).thenMap (universeRead old.code))

/-- The native member comparison preserves the chosen motive Kan
operations and the original method under the same base map. -/
def memberMotiveMap : MotiveMap base next.decoded.motive old.decoded.motive where
  values := motiveValues base old next codes
  preserves := native_preserves _ old.family next.family (motive_reindexes base old next codes)
  method entry := by
    let map := motiveValues base old next codes
    apply (Russell.decoded.reindexLift old.code).ext
    · exact (map.over (next.method.apply entry)).trans
        ((congrArg base.basedMap.apply (next.method_at entry)).trans
          ((base.refl entry).trans (old.method_at (change.apply entry)).symm))
    · exact (congrArg (fun name => name.apply (next.method.apply entry)) (native_values_read base old next codes)).trans
        (congrArg (fun name => name.apply entry) methods)

include codes methods in
theorem restricted_member_kernel_value {P : Context.{u}} (restriction : Map P Y)
    (earlier : KernelResult old) (later : KernelResult next)
    (arguments : (restriction.thenMap later.arguments.identity).thenMap base.basedMap =
      (restriction.thenMap change).thenMap earlier.arguments.identity) :
    restriction.thenMap (nativeValue next later) =
      (restriction.thenMap change).thenMap (nativeValue old earlier) := by
  apply Map.equal_of_apply_eq
  intro d entry
  let a := later.arguments.identity.apply (restriction.apply entry)
  let b := earlier.arguments.identity.apply (change.apply (restriction.apply entry))
  have same := congrArg (fun map => map.apply entry) arguments
  have nextResult := congrArg (fun map => (universeRead next.code).apply (map.apply (restriction.apply entry)))
    later.expression.compile.exactName
  have oldResult := congrArg (fun map => (universeRead old.code).apply (map.apply (change.apply (restriction.apply entry))))
    earlier.expression.compile.exactName
  have read := congrArg (fun map => map.apply (next.decoded.motive.eliminate a)) (native_values_read base old next codes)
  exact nextResult.trans (read.symm.trans
    ((congrArg (universeRead old.code).apply (((memberMotiveMap base old next codes methods).eliminate a).trans
      (congrArg old.decoded.motive.eliminate same))).trans oldResult.symm))

end MapComparison

private theorem decoded_member_cast {X : Context.{u}} {first next : Map X russellUniverse.{u}}
    (same : first = next) (member : MemberAt first) :
    memberRead (show MemberAt next from same ▸ member) = memberRead member := by
  cases same
  rfl

open SignatureLexicalTypeClosure (Value)

theorem member_lift_reads {H : Host.{u}} {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total}
    {type raw : RawTerm} (annotation : CheckedCode H over type) (reading : Reading H over raw)
    (selected : LiftedMember over annotation.code annotation.witness H raw) :
    memberRead selected.member = reading.term.name.thenMap (universeRead reading.code.name) := by
  have kept := selected.reads
  unfold Host.atMember at kept
  rw [reading.checked, Option.bind_some, reading.erases] at kept
  obtain ⟨converted, actual⟩ := (H.identity.member_eq_some _ _).mp kept
  exact (congrArg memberRead actual).trans
    ((decoded_member_cast (H.identity.sound converted) reading.ordinaryMember).trans
      ((congrArg reading.ordinaryMember.term.name.thenMap (realizedMember_universal reading.change reading.code.name)).symm.trans
        (congrArg (fun map => map.thenMap (universeRead reading.code.name)) reading.ordinary_reads)))

section Actual

open SignatureKaposiKovacsDisplayedRecursiveJ.Example
  (host previous erase domain observedPoint source betaSource betaResult)
open SignatureKaposiKovacsDisplayedGeneralMotiveIdentityExample (chosenPoint chosen_point_reads domainInMotive openedPoint opened_domain_name)
open SignatureKaposiKovacsDisplayedNestedMemberMotiveExample (scoped_nested_j nestedSource sourceAtMotive)

private abbrev outer := binder domain chosenPoint
private abbrev current := opened domain chosenPoint
private abbrev currentErase := eraseOpening domain chosenPoint

private theorem checked_call_exists_from
    {start : LiftedMember currentErase domainInMotive.code domainInMotive.witness host (.variable 2)}
    {call : ConstantCall domainInMotive start domainInMotive start (.variable 1) (.variable 0)}
    {outcome : Option (Reading host (current := current) currentErase nestedSource)}
    (_selected : outcome = some call.reading) :
    ∃ start : LiftedMember currentErase domainInMotive.code domainInMotive.witness host (.variable 2),
      ∃ call : ConstantCall domainInMotive start domainInMotive start (.variable 1) (.variable 0),
        RawTerm.elaborate host current nestedSource = some call.reading.lexical :=
  ⟨start, call, call.reading.checked⟩

private theorem checked_call_exists :
    ∃ start : LiftedMember currentErase domainInMotive.code domainInMotive.witness host (.variable 2),
      ∃ call : ConstantCall domainInMotive start domainInMotive start (.variable 1) (.variable 0),
        RawTerm.elaborate host current nestedSource = some call.reading.lexical :=
  checked_call_exists_from (scoped_nested_j 0)

open SignatureKaposiKovacsDisplayedLocalCodes (ScopeWeakening)
open SignatureKaposiKovacsDisplayedProofMotive (parameter opening_square nativePointedChange)
open SignatureKaposiKovacsDisplayedDerivedJ (native motive_name)
open SignatureKaposiKovacsDisplayedRecursiveJ.Example (call native_at_reflexivity)

private abbrev reflect := outer.refl
private abbrev forget := outer.forget

def innerMethod : Reading host (current := current) currentErase (.variable 2) :=
  observedPoint.weakenVariable (ScopeWeakening.motive previous outer) (parameter domain chosenPoint)
    (opening_square domain chosenPoint)

theorem inherited_point
    (start : LiftedMember currentErase domainInMotive.code domainInMotive.witness host (.variable 2)) :
    memberRead start.member = forget.thenMap (memberRead chosenPoint.member) :=
  (member_lift_reads domainInMotive innerMethod start).trans
    (congrArg forget.thenMap (member_lift_reads domain observedPoint chosenPoint).symm)

abbrev memberFrame
    (start : LiftedMember currentErase domainInMotive.code domainInMotive.witness host (.variable 2)) :=
  nativePointedChange domain domainInMotive chosenPoint start forget opened_domain_name.symm (inherited_point start)

private abbrev oldMotive := (native domain chosenPoint domain chosenPoint).reading.data

private abbrev laterMotive
    (start : LiftedMember currentErase domainInMotive.code domainInMotive.witness host (.variable 2)) :=
  (native domainInMotive start domainInMotive start).reading.data

theorem member_codes
    (start : LiftedMember currentErase domainInMotive.code domainInMotive.witness host (.variable 2)) :
    (memberFrame start).basedMap.thenMap oldMotive.code = (laterMotive start).code := by
  let earlier := native domain chosenPoint domain chosenPoint
  let next := native domainInMotive start domainInMotive start
  have oldName : oldMotive.code = outer.forget.thenMap domain.code.name :=
    earlier.reading.code_exact.trans ((congrArg Term.name earlier.sameCode).trans (motive_name domain chosenPoint domain))
  have newName : (laterMotive start).code = (binder domainInMotive start).forget.thenMap domainInMotive.code.name :=
    next.reading.code_exact.trans ((congrArg Term.name next.sameCode).trans (motive_name domainInMotive start domainInMotive))
  exact (congrArg (memberFrame start).basedMap.thenMap oldName).trans
    ((congrArg (binder domainInMotive start).forget.thenMap opened_domain_name.symm).trans newName.symm)

theorem member_methods
    (start : LiftedMember currentErase domainInMotive.code domainInMotive.witness host (.variable 2)) :
    let next := laterMotive start
    next.method.thenMap (universeRead next.code) =
      (forget.thenMap oldMotive.method).thenMap (universeRead oldMotive.code) :=
  (native_method_chart (native domainInMotive start domainInMotive start).reading innerMethod).trans
    (congrArg forget.thenMap (native_method_chart (native domain chosenPoint domain chosenPoint).reading observedPoint).symm)

open SignatureSurface (Synthesized SectionAt)
open SignatureKaposiKovacsDisplayedProofMotive
  (proofIdentity nativeProof native_proof_reads native_proof_cube endpointMember endpoint_native endpointReading)
open SignatureKaposiKovacsDisplayedSmallIdentity (identity)
open SignatureKaposiKovacsDisplayedRules (memberProof)

private theorem member_substitute_read {X Y : Context.{u}} (change : Map Y X) (code : Map X russellUniverse.{u})
    (value : Map Y (Russell.decodeFibrant code).family.total)
    (over : ∀ {d} (entry : Y.At d), (value.apply entry).1 = change.apply entry) :
    memberRead (SignatureLexical.member change code value over) = value.thenMap (universeRead code) := by
  let selected := SignatureLexical.member change code value over
  have reads : selected.term.name.thenMap (SignatureLexical.decodedMap change code).value = value :=
    Map.equal_of_apply_eq (SignatureLexical.member_reads change code value over)
  exact (congrArg selected.term.name.thenMap (realizedMember_universal change code)).symm.trans
    (congrArg (fun map => map.thenMap (universeRead code)) reads)

private theorem endpoint_universal :
    memberRead openedPoint.member = outer.endpoint.thenMap (universeRead domain.code.name) := by
  let reading := endpointReading domain chosenPoint
  have exact : reading.term.name = outer.endpoint := Map.equal_of_apply_eq
    (SignatureLexical.member_reads forget domain.code.name outer.endpoint outer.endpoint_over)
  exact (member_lift_reads domainInMotive reading openedPoint).trans
    (congrArg (fun map => map.thenMap (universeRead domain.code.name)) exact)

private theorem bound_identity_exact
    (start : LiftedMember currentErase domainInMotive.code domainInMotive.witness host (.variable 2)) :
    identity domainInMotive start openedPoint = proofIdentity domain chosenPoint := by
  apply MemberIdentity.eq_of_endpoints opened_domain_name
  · exact (inherited_point start).trans (member_substitute_read forget domain.code.name
      (forget.thenMap chosenPoint.member.term.name) (fun entry => chosenPoint.member.atParameter (forget.apply entry))).symm
  · exact endpoint_universal.trans (member_substitute_read forget domain.code.name outer.endpoint outer.endpoint_over).symm

private theorem actual_endpoint_member :
    host.identity.member (endpointMember domain chosenPoint) = some openedPoint.member := by
  have found := openedPoint.reads
  unfold Host.atMember at found
  rw [endpoint_native domain chosenPoint, Option.bind_some] at found
  exact found

private abbrev actualProof := proofIdentity domain chosenPoint

private def argumentChart {X : Context.{u}} (meaning : MemberIdentity X) (proof : MemberAt meaning.code)
    {d : Nat} (entry : X.At d) : Russell.decoded.{u}.total.At (d+1) :=
  (universeRead meaning.type).apply ((meaning.proofDecode.apply (proof.term.name.apply entry)).2.value)

private theorem argument_chart_cast {X : Context.{u}} {old next : MemberIdentity X}
    (same : old = next) (proof : MemberAt old.code) {d : Nat} (entry : X.At d) :
    argumentChart next (show MemberAt next.code from (congrArg MemberIdentity.code same) ▸ proof) entry =
      argumentChart old proof entry := by
  cases same
  rfl

private theorem actual_argument_chart {d : Nat} (entry : current.total.At d) :
    argumentChart actualProof (nativeProof domain chosenPoint) entry =
      (universeRead domain.code.name).apply entry.path := by
  let proof := nativeProof domain chosenPoint
  have exported := congrArg (fun name => (name.apply entry).2.value) (actualProof.proof_decode_eq_member proof)
  exact (congrArg (universeRead actualProof.type).apply exported).trans
    ((congrArg (fun name => name.apply ((memberProof actualProof proof).apply entry).2.value)
      (realizedMember_universal forget domain.code.name)).symm.trans
      (congrArg (universeRead domain.code.name).apply (native_proof_cube domain chosenPoint entry)))

variable (start : LiftedMember currentErase domainInMotive.code domainInMotive.witness host (.variable 2))
  (nextCall : ConstantCall domainInMotive start domainInMotive start (.variable 1) (.variable 0))

private theorem checked_argument_chart {d : Nat} (entry : current.total.At d) :
    (universeRead domainInMotive.code.name).apply (nextCall.result.arguments.identity.apply entry).path =
      argumentChart actualProof (nativeProof domain chosenPoint) entry := by
  let meant := identity domainInMotive start openedPoint
  let fullProof : MemberAt meant.code := (congrArg MemberIdentity.code (bound_identity_exact start).symm) ▸ nativeProof domain chosenPoint
  have endpoint : nextCall.endpoint = .member (forget.thenMap domain.code.name) (endpointMember domain chosenPoint) :=
    Option.some.inj (nextCall.endpointRead.symm.trans
      (congrArg (fun result => result.bind Value.eraseCore) (endpoint_native domain chosenPoint)))
  have path : nextCall.proof = .member actualProof.code (nativeProof domain chosenPoint) :=
    Option.some.inj (nextCall.proofRead.symm.trans
      (congrArg (fun result => result.bind Value.eraseCore) (native_proof_reads domain chosenPoint)))
  have exactProof : host.identity.member (nativeProof domain chosenPoint) = some fullProof :=
    (host.identity.member_eq_some _ _).mpr ⟨congrArg MemberIdentity.code (bound_identity_exact start).symm, rfl⟩
  have accepted := nextCall.accepted
  rw [endpoint, path] at accepted
  have present := kernel_member_arguments host.identity start.member (laterMotive start)
    (native domainInMotive start domainInMotive start).reading.body
    (native domainInMotive start domainInMotive start).reading.converted
    (endpointMember domain chosenPoint) (nativeProof domain chosenPoint) openedPoint.member actual_endpoint_member
    fullProof exactProof accepted
  have compares := congrArg (fun args : Arguments (binder domainInMotive start) =>
    (universeRead domainInMotive.code.name).apply (args.identity.apply entry).path) present
  have read := congrArg (fun name => (universeRead meant.type).apply (name.apply entry).2.value)
    (meant.proof_decode_eq_member fullProof)
  exact compares.trans (read.symm.trans (argument_chart_cast (bound_identity_exact start).symm (nativeProof domain chosenPoint) entry))

private theorem arguments_specialize :
    (reflect.thenMap nextCall.result.arguments.identity).thenMap (memberFrame start).basedMap =
      (reflect.thenMap forget).thenMap (call chosenPoint).result.arguments.identity := by
  apply Map.equal_of_apply_eq
  intro d entry
  let mapped := (memberFrame start).basedMap.apply (nextCall.result.arguments.identity.apply (reflect.apply entry))
  have oldAt : (call chosenPoint).result.arguments = Arguments.reflexivity outer := native_at_reflexivity chosenPoint
  have same : mapped = outer.refl.apply entry := by
    have parameter : mapped.parameter = entry :=
      (congrArg forget.apply (nextCall.result.arguments.parameter_at (reflect.apply entry))).trans (outer.refl_over entry)
    apply PointedFamily.Based.equal parameter
    apply (Russell.decoded.reindexLift domain.code.name).ext
    · exact (mapped.along.trans (congrArg (fun point => previous.total.restrict point CubeSub.weaken) parameter)).trans
        (outer.refl.apply entry).along.symm
    · exact (congrArg (fun name => name.apply (nextCall.result.arguments.identity.apply (reflect.apply entry)).path)
        (SignatureKaposiKovacsDisplayedProofMotive.native_values_read domain domainInMotive forget opened_domain_name.symm)).trans
        ((checked_argument_chart start nextCall (reflect.apply entry)).trans (actual_argument_chart (reflect.apply entry)))
  exact same.trans ((congrArg outer.refl.apply (outer.refl_over entry).symm).trans
    (congrArg (fun args : Arguments outer => args.identity.apply (forget.apply (reflect.apply entry))) oldAt.symm))

private theorem call_value {H : Host.{u}} {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total}
    {type rawStart rawMethod endpoint proof : RawTerm} {slot : Nat}
    (domain : CheckedCode H over type) (start : LiftedMember over domain.code domain.witness H rawStart)
    (body : CheckedCode H over (.variable slot)) (method : LiftedMember over body.code body.witness H rawMethod)
    (call : ConstantCall domain start body method endpoint proof) :
    nativeValue (native domain start body method).reading.data call.result = memberRead call.reading.ordinaryMember := by
  have computes := CoreRead.j_member_evaluates call.jRead
  change call.core.member.term.name.thenMap _ = _ at computes
  exact (congrArg (fun name => name.thenMap (universeRead (native domain start body method).reading.data.code))
    computes.symm).trans
    (congrArg call.core.member.term.name.thenMap
      (realizedMember_universal call.result.arguments.identity (native domain start body method).reading.data.code))

theorem reflexive_kernel_read :
    reflect.thenMap (memberRead nextCall.reading.ordinaryMember) = memberRead (call chosenPoint).reading.ordinaryMember := by
  have collapse : reflect.thenMap forget = Map.identityMap previous.total := Map.equal_of_apply_eq outer.refl_over
  have compared := restricted_member_kernel_value (memberFrame start) oldMotive (laterMotive start)
    (member_codes start) (member_methods start) reflect (call chosenPoint).result nextCall.result
    (arguments_specialize start nextCall)
  exact (congrArg reflect.thenMap (call_value domainInMotive start domainInMotive start nextCall).symm).trans
    (compared.trans ((congrArg (fun map => map.thenMap (nativeValue oldMotive (call chosenPoint).result)) collapse).trans
      (call_value domain chosenPoint domain chosenPoint (call chosenPoint))))

/-- Specializing the actual opened member J preserves its kernel
value at the written original reflexive J. -/
theorem actual_member_reflexive_specialization :
    ∃ nested : Reading host (current := current) currentErase nestedSource,
      RawTerm.elaborate host current nestedSource = some nested.lexical ∧
        reflect.thenMap (memberRead nested.ordinaryMember) = memberRead (call chosenPoint).reading.ordinaryMember ∧
        RawTerm.elaborate host previous source = some (call chosenPoint).reading.lexical := by
  obtain ⟨left, checked, accepted⟩ := checked_call_exists
  exact ⟨checked.reading, accepted, reflexive_kernel_read left checked, (call chosenPoint).reading.checked⟩

private def nestedMember : MemberAt domainInMotive.code.name :=
  nextCall.code_eq ▸ nextCall.reading.ordinaryMember

private def nestedIdentity : MemberIdentity current.total :=
  SignatureSurface.Binding.memberMeaning (nestedMember start nextCall) openedPoint.member

private theorem nested_member_at :
    (RawTerm.elaborate host current nestedSource).bind (host.atMember domainInMotive.code) =
      some (nestedMember start nextCall) := by
  unfold Host.atMember
  have checked : RawTerm.elaborate host current nestedSource = some nextCall.reading.lexical := nextCall.reading.checked
  rw (config := { transparency := .default }) [checked, Option.bind_some, nextCall.reading.erases]
  exact (host.identity.member_eq_some _ _).mpr ⟨nextCall.code_eq, rfl⟩

private theorem outer_identity_reads :
    RawTerm.code host current sourceAtMotive = some (Term.named (nestedIdentity start nextCall).code) := by
  have accepted : RawTerm.elaborate host current sourceAtMotive =
      some (.core (.code (Term.named (nestedIdentity start nextCall).code))) :=
    (RawTerm.member_identity_iff host current _ _ _ _).mpr
      ⟨domainInMotive.code, domainInMotive.checked, nestedMember start nextCall, openedPoint.member,
        nested_member_at start nextCall, openedPoint.reads, rfl⟩
  exact Option.bind_eq_some_iff.mpr ⟨_, accepted, rfl⟩

theorem beta_type_at_reflexivity :
    (nativeBetaIdentity oldMotive).type = domain.code.name := by
  let earlier := native domain chosenPoint domain chosenPoint
  change reflect.thenMap earlier.reading.data.code = _
  exact (congrArg reflect.thenMap (earlier.reading.code_exact.trans (congrArg Term.name earlier.sameCode))).trans
    (SignatureKaposiKovacsDisplayedDerivedJ.motive_method_code domain chosenPoint domain)

private theorem domain_reflects :
    reflect.thenMap domainInMotive.code.name = domain.code.name :=
  (congrArg reflect.thenMap opened_domain_name).trans
    (Map.equal_of_apply_eq fun entry => congrArg domain.code.name.apply (outer.refl_over entry))

theorem old_beta_lower :
    ((nativeBetaIdentity oldMotive).line.endpoint false).thenMap (universeRead (nativeBetaIdentity oldMotive).type) =
      memberRead (call chosenPoint).reading.ordinaryMember := by
  have earlier := native_at_reflexivity chosenPoint
  have eliminates : (call chosenPoint).result.expression.compile.code.execute =
      oldMotive.decoded.motive.betaLine.endpoint false :=
    (call chosenPoint).result.expression.compile.exactName.trans
      (congrArg (fun args : Arguments outer => args.identity.thenMap oldMotive.decoded.motive.eliminateMap) earlier)
  exact (native_beta_endpoints oldMotive false).trans
    ((congrArg (fun map => map.thenMap (universeRead oldMotive.code)) eliminates.symm).trans
      (call_value domain chosenPoint domain chosenPoint (call chosenPoint)))

theorem old_beta_upper :
    ((nativeBetaIdentity oldMotive).line.endpoint true).thenMap (universeRead (nativeBetaIdentity oldMotive).type) =
      memberRead chosenPoint.member :=
  (native_beta_endpoints oldMotive true).trans
    ((native_method_chart (native domain chosenPoint domain chosenPoint).reading observedPoint).trans
      (member_lift_reads domain observedPoint chosenPoint).symm)

theorem beta_identity_specializes :
    (nestedIdentity start nextCall).substitute reflect = nativeBetaIdentity oldMotive := by
  apply MemberIdentity.eq_of_endpoints (domain_reflects.trans beta_type_at_reflexivity.symm)
  · exact ((nestedIdentity start nextCall).substitute_endpoint reflect false).trans
      ((congrArg reflect.thenMap (decoded_member_cast nextCall.code_eq nextCall.reading.ordinaryMember)).trans
        ((reflexive_kernel_read start nextCall).trans old_beta_lower.symm))
  · exact ((nestedIdentity start nextCall).substitute_endpoint reflect true).trans
      ((SignatureKaposiKovacsDisplayedGeneralMotiveIdentityExample.opened_endpoint_specializes).trans old_beta_upper.symm)

open SignatureKaposiKovacsDisplayedTermIdentity (BasedRead)
open SignatureKaposiKovacsDisplayedRecursiveJ.Example (state tracked_beta_member)
open SignatureKaposiKovacsDisplayedNestedMemberMotiveExample (scoped_nested_identity_motive)

/-- The method for the outer motive is the inner propositional beta
proof in the original context. -/
def actualMethod : Reading host erase betaSource := betaResult chosenPoint

theorem actual_method_reads : state.accepted.memberExpression betaSource = some actualMethod :=
  tracked_beta_member chosenPoint chosen_point_reads

private theorem method_ordinary_type : actualMethod.ordinaryCode = oldMotive.betaCode := rfl

theorem actual_native_motive_specialization :
    ∃ code : Term current.total russellUniverse.{0},
      RawTerm.code host current sourceAtMotive = some code ∧
        actualMethod.ordinaryCode = reflect.thenMap code.name := by
  obtain ⟨left, inner, _⟩ := checked_call_exists
  let bodyIdentity := nestedIdentity left inner
  refine ⟨Term.named bodyIdentity.code, outer_identity_reads left inner, ?_⟩
  exact method_ordinary_type.trans ((native_beta_code oldMotive).trans
    ((congrArg MemberIdentity.code (beta_identity_specializes left inner)).symm.trans (bodyIdentity.substitute_code reflect)))

/-- Any accepted displayed readings of the written motive and method
share the original exact reflexive ordinary code. -/
theorem native_identity_method_compatibility
    (body : CheckedCode host (scope := current) currentErase sourceAtMotive)
    (method : Reading host erase betaSource) :
    method.ordinaryCode = reflect.thenMap body.code.name := by
  obtain ⟨code, found, same⟩ := actual_native_motive_specialization
  have bodyEq : body.code = code := Option.some.inj (body.checked.symm.trans found)
  have lexicalEq := Option.some.inj (actualMethod.checked.symm.trans method.checked)
  have erased := actualMethod.erases.symm.trans ((congrArg Value.eraseCore lexicalEq).trans method.erases)
  have methodEq : method.ordinaryCode = actualMethod.ordinaryCode :=
    (Synthesized.member.inj (Option.some.inj erased)).1.symm
  exact methodEq.trans (same.trans (congrArg (fun term => reflect.thenMap term.name) bodyEq.symm))

def outerBetaSource : RawTerm := .memberBeta (.variable 1) (.variable 0) sourceAtMotive betaSource

private def selectedMotive {read : Option (CheckedCode host (scope := current) currentErase sourceAtMotive)}
    {body : CheckedCode host (scope := current) currentErase sourceAtMotive} (_ : read = some body) :
    CheckedCode host (scope := current) currentErase sourceAtMotive := body

/-- The actual displayed motive retained by the nested evaluator. -/
def actualBody : CheckedCode host (scope := current) currentErase sourceAtMotive :=
  selectedMotive (scoped_nested_identity_motive 0)

private theorem native_outer_motive_exists :
    Nonempty (BasedRead host previous outer sourceAtMotive betaSource) := by
  let input := Synthesized.member actualMethod.ordinaryCode actualMethod.ordinaryMember
  have compatible : SignatureSurface.Binding.MethodPremise host.identity outer actualBody.code input :=
    native_identity_method_compatibility actualBody actualMethod
  obtain ⟨⟨data, body, method⟩, prepared⟩ :=
    (SignatureSurface.Binding.motive_succeeds host.identity outer actualBody.code input).mpr compatible
  have actual : (RawTerm.elaborate host previous betaSource).bind Value.eraseCore = some input :=
    Option.bind_eq_some_iff.mpr ⟨actualMethod.lexical, actualMethod.checked, actualMethod.erases⟩
  exact ⟨⟨actualBody.code, actualBody.checked, input, actual, data, body, method, prepared⟩⟩

def actualOuterMotive : BasedRead host previous outer sourceAtMotive betaSource :=
  Classical.choice native_outer_motive_exists

/-- Both raw readbacks are used by the native outer computation. The
method is the written inner beta proof at the specialized motive. -/
def actualOuterBeta : CoreRead host previous outerBetaSource :=
  CoreRead.memberBeta domain.checked chosenPoint.reads actualOuterMotive

theorem actual_outer_beta_accepts :
    RawTerm.elaborate host previous outerBetaSource =
      some (.core (.member actualOuterBeta.code actualOuterBeta.member)) :=
  actualOuterBeta.checked

end Actual

end

end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedMemberJNativeSpecialization
