import CubicalSignatureKaposiKovacsDisplayedDerivedMember
import CubicalSignatureKaposiKovacsDisplayedTermIdentity

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedDerivedJ

open SignatureIdentityCompiler (Context Binder MotiveJudgement)
open SignatureSurface (Term MemberAt Synthesized)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsSyntax
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode CodeWitness ScopeWeakening)
open SignatureKaposiKovacsDisplayedSmallIdentity (LiftedMember relativeAmbient relativePredicate memberInPrefix
  memberInPrefix_parameter memberInPrefix_original readRelativeMember)
open SignatureKaposiKovacsDisplayedTermIdentity (BasedRead readBased memberBeta_replay)
open SignatureKaposiKovacsDisplayedRulesJ (liftedPointed pointedProjection JointMotive jointMethod MotiveDisplay)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open BasedIdentity
open BoundSides (CubeSub)

universe u

variable {host : Host.{u}} {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total}
  {pointCode rawPoint rawMethod : RawTerm} {index : Nat}
  (domain : CheckedCode host over pointCode)
  (point : LiftedMember over domain.code domain.witness host rawPoint)
  (resultCode : CheckedCode host over (.variable index))
  (method : LiftedMember over resultCode.code resultCode.witness host rawMethod)

abbrev binder := Binder.members domain.code.name point.member.term.name point.member.atParameter

private noncomputable abbrev weakening := ScopeWeakening.motive scope (binder domain point)

noncomputable def motiveCode : Term (binder domain point).scope russellUniverse.{u} :=
  Classical.choose ((weakening domain point).variable_code resultCode.checked)

theorem motive_reads :
    RawTerm.code host (scope.underMotive (binder domain point)) (.variable (index + 2)) =
      some (motiveCode domain point resultCode) :=
  (Classical.choose_spec ((weakening domain point).variable_code resultCode.checked)).1

theorem motive_name :
    (motiveCode domain point resultCode).name = (binder domain point).forget.thenMap resultCode.code.name :=
  (Classical.choose_spec ((weakening domain point).variable_code resultCode.checked)).2

theorem motive_method_code :
    (binder domain point).refl.thenMap (motiveCode domain point resultCode).name = resultCode.code.name := by
  rw [motive_name]
  exact Map.equal_of_apply_eq fun _ => rfl

private theorem native_member {target : Map scope.total russellUniverse.{u}}
    (sameType : resultCode.code.name = target) :
    ∃ (actual : Map scope.total russellUniverse.{u}) (supplied : MemberAt actual),
      (RawTerm.elaborate host scope rawMethod).bind Value.eraseCore = some (.member actual supplied) ∧
        host.identity.member (expected := target) supplied = some (sameType ▸ method.member) := by
  subst target
  obtain ⟨value, observed, valueAt⟩ := Option.bind_eq_some_iff.mp method.reads
  unfold Host.atMember at valueAt
  cases erased : value.eraseCore with
  | none => simp [erased] at valueAt
  | some source =>
    cases source with
    | code _ => simp [erased] at valueAt
    | codePath _ _ => simp [erased] at valueAt
    | member actual supplied =>
      exact ⟨actual, supplied, Option.bind_eq_some_iff.mpr ⟨value, observed, erased⟩, by simpa [erased] using valueAt⟩

/-- The reader sees a genuine shifted de Bruijn variable for the
motive and independently checks the compiled method against it. -/
structure Native where
  reading : BasedRead host scope (binder domain point) (.variable (index+2)) rawMethod
  sameCode : reading.code = motiveCode domain point resultCode
  actual : Map scope.total russellUniverse.{u}
  supplied : MemberAt actual
  original : reading.method = .member actual supplied
  converted : host.identity.member (expected := (binder domain point).refl.thenMap reading.code.name) supplied =
    some ((show resultCode.code.name = (binder domain point).refl.thenMap reading.code.name from
      (motive_method_code domain point resultCode).symm.trans (congrArg (fun code : Term (binder domain point).scope russellUniverse.{u} =>
        (binder domain point).refl.thenMap code.name) sameCode.symm)) ▸ method.member)

private theorem native_exists : Nonempty (Native domain point resultCode method) := by
  let name := motiveCode domain point resultCode
  obtain ⟨actual, supplied, suppliedAt, converted⟩ :=
    native_member resultCode method (motive_method_code domain point resultCode).symm
  have fits : SignatureSurface.Binding.MethodPremise host.identity (binder domain point) name (.member actual supplied) :=
    (host.identity.member_exists supplied).mp ⟨_, converted⟩
  obtain ⟨⟨data, body, typed⟩, prepared⟩ :=
    (SignatureSurface.Binding.motive_succeeds host.identity (binder domain point) name (.member actual supplied)).mpr fits
  exact ⟨⟨⟨name, motive_reads domain point resultCode, .member actual supplied, suppliedAt, data, body, typed, prepared⟩,
    rfl, actual, supplied, rfl, converted⟩⟩

noncomputable def native : Native domain point resultCode method :=
  Classical.choice (native_exists domain point resultCode method)

theorem native_based_reads :
    readBased host scope (binder domain point) (.variable (index+2)) rawMethod =
      some (native domain point resultCode method).reading :=
  (native domain point resultCode method).reading.replay

theorem native_beta_reads :
    let reading := (native domain point resultCode method).reading
    RawTerm.elaborate host scope (.memberBeta pointCode rawPoint (.variable (index+2)) rawMethod) =
      some (.core (SignatureSurface.Binding.beta reading.data reading.body reading.converted)) :=
  memberBeta_replay domain.checked point.reads (native domain point resultCode method).reading

section RelativeBinder

/-- The original pointed code pulled to the actual displayed prefix. -/
def relativePointed : PointedFamily.{u+1,u+1} P where
  total := (relativeAmbient over domain.code).family.total
  over := (relativeAmbient over domain.code).family.projection
  point := memberInPrefix over domain.code point.member
  atPoint := memberInPrefix_parameter over domain.code point.member

def relativePointedMap : PointedMap (relativePointed domain point) (binder domain point).pointed over :=
  ⟨(Russell.decodeFibrant domain.code.name).family.reindexFamilyMap over,
    memberInPrefix_original over domain.code point.member⟩

noncomputable abbrev pointPredicate := relativePredicate over domain.code domain.witness

private theorem liftAt {d : Nat} (parameter : P.At d) :
    (pointPredicate domain).family.projection.apply (point.lift.apply parameter) =
      (relativePointed domain point).point.apply parameter :=
  congrArg (fun map => map.apply parameter) point.projects

noncomputable abbrev displayedPointed :=
  liftedPointed (relativePointed domain point) (pointPredicate domain) point.lift (liftAt domain point)

noncomputable abbrev displayedPointedMap :=
  pointedProjection (relativePointed domain point) (pointPredicate domain) point.lift (liftAt domain point)

private theorem pointed_parameter {d : Nat} (entry : (relativePointed domain point).Based d) :
    (binder domain point).forget.apply ((relativePointedMap domain point).basedMap.apply entry) =
      over.apply entry.parameter := rfl

end RelativeBinder

section RelativeMotive

variable (reading : Native domain point resultCode method)

abbrev originalMotive := reading.reading.data.decoded.motive

/-- Reindex the exact chosen native motive along the map of based
contexts induced by the displayed record's projection. -/
def relativeMotive : Motive.{u+1,u+1,u+1} (relativePointed domain point) where
  total := (originalMotive domain point resultCode method reading).over.pullback (relativePointedMap domain point).basedMap
  over := (originalMotive domain point resultCode method reading).over.pullbackProjection
    (relativePointedMap domain point).basedMap
  kan := ((originalMotive domain point resultCode method reading).over.pullbackLift
    (relativePointedMap domain point).basedMap).liftKan (originalMotive domain point resultCode method reading).kan
  method := {
    apply parameter := ⟨((relativePointed domain point).reflValue parameter,
      (originalMotive domain point resultCode method reading).method.apply (over.apply parameter)),
      ((originalMotive domain point resultCode method reading).atMethod _).trans
        ((relativePointedMap domain point).refl parameter).symm⟩
    natural parameter sub := Subtype.ext (Prod.ext ((relativePointed domain point).reflexivity.natural parameter sub)
      (((originalMotive domain point resultCode method reading).method.natural (over.apply parameter) sub).trans
        (congrArg (originalMotive domain point resultCode method reading).method.apply
          (over.natural parameter sub)))) }
  atMethod _ := rfl

def relativeMotiveMap :
    MotiveMap (relativePointedMap domain point) (relativeMotive domain point resultCode method reading)
      (originalMotive domain point resultCode method reading) :=
  ⟨(originalMotive domain point resultCode method reading).over.pullbackFamilyMap (relativePointedMap domain point).basedMap,
    ((originalMotive domain point resultCode method reading).over.pullbackLift
      (relativePointedMap domain point).basedMap).liftKan_preserves (originalMotive domain point resultCode method reading).kan,
    fun _ => rfl⟩

theorem originalMotive_name :
    reading.reading.data.code = (binder domain point).forget.thenMap resultCode.code.name :=
  reading.reading.code_exact.trans
    ((congrArg Term.name reading.sameCode).trans (motive_name domain point resultCode))

private theorem decode_reindex {X Y : Context.{u}} (change : Map X Y) (code : Map Y russellUniverse.{u}) :
    (Russell.decodeFibrant code).reindex change = Russell.decodeFibrant (change.thenMap code) :=
  (⟨Russell.decoded, Russell.decodedKan⟩ : Fibrant.{u+1,u} russellUniverse.{u}).reindex_compose code change

private theorem castMember_universal {X : Context.{u}} {first next : Map X russellUniverse.{u}}
    (same : first = next) (member : MemberAt first) :
    (show MemberAt next from same ▸ member).term.name.thenMap (Russell.decoded.reindexFamilyMap next).value =
      member.term.name.thenMap (Russell.decoded.reindexFamilyMap first).value := by
  cases same
  rfl

theorem realizedMember_universal {X Y : Context.{u}} (change : Map X Y) (code : Map Y russellUniverse.{u}) :
    ((Russell.decodeFibrant code).family.realizedMap change (congrArg Fibrant.family (decode_reindex change code))).value.thenMap
      (Russell.decoded.reindexFamilyMap code).value =
      (Russell.decoded.reindexFamilyMap (change.thenMap code)).value := by
  apply Map.equal_of_apply_eq
  intro d value
  let agreement := congrArg Fibrant.family (decode_reindex change code)
  let compare := (Russell.decodeFibrant code).family.realizedMap change agreement
  exact Sigma.ext (congrArg code.apply (compare.over value))
    ((Russell.decodeFibrant code).family.realizedMap_value change agreement value)

private theorem preparedMethod_universal {Γ : Context.{u}} {bound : Binder Γ}
    {code : Term bound.scope russellUniverse.{u}} {actual : Map Γ russellUniverse.{u}} {input : MemberAt actual}
    {checked : MemberAt (bound.refl.thenMap code.name)} {data : MotiveJudgement bound}
    {body : SignatureIdentityCompiler.Expr data.code} {converted : SignatureIdentityCompiler.Expr data.method}
    (accepted : host.identity.member input = some checked)
    (prepared : SignatureSurface.Binding.motive host.identity bound code (.member actual input) =
      some ⟨data, body, converted⟩) :
    data.method.thenMap (Russell.decoded.reindexFamilyMap data.code).value =
      checked.term.name.thenMap (Russell.decoded.reindexFamilyMap (bound.refl.thenMap code.name)).value := by
  unfold SignatureSurface.Binding.motive at prepared
  change (host.identity.member (expected := bound.refl.thenMap code.name) input).bind _ = _ at prepared
  rw [accepted, Option.bind_some] at prepared
  cases Option.some.inj prepared
  exact congrArg checked.term.name.thenMap (realizedMember_universal bound.refl code.name)

/-- Erasing the checked method from the native motive recovers the
original typed method with its full Russell-universe member. -/
theorem originalMotive_method :
    reading.reading.data.method.thenMap (Russell.decoded.reindexFamilyMap reading.reading.data.code).value =
      method.member.term.name.thenMap (Russell.decoded.reindexFamilyMap resultCode.code.name).value := by
  have prepared := reading.reading.prepared
  rw [reading.original] at prepared
  exact (preparedMethod_universal reading.converted prepared).trans (castMember_universal _ method.member)

noncomputable abbrev joint :=
  JointMotive (relativePointed domain point) (pointPredicate domain) point.lift (liftAt domain point)
    (relativeMotive domain point resultCode method reading)

noncomputable def jointParameter : Map (joint domain point resultCode method reading) P :=
  ⟨fun input => input.val.1.parameter, fun _ _ => rfl⟩

noncomputable def jointNativeValue :
    Map (joint domain point resultCode method reading) (originalMotive domain point resultCode method reading).total :=
  ((relativeMotive domain point resultCode method reading).over.pullbackForget
    (displayedPointedMap domain point).basedMap).thenMap (relativeMotiveMap domain point resultCode method reading).values.value

noncomputable def jointNativeMember :
    Map (joint domain point resultCode method reading) Russell.decoded.{u}.total :=
  (jointNativeValue domain point resultCode method reading).thenMap
    (Russell.decoded.reindexFamilyMap reading.reading.data.code).value

theorem jointNativeMember_over :
    (jointNativeMember domain point resultCode method reading).thenMap Russell.decoded.projection =
      (jointParameter domain point resultCode method reading).thenMap (over.thenMap resultCode.code.name) := by
  apply Map.equal_of_apply_eq
  intro d input
  have nativeOver := input.val.2.property
  have displayOver := input.property
  have exactCode := congrArg (fun map => map.apply (input.val.2.val.2).1)
    (originalMotive_name domain point resultCode method reading)
  exact exactCode.trans (congrArg (fun base => resultCode.code.name.apply ((binder domain point).forget.apply base))
    (nativeOver.trans (congrArg (relativePointedMap domain point).basedMap.apply displayOver)))

noncomputable def motivePredicateCode : Map (joint domain point resultCode method reading) russellUniverse.{u} :=
  resultCode.witness.apply (jointParameter domain point resultCode method reading)
    (jointNativeMember domain point resultCode method reading) (jointNativeMember_over domain point resultCode method reading)

/-- The motive's body predicate is computed from its referenced old
code and the generic decoded result in the lifted motive context. -/
noncomputable def motivePredicate : Fibrant.{u+1,u} (joint domain point resultCode method reading) :=
  Russell.decodeFibrant (motivePredicateCode domain point resultCode method reading)

noncomputable abbrev atReflexivity :=
  jointMethod (relativePointed domain point) (pointPredicate domain) point.lift (liftAt domain point)
    (relativeMotive domain point resultCode method reading)

theorem motive_method_native_member :
    (atReflexivity domain point resultCode method reading).thenMap (jointNativeMember domain point resultCode method reading) =
      (memberInPrefix over resultCode.code method.member).thenMap (readRelativeMember over resultCode.code) := by
  apply Map.equal_of_apply_eq
  intro d parameter
  exact (congrArg (fun map => map.apply (over.apply parameter))
    (originalMotive_method domain point resultCode method reading)).trans
    (congrArg (Russell.decoded.reindexFamilyMap resultCode.code.name).value.apply
      (memberInPrefix_original over resultCode.code method.member parameter)).symm

private theorem apply_agrees {X Y : Context.{u}} {actual : Map Y russellUniverse.{u}} (witness : CodeWitness actual)
    {old new : Map X Y} {before after : Map X Russell.decoded.{u}.total}
    (sameBase : old = new) (sameMember : before = after)
    (overOld : before.thenMap Russell.decoded.projection = old.thenMap actual)
    (overNew : after.thenMap Russell.decoded.projection = new.thenMap actual) :
    witness.apply old before overOld = witness.apply new after overNew := by
  subst new
  subst after
  rfl

theorem motive_reflexive_code :
    (atReflexivity domain point resultCode method reading).thenMap (motivePredicateCode domain point resultCode method reading) =
      (memberInPrefix over resultCode.code method.member).thenMap
        (resultCode.witness.apply (relativeAmbient over resultCode.code).family.projection
          (readRelativeMember over resultCode.code)
          (SignatureKaposiKovacsDisplayedSmallIdentity.readRelativeMember_parameter over resultCode.code)) := by
  let reflexivity := atReflexivity domain point resultCode method reading
  let old := memberInPrefix over resultCode.code method.member
  let right := relativeAmbient over resultCode.code
  let agreement := SignatureKaposiKovacsDisplayedSmallIdentity.readRelativeMember_parameter over resultCode.code
  have parameter : reflexivity.thenMap (jointParameter domain point resultCode method reading) =
      old.thenMap right.family.projection :=
    Map.equal_of_apply_eq fun value => (memberInPrefix_parameter over resultCode.code method.member value).symm
  have original := resultCode.witness.apply_substitute reflexivity (jointParameter domain point resultCode method reading)
    (jointNativeMember domain point resultCode method reading) (jointNativeMember_over domain point resultCode method reading)
  have checked := resultCode.witness.apply_substitute old right.family.projection (readRelativeMember over resultCode.code) agreement
  have members := motive_method_native_member domain point resultCode method reading
  exact original.symm.trans ((apply_agrees resultCode.witness parameter members _ _).trans checked)

theorem motive_reflexive_family :
    (motivePredicate domain point resultCode method reading).reindex (atReflexivity domain point resultCode method reading) =
      (relativePredicate over resultCode.code resultCode.witness).reindex (memberInPrefix over resultCode.code method.member) :=
  (decode_reindex _ _).trans ((congrArg Russell.decodeFibrant
    (motive_reflexive_code domain point resultCode method reading)).trans (decode_reindex _ _).symm)

private theorem castTotal_over {X Y : Context.{u}} {A B : Fibrant.{u+1,u} Y} (same : A = B)
    (value : Map X A.family.total) :
    (show Map X B.family.total from same ▸ value).thenMap B.family.projection = value.thenMap A.family.projection := by
  cases same
  rfl

private noncomputable def oldMethodSection :
    Map P ((relativePredicate over resultCode.code resultCode.witness).reindex
      (memberInPrefix over resultCode.code method.member)).family.total :=
  liftMap ((relativePredicate over resultCode.code resultCode.witness).family.reindexLift
    (memberInPrefix over resultCode.code method.member)) (Map.identityMap P) method.lift
    (fun entry => congrArg (fun map => map.apply entry) method.projects)

private theorem oldMethodSection_projects :
    (oldMethodSection resultCode method).thenMap ((relativePredicate over resultCode.code resultCode.witness).reindex
      (memberInPrefix over resultCode.code method.member)).family.projection = Map.identityMap P := by
  apply Map.equal_of_apply_eq
  intro d entry
  exact ((relativePredicate over resultCode.code resultCode.witness).family.reindexLift
    (memberInPrefix over resultCode.code method.member)).lift_parameter entry (method.lift.apply entry)
      (congrArg (fun map => map.apply entry) method.projects)

private noncomputable def methodSection :
    Map P ((motivePredicate domain point resultCode method reading).reindex
      (atReflexivity domain point resultCode method reading)).family.total :=
  (motive_reflexive_family domain point resultCode method reading).symm ▸ oldMethodSection resultCode method

/-- The method in the joint motive is constructed from the actual
displayed method of the source, with its checked reflexivity type. -/
noncomputable def methodWitness : Map P (motivePredicate domain point resultCode method reading).family.total :=
  (methodSection domain point resultCode method reading).thenMap
    ((motivePredicate domain point resultCode method reading).family.reindexFamilyMap
      (atReflexivity domain point resultCode method reading)).value

theorem methodWitness_projects :
    (methodWitness domain point resultCode method reading).thenMap (motivePredicate domain point resultCode method reading).family.projection =
      atReflexivity domain point resultCode method reading := by
  have atParameter := (castTotal_over (motive_reflexive_family domain point resultCode method reading).symm
    (oldMethodSection resultCode method)).trans (oldMethodSection_projects resultCode method)
  apply Map.equal_of_apply_eq
  intro d entry
  let reflexivity := atReflexivity domain point resultCode method reading
  let value := (methodSection domain point resultCode method reading).apply entry
  exact (((motivePredicate domain point resultCode method reading).family.reindexFamilyMap reflexivity).over value).trans
    (congrArg reflexivity.apply (congrArg (fun map => map.apply entry) atParameter))

/-- The method inserted in the joint context retains the actual
displayed member even when the defining family is reindexed and cast. -/
theorem methodWitness_payload {d : Nat} (entry : P.At d) :
    HEq ((methodWitness domain point resultCode method reading).apply entry).2
      (method.lift.apply entry).2 := by
  have cast_payload {A B : Fibrant.{u+1,u} P} (same : A = B) (value : Map P A.family.total) :
      HEq ((show Map P B.family.total from same ▸ value).apply entry).2 (value.apply entry).2 := by
    cases same
    rfl
  let family := (relativePredicate over resultCode.code resultCode.witness).family
  let member := memberInPrefix over resultCode.code method.member
  let chosen := method.lift.apply entry
  have reads := (family.reindexLift member).lift_value entry chosen
    (congrArg (fun map => map.apply entry) method.projects)
  change HEq ((methodSection domain point resultCode method reading).apply entry).2 (method.lift.apply entry).2
  exact (cast_payload (motive_reflexive_family domain point resultCode method reading).symm
    (oldMethodSection resultCode method)).trans (Sigma.mk.inj reads).2

noncomputable def displayedMotive :
    MotiveDisplay (relativePointed domain point) (pointPredicate domain) point.lift (liftAt domain point)
      (relativeMotive domain point resultCode method reading) :=
  ⟨motivePredicate domain point resultCode method reading, methodWitness domain point resultCode method reading,
    fun entry => congrArg (fun map => map.apply entry) (methodWitness_projects domain point resultCode method reading)⟩

noncomputable abbrev totalMotive :=
  (displayedMotive domain point resultCode method reading).totalMotive

noncomputable abbrev eraseMotive :=
  (displayedMotive domain point resultCode method reading).motiveProjection

/-- A full displayed computation path, natural in the actual
displayed prefix and calculated using the chosen Kan operations. -/
noncomputable def displayedBeta : Map P (totalMotive domain point resultCode method reading).betaLine.displayed.total where
  apply entry := ⟨entry, (totalMotive domain point resultCode method reading).betaMember entry⟩
  natural entry sub := Sigma.ext rfl (PathLine.Member.heq_value rfl
    ((totalMotive domain point resultCode method reading).beta_natural entry sub))

theorem displayedBeta_projects {d : Nat} (entry : P.At d) :
    let value := ((displayedBeta domain point resultCode method reading).apply entry).2.value
    (relativeMotiveMap domain point resultCode method reading).values.value.apply
      ((eraseMotive domain point resultCode method reading).values.value.apply value) =
      reading.reading.data.betaLineValue (reading.reading.data.computation.apply (over.apply entry)) :=
  (congrArg (relativeMotiveMap domain point resultCode method reading).values.value.apply
    ((eraseMotive domain point resultCode method reading).beta entry)).trans
    (((relativeMotiveMap domain point resultCode method reading).beta entry).trans
      (reading.reading.data.computation_line (over.apply entry)).symm)

theorem displayedBeta_faces {d : Nat} (entry : P.At d) :
    let displayed := totalMotive domain point resultCode method reading
    let value := ((displayedBeta domain point resultCode method reading).apply entry).2.value
    displayed.total.restrict value (CubeSub.close false) = displayed.eliminate ((displayedPointed domain point).reflValue entry) ∧
    displayed.total.restrict value (CubeSub.close true) = (methodWitness domain point resultCode method reading).apply entry :=
  ⟨(totalMotive domain point resultCode method reading).beta_lower entry,
    (totalMotive domain point resultCode method reading).beta_upper entry⟩

theorem displayedBeta_substitution {Q : Context.{u}} (change : Map Q P) {d : Nat} (entry : Q.At d) :
    let displayed := totalMotive domain point resultCode method reading
    let value := (displayed.reindexMap change).values.value.apply ((displayed.reindex change).beta entry)
    (relativeMotiveMap domain point resultCode method reading).values.value.apply
      ((eraseMotive domain point resultCode method reading).values.value.apply value) =
      reading.reading.data.betaLineValue (reading.reading.data.computation.apply ((change.thenMap over).apply entry)) :=
  (congrArg (fun value => (relativeMotiveMap domain point resultCode method reading).values.value.apply
    ((eraseMotive domain point resultCode method reading).values.value.apply value))
    ((totalMotive domain point resultCode method reading).beta_reindex change entry)).trans
    (displayedBeta_projects domain point resultCode method reading (change.apply entry))

end RelativeMotive

section CompiledMethod

open SignatureKaposiKovacsDisplayedDerivedMember (Derived formation fieldScope)
open SignatureKaposiKovacsDisplayedLocalCompiler (Step)
open SignatureKaposiKovacsDisplayedTelescope (fieldErase)

variable {earlier : CheckedCode host over (.variable index)}
  {field : Step (host := host) (formation earlier) over}
  (found : Derived earlier field)

def boundBetaSource (index : Nat) : RawTerm :=
  .memberBeta (.variable (index+1)) (.variable 0) (.variable ((index+1)+2)) (.variable 0)

noncomputable abbrev boundReading :=
  native found.weakened found.member found.weakened found.member

/-- Specialize the source-driven construction to the actual point and
method supplied by the newly compiled decoded declaration. -/
theorem boundBeta_reads :
    let reading := (boundReading found).reading
    RawTerm.elaborate host (fieldScope earlier) (boundBetaSource index) =
      some (.core (SignatureSurface.Binding.beta reading.data reading.body reading.converted)) :=
  native_beta_reads found.weakened found.member found.weakened found.member

noncomputable abbrev boundBeta :=
  displayedBeta found.weakened found.member found.weakened found.member (boundReading found)

theorem boundBeta_projects {d : Nat} (entry : field.family.total.At d) :
    let reading := boundReading found
    let value := ((boundBeta found).apply entry).2.value
    (relativeMotiveMap found.weakened found.member found.weakened found.member reading).values.value.apply
      ((eraseMotive found.weakened found.member found.weakened found.member reading).values.value.apply value) =
      reading.reading.data.betaLineValue (reading.reading.data.computation.apply ((fieldErase field.family).apply entry)) :=
  displayedBeta_projects found.weakened found.member found.weakened found.member (boundReading found) entry

end CompiledMethod

end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedDerivedJ
