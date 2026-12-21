import CubicalSignatureKaposiKovacsDisplayedDerivedJ

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedVaryingJ

open SignatureIdentityCompiler (Context Binder MotiveJudgement)
open SignatureSurface (Term MemberAt Synthesized)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsSyntax
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode CodeWitness)
open SignatureKaposiKovacsDisplayedRules (predicatesFor predicateArgumentsFor)
open SignatureKaposiKovacsDisplayedSmallIdentity (LiftedMember relativeAmbient relativePredicate memberInPrefix
  memberInPrefix_original memberInPrefix_parameter readRelativeMember)
open SignatureKaposiKovacsDisplayedTermIdentity (BasedRead readBased codeBeta_replay)
open SignatureKaposiKovacsDisplayedRulesJ (liftedPointed pointedProjection JointMotive jointMethod MotiveDisplay)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open SignatureLargeFormations (Formed)
open BasedIdentity
open BoundSides (CubeSub)

universe u

variable {host : Host.{u}} {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total}
  {codeSource methodSource : RawTerm} (domain : CheckedCode host over codeSource)
  (method : LiftedMember over domain.code domain.witness host methodSource)

abbrev binder := Binder.codes domain.code.name

def motiveSource : RawTerm := .variable 1

def motiveCode : Term (binder domain).scope russellUniverse.{u} :=
  Term.named ((SignatureLexical.boundCodeLine domain.code.name).endpoint true)

theorem motive_reads :
    RawTerm.code host (scope.underMotive (binder domain)) motiveSource = some (motiveCode domain) := rfl

theorem motive_endpoint :
    (motiveCode domain).name = (binder domain).endpoint.thenMap
      ⟨fun entry => entry.2, fun _ _ => rfl⟩ :=
  Map.equal_of_apply_eq fun _ => rfl

theorem motive_at_reflexivity :
    (binder domain).refl.thenMap (motiveCode domain).name = domain.code.name := by
  rw [motive_endpoint]
  exact Map.equal_of_apply_eq fun entry => congrArg Sigma.snd ((binder domain).refl_endpoint entry)

private theorem method_read_at {target : Map scope.total russellUniverse.{u}}
    (same : domain.code.name = target) :
    ∃ (actual : Map scope.total russellUniverse.{u}) (supplied : MemberAt actual),
      (RawTerm.elaborate host scope methodSource).bind Value.eraseCore = some (.member actual supplied) ∧
        host.identity.member (expected := target) supplied = some (same ▸ method.member) := by
  subst target
  obtain ⟨value, observed, found⟩ := Option.bind_eq_some_iff.mp method.reads
  unfold Host.atMember at found
  cases erased : value.eraseCore with
  | none => simp [erased] at found
  | some selected =>
    cases selected with
    | code _ => simp [erased] at found
    | codePath _ _ => simp [erased] at found
    | member actual supplied =>
      exact ⟨actual, supplied, Option.bind_eq_some_iff.mpr ⟨value, observed, erased⟩, by simpa [erased] using found⟩

structure Native where
  reading : BasedRead host scope (binder domain) motiveSource methodSource
  motive_exact : reading.code = motiveCode domain
  actual : Map scope.total russellUniverse.{u}
  supplied : MemberAt actual
  original : reading.method = .member actual supplied
  converted : host.identity.member (expected := (binder domain).refl.thenMap reading.code.name) supplied =
    some ((show domain.code.name = (binder domain).refl.thenMap reading.code.name from
      (motive_at_reflexivity domain).symm.trans (congrArg (fun code : Term (binder domain).scope russellUniverse.{u} =>
        (binder domain).refl.thenMap code.name) motive_exact.symm)) ▸ method.member)

private theorem native_exists : Nonempty (Native domain method) := by
  let name := motiveCode domain
  obtain ⟨actual, supplied, found, checked⟩ := method_read_at domain method (motive_at_reflexivity domain).symm
  have fits : SignatureSurface.Binding.MethodPremise host.identity (binder domain) name (.member actual supplied) :=
    (host.identity.member_exists supplied).mp ⟨_, checked⟩
  obtain ⟨⟨data, body, typed⟩, prepared⟩ :=
    (SignatureSurface.Binding.motive_succeeds host.identity (binder domain) name (.member actual supplied)).mpr fits
  exact ⟨⟨⟨name, motive_reads domain, .member actual supplied, found, data, body, typed, prepared⟩,
    rfl, actual, supplied, rfl, checked⟩⟩

noncomputable def native : Native domain method := Classical.choice (native_exists domain method)

theorem native_binder_reads :
    readBased host scope (binder domain) motiveSource methodSource = some (native domain method).reading :=
  (native domain method).reading.replay

theorem native_beta_reads :
    let reading := (native domain method).reading
    RawTerm.elaborate host scope (.codeBeta codeSource motiveSource methodSource) =
      some (.core (SignatureSurface.Binding.beta reading.data reading.body reading.converted)) :=
  codeBeta_replay domain.checked (native domain method).reading

section UniversalPredicates

noncomputable abbrev universal : Fibrant.{u+1,u} russellUniverse.{u} :=
  ⟨Russell.decoded, Russell.decodedKan⟩

noncomputable abbrev universalPredicates : Fibrant.{u+1,u+1} russellUniverse.{u} :=
  (universal.{u}).pi (Formed.universeFamily (universal.{u}).family.total)

variable {X : Context.{u}} (code : Map X russellUniverse.{u})

private abbrev codeElements := Russell.decodeFibrant code

private noncomputable def universeFunctionMap :
    FamilyMap (Formed.universeFamily (codeElements code).family.total).family.projection
      (Formed.universeFamily (universal.{u}).family.total).family.projection
      (Russell.decoded.reindexFamilyMap code).value where
  value := ⟨fun value => ⟨(Russell.decoded.reindexFamilyMap code).value.apply value.1, value.2⟩,
    fun value sub => Sigma.ext ((Russell.decoded.reindexFamilyMap code).value.natural value.1 sub) (heq_of_eq rfl)⟩
  over _ := rfl

/-- Transport predicates on a concrete code to the universal
predicate presheaf, preserving their evaluation on actual elements. -/
noncomputable def promote :
    FamilyMap (predicatesFor code).family.projection (universalPredicates.{u}).family.projection code :=
  DependentProduct.productMap (Russell.decoded.reindexFamilyMap code) (universeFunctionMap code)
    (Russell.decoded.reindexLift code)

theorem promote_evaluation {d : Nat} (predicate : (predicatesFor code).family.total.At d)
    (arg : (codeElements code).family.total.At d) (agrees : arg.1 = predicate.1) :
    (DependentProduct.evaluate ((promote code).value.apply predicate)
      ((Russell.decoded.reindexFamilyMap code).value.apply arg) (congrArg code.apply agrees)).2 =
      (DependentProduct.evaluate predicate arg agrees).2 :=
  (congrArg Sigma.snd (DependentProduct.productMap_evaluate (Russell.decoded.reindexFamilyMap code)
    (universeFunctionMap code) (Russell.decoded.reindexLift code) predicate arg agrees
      (congrArg code.apply agrees))).symm

noncomputable def evaluateUniversal {Y : Context.{u}}
    (predicate : Map Y (universalPredicates.{u}).family.total) (member : Map Y Russell.decoded.{u}.total)
    (agreement : member.thenMap Russell.decoded.projection = predicate.thenMap (universalPredicates.{u}).family.projection) :
    Map Y russellUniverse.{u} where
  apply x := (DependentProduct.evaluate (predicate.apply x) (member.apply x) (congrArg (fun map => map.apply x) agreement)).2
  natural x sub := by
    let change := congrArg (fun map => map.apply x) agreement
    have pulled := (Russell.decoded.projection.natural (member.apply x) sub).symm.trans
      (congrArg (fun code => russellUniverse.restrict code sub) change)
    have evaluates := DependentProduct.evaluate_natural (predicate.apply x) (member.apply x) change sub pulled
    have exact := DependentProduct.evaluate_eq (a := Russell.decoded.projection)
      (b := (Formed.universeFamily (universal.{u}).family.total).family.projection)
      (predicate.natural x sub) (member.natural x sub) pulled
      (congrArg (fun map => map.apply (Y.restrict x sub)) agreement)
    exact congrArg Sigma.snd (evaluates.trans exact)

theorem evaluateUniversal_promote {Y Z : Context.{u}} {actual : Map Y russellUniverse.{u}}
    (witness : CodeWitness actual) (parameter : Map Z Y) (member : Map Z Russell.decoded.{u}.total)
    (agrees : member.thenMap Russell.decoded.projection = parameter.thenMap actual) :
    evaluateUniversal (parameter.thenMap (witness.predicate.thenMap (promote witness.code).value)) member
      (agrees.trans (congrArg parameter.thenMap witness.over.symm)) = witness.apply parameter member agrees := by
  apply Map.equal_of_apply_eq
  intro d x
  let prepared := (witness.argument parameter member agrees).apply x
  let decoded := ((codeElements witness.code).family.reindexFamilyMap (predicatesFor witness.code).family.projection).value
  have exactMember := congrArg (fun map => map.apply x) (witness.argument_reads parameter member agrees)
  have lifted := promote_evaluation witness.code prepared.1 (decoded.apply prepared) rfl
  have atFirst : Russell.decoded.projection.apply ((Russell.decoded.reindexFamilyMap witness.code).value.apply (decoded.apply prepared)) =
      ((promote witness.code).value.apply prepared.1).1 := rfl
  have atNext : Russell.decoded.projection.apply (member.apply x) = ((promote witness.code).value.apply prepared.1).1 :=
    (congrArg Russell.decoded.projection.apply exactMember).symm.trans atFirst
  have evaluated := DependentProduct.evaluate_eq (a := Russell.decoded.projection)
    (b := (Formed.universeFamily (universal.{u}).family.total).family.projection)
    (first := ((promote witness.code).value.apply prepared.1)) (next := ((promote witness.code).value.apply prepared.1))
    rfl exactMember atFirst atNext
  exact (congrArg Sigma.snd evaluated).symm.trans lifted

end UniversalPredicates

section DisplayedCodeBinder

abbrev relativePointed : PointedFamily.{u+1,u+1} P :=
  PointedFamily.forCodes (over.thenMap domain.code.name)

def relativePointedMap : PointedMap (relativePointed domain) (binder domain).pointed over where
  values := ⟨⟨fun value => ⟨over.apply value.1, value.2⟩,
    fun value sub => Sigma.ext (over.natural value.1 sub) (heq_of_eq rfl)⟩, fun _ => rfl⟩
  point _ := rfl

def relativeCode : Map (relativePointed domain).total russellUniverse.{u} :=
  ⟨fun value => value.2, fun _ _ => rfl⟩

noncomputable abbrev pointPredicate := (universalPredicates.{u}).reindex (relativeCode domain)

noncomputable def promotedPoint : Map P (universalPredicates.{u}).family.total :=
  domain.witness.predicate.thenMap (promote domain.witness.code).value

private theorem promotedPoint_over {d : Nat} (entry : P.At d) :
    (universalPredicates.{u}).family.projection.apply ((promotedPoint domain).apply entry) =
      (relativeCode domain).apply ((relativePointed domain).point.apply entry) :=
  congrArg (fun map => map.apply entry) domain.witness.over

noncomputable def liftedPoint : Map P (pointPredicate domain).family.total :=
  liftMap ((universalPredicates.{u}).family.reindexLift (relativeCode domain))
    (relativePointed domain).point (promotedPoint domain)
    (promotedPoint_over domain)

theorem liftedPoint_projects {d : Nat} (entry : P.At d) :
    (pointPredicate domain).family.projection.apply ((liftedPoint domain).apply entry) =
      (relativePointed domain).point.apply entry :=
  ((universalPredicates.{u}).family.reindexLift (relativeCode domain)).lift_parameter
    ((relativePointed domain).point.apply entry) ((promotedPoint domain).apply entry) (promotedPoint_over domain entry)

noncomputable def readPointPredicate : Map (pointPredicate domain).family.total (universalPredicates.{u}).family.total :=
  ((universalPredicates.{u}).family.reindexFamilyMap (relativeCode domain)).value

theorem liftedPoint_predicate {d : Nat} (entry : P.At d) :
    (readPointPredicate domain).apply ((liftedPoint domain).apply entry) = (promotedPoint domain).apply entry :=
  ((universalPredicates.{u}).family.reindexLift (relativeCode domain)).lift_value
    ((relativePointed domain).point.apply entry) ((promotedPoint domain).apply entry) (promotedPoint_over domain entry)

noncomputable abbrev displayedPointed :=
  liftedPointed (relativePointed domain) (pointPredicate domain) (liftedPoint domain) (liftedPoint_projects domain)

noncomputable abbrev displayedPointedMap :=
  pointedProjection (relativePointed domain) (pointPredicate domain) (liftedPoint domain) (liftedPoint_projects domain)

noncomputable def liftedEndpoint : Map (displayedPointed domain).based (universalPredicates.{u}).family.total :=
  (displayedPointed domain).endpointMap.thenMap (readPointPredicate domain)

/-- The predicate at the opened code endpoint is read from its
lifted path. At reflexivity it is the original compiled predicate. -/
theorem liftedEndpoint_reflexivity {d : Nat} (entry : P.At d) :
    (liftedEndpoint domain).apply ((displayedPointed domain).reflValue entry) = (promotedPoint domain).apply entry :=
  (congrArg (readPointPredicate domain).apply
    (restrict_weaken_close (displayedPointed domain).total _ true)).trans (liftedPoint_predicate domain entry)

end DisplayedCodeBinder

section NativeMotive

variable (reading : Native domain method)

theorem original_name :
    reading.reading.data.code = (motiveCode domain).name :=
  reading.reading.code_exact.trans (congrArg Term.name reading.motive_exact)

private theorem decode_reindex {X Y : Context.{u}} (change : Map X Y) (code : Map Y russellUniverse.{u}) :
    (Russell.decodeFibrant code).reindex change = Russell.decodeFibrant (change.thenMap code) :=
  (universal.{u}).reindex_compose code change

private theorem castMember_universal {X : Context.{u}} {first next : Map X russellUniverse.{u}}
    (same : first = next) (member : MemberAt first) :
    (show MemberAt next from same ▸ member).term.name.thenMap (Russell.decoded.reindexFamilyMap next).value =
      member.term.name.thenMap (Russell.decoded.reindexFamilyMap first).value := by
  cases same
  rfl

private theorem realizedMember_universal {X Y : Context.{u}} (change : Map X Y) (code : Map Y russellUniverse.{u}) :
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

theorem original_method :
    reading.reading.data.method.thenMap (Russell.decoded.reindexFamilyMap reading.reading.data.code).value =
      method.member.term.name.thenMap (Russell.decoded.reindexFamilyMap domain.code.name).value := by
  have prepared := reading.reading.prepared
  rw [reading.original] at prepared
  exact (preparedMethod_universal reading.converted prepared).trans (castMember_universal _ method.member)

abbrev originalMotive := reading.reading.data.decoded.motive

def relativeMotive : Motive.{u+1,u+1,u+1} (relativePointed domain) where
  total := (originalMotive domain method reading).over.pullback (relativePointedMap domain).basedMap
  over := (originalMotive domain method reading).over.pullbackProjection (relativePointedMap domain).basedMap
  kan := ((originalMotive domain method reading).over.pullbackLift
    (relativePointedMap domain).basedMap).liftKan (originalMotive domain method reading).kan
  method := {
    apply entry := ⟨((relativePointed domain).reflValue entry, (originalMotive domain method reading).method.apply (over.apply entry)),
      ((originalMotive domain method reading).atMethod _).trans ((relativePointedMap domain).refl entry).symm⟩
    natural entry sub := Subtype.ext (Prod.ext ((relativePointed domain).reflexivity.natural entry sub)
      (((originalMotive domain method reading).method.natural (over.apply entry) sub).trans
        (congrArg (originalMotive domain method reading).method.apply (over.natural entry sub)))) }
  atMethod _ := rfl

def relativeMotiveMap :
    MotiveMap (relativePointedMap domain) (relativeMotive domain method reading) (originalMotive domain method reading) :=
  ⟨(originalMotive domain method reading).over.pullbackFamilyMap (relativePointedMap domain).basedMap,
    ((originalMotive domain method reading).over.pullbackLift (relativePointedMap domain).basedMap).liftKan_preserves
      (originalMotive domain method reading).kan, fun _ => rfl⟩

end NativeMotive

section DisplayedMotive

variable (reading : Native domain method)

noncomputable abbrev joint :=
  JointMotive (relativePointed domain) (pointPredicate domain) (liftedPoint domain) (liftedPoint_projects domain)
    (relativeMotive domain method reading)

noncomputable abbrev atReflexivity :=
  jointMethod (relativePointed domain) (pointPredicate domain) (liftedPoint domain) (liftedPoint_projects domain)
    (relativeMotive domain method reading)

noncomputable def nativeValue :
    Map (joint domain method reading) (originalMotive domain method reading).total :=
  ((relativeMotive domain method reading).over.pullbackForget (displayedPointedMap domain).basedMap).thenMap
    (relativeMotiveMap domain method reading).values.value

noncomputable def nativeMember : Map (joint domain method reading) Russell.decoded.{u}.total :=
  (nativeValue domain method reading).thenMap (Russell.decoded.reindexFamilyMap reading.reading.data.code).value

noncomputable def endpointPredicate : Map (joint domain method reading) (universalPredicates.{u}).family.total :=
  ((relativeMotive domain method reading).over.pullbackProjection (displayedPointedMap domain).basedMap).thenMap
    (liftedEndpoint domain)

theorem endpoint_member_agrees :
    (nativeMember domain method reading).thenMap Russell.decoded.projection =
      (endpointPredicate domain method reading).thenMap (universalPredicates.{u}).family.projection := by
  apply Map.equal_of_apply_eq
  intro d input
  let displayed := input.val.1
  let raw := (nativeValue domain method reading).apply input
  have based : raw.1 = (relativePointedMap domain).basedMap.apply ((displayedPointedMap domain).basedMap.apply displayed) :=
    input.val.2.property.trans (congrArg (relativePointedMap domain).basedMap.apply input.property)
  have nativeCode := congrArg (fun code : Map (binder domain).scope russellUniverse.{u} => code.apply raw.1)
    ((original_name domain method reading).trans (motive_endpoint domain))
  have rewritten := congrArg (fun base : (binder domain).scope.At d => ((binder domain).endpoint.apply base).2) based
  have projected := congrArg Sigma.snd ((pointPredicate domain).family.projection.natural displayed.path (CubeSub.close true))
  exact nativeCode.trans (rewritten.trans projected)

/-- Evaluate the actual predicate of the opened endpoint on the
actual original motive result. The code varies over the full
displayed based context. -/
noncomputable def motivePredicateCode : Map (joint domain method reading) russellUniverse.{u} :=
  evaluateUniversal (endpointPredicate domain method reading) (nativeMember domain method reading)
    (endpoint_member_agrees domain method reading)

noncomputable def motivePredicate : Fibrant.{u+1,u} (joint domain method reading) :=
  Russell.decodeFibrant (motivePredicateCode domain method reading)

theorem reflexivity_endpoint :
    (atReflexivity domain method reading).thenMap (endpointPredicate domain method reading) = promotedPoint domain :=
  Map.equal_of_apply_eq (liftedEndpoint_reflexivity domain)

theorem reflexivity_member :
    (atReflexivity domain method reading).thenMap (nativeMember domain method reading) =
      (memberInPrefix over domain.code method.member).thenMap (readRelativeMember over domain.code) := by
  apply Map.equal_of_apply_eq
  intro d entry
  exact (congrArg (fun map => map.apply (over.apply entry)) (original_method domain method reading)).trans
    (congrArg (Russell.decoded.reindexFamilyMap domain.code.name).value.apply
      (memberInPrefix_original over domain.code method.member entry)).symm

private theorem evaluateUniversal_change {X Y : Context.{u}} (change : Map X Y)
    (predicate : Map Y (universalPredicates.{u}).family.total) (member : Map Y Russell.decoded.{u}.total)
    (agrees : member.thenMap Russell.decoded.projection = predicate.thenMap (universalPredicates.{u}).family.projection) :
    change.thenMap (evaluateUniversal predicate member agrees) =
      evaluateUniversal (change.thenMap predicate) (change.thenMap member) (congrArg change.thenMap agrees) :=
  Map.equal_of_apply_eq fun _ => rfl

private theorem evaluateUniversal_agrees {X : Context.{u}} {before after : Map X (universalPredicates.{u}).family.total}
    {first next : Map X Russell.decoded.{u}.total}
    (predicate : before = after) (member : first = next)
    (overBefore : first.thenMap Russell.decoded.projection = before.thenMap (universalPredicates.{u}).family.projection)
    (overAfter : next.thenMap Russell.decoded.projection = after.thenMap (universalPredicates.{u}).family.projection) :
    evaluateUniversal before first overBefore = evaluateUniversal after next overAfter := by
  subst after
  subst next
  rfl

theorem reflexivity_predicate_code :
    (atReflexivity domain method reading).thenMap (motivePredicateCode domain method reading) =
      (memberInPrefix over domain.code method.member).thenMap
        (domain.witness.apply (relativeAmbient over domain.code).family.projection
          (readRelativeMember over domain.code)
          (SignatureKaposiKovacsDisplayedSmallIdentity.readRelativeMember_parameter over domain.code)) := by
  let old := memberInPrefix over domain.code method.member
  let ambient := relativeAmbient over domain.code
  let member := readRelativeMember over domain.code
  let fits := SignatureKaposiKovacsDisplayedSmallIdentity.readRelativeMember_parameter over domain.code
  have base : old.thenMap ambient.family.projection = Map.identityMap P :=
    Map.equal_of_apply_eq (memberInPrefix_parameter over domain.code method.member)
  have compare : (atReflexivity domain method reading).thenMap (endpointPredicate domain method reading) =
      (old.thenMap ambient.family.projection).thenMap
        (domain.witness.predicate.thenMap (promote domain.witness.code).value) :=
    (reflexivity_endpoint domain method reading).trans (congrArg (fun name => name.thenMap (promotedPoint domain)) base.symm)
  exact (evaluateUniversal_change (atReflexivity domain method reading) (endpointPredicate domain method reading)
    (nativeMember domain method reading) (endpoint_member_agrees domain method reading)).trans
    ((evaluateUniversal_agrees compare (reflexivity_member domain method reading) _ _).trans
      ((evaluateUniversal_promote domain.witness (old.thenMap ambient.family.projection) (old.thenMap member)
        (congrArg old.thenMap fits)).trans
          (domain.witness.apply_substitute old ambient.family.projection member fits)))

theorem reflexivity_predicate :
    (motivePredicate domain method reading).reindex (atReflexivity domain method reading) =
      (relativePredicate over domain.code domain.witness).reindex (memberInPrefix over domain.code method.member) :=
  (decode_reindex _ _).trans ((congrArg Russell.decodeFibrant (reflexivity_predicate_code domain method reading)).trans
    (decode_reindex _ _).symm)

private theorem castTotal_over {X Y : Context.{u}} {A B : Fibrant.{u+1,u} Y} (same : A = B)
    (value : Map X A.family.total) :
    (show Map X B.family.total from same ▸ value).thenMap B.family.projection = value.thenMap A.family.projection := by
  cases same
  rfl

private noncomputable def oldMethodSection :
    Map P ((relativePredicate over domain.code domain.witness).reindex
      (memberInPrefix over domain.code method.member)).family.total :=
  liftMap ((relativePredicate over domain.code domain.witness).family.reindexLift
    (memberInPrefix over domain.code method.member)) (Map.identityMap P) method.lift
    (fun entry => congrArg (fun map => map.apply entry) method.projects)

private theorem oldMethodSection_projects :
    (oldMethodSection domain method).thenMap ((relativePredicate over domain.code domain.witness).reindex
      (memberInPrefix over domain.code method.member)).family.projection = Map.identityMap P := by
  apply Map.equal_of_apply_eq
  intro d entry
  exact ((relativePredicate over domain.code domain.witness).family.reindexLift
    (memberInPrefix over domain.code method.member)).lift_parameter entry (method.lift.apply entry)
      (congrArg (fun map => map.apply entry) method.projects)

private noncomputable def methodSection :
    Map P ((motivePredicate domain method reading).reindex
      (atReflexivity domain method reading)).family.total :=
  (reflexivity_predicate domain method reading).symm ▸ oldMethodSection domain method

/-- The method in the joint motive is constructed from the actual
displayed method of the source, with its checked reflexivity type. -/
noncomputable def methodWitness : Map P (motivePredicate domain method reading).family.total :=
  (methodSection domain method reading).thenMap
    ((motivePredicate domain method reading).family.reindexFamilyMap
      (atReflexivity domain method reading)).value

theorem methodWitness_projects :
    (methodWitness domain method reading).thenMap (motivePredicate domain method reading).family.projection =
      atReflexivity domain method reading := by
  have atParameter := (castTotal_over (reflexivity_predicate domain method reading).symm
    (oldMethodSection domain method)).trans (oldMethodSection_projects domain method)
  apply Map.equal_of_apply_eq
  intro d entry
  let reflexivity := atReflexivity domain method reading
  let value := (methodSection domain method reading).apply entry
  exact (((motivePredicate domain method reading).family.reindexFamilyMap reflexivity).over value).trans
    (congrArg reflexivity.apply (congrArg (fun map => map.apply entry) atParameter))

noncomputable def displayedMotive :
    MotiveDisplay (relativePointed domain) (pointPredicate domain) (liftedPoint domain) (liftedPoint_projects domain)
      (relativeMotive domain method reading) :=
  ⟨motivePredicate domain method reading, methodWitness domain method reading,
    fun entry => congrArg (fun map => map.apply entry) (methodWitness_projects domain method reading)⟩

noncomputable abbrev totalMotive :=
  (displayedMotive domain method reading).totalMotive

noncomputable abbrev eraseMotive :=
  (displayedMotive domain method reading).motiveProjection

/-- A full displayed computation path, natural in the actual
displayed prefix and calculated using the chosen Kan operations. -/
noncomputable def displayedBeta : Map P (totalMotive domain method reading).betaLine.displayed.total where
  apply entry := ⟨entry, (totalMotive domain method reading).betaMember entry⟩
  natural entry sub := Sigma.ext rfl (PathLine.Member.heq_value rfl
    ((totalMotive domain method reading).beta_natural entry sub))

theorem displayedBeta_projects {d : Nat} (entry : P.At d) :
    let value := ((displayedBeta domain method reading).apply entry).2.value
    (relativeMotiveMap domain method reading).values.value.apply
      ((eraseMotive domain method reading).values.value.apply value) =
      reading.reading.data.betaLineValue (reading.reading.data.computation.apply (over.apply entry)) :=
  (congrArg (relativeMotiveMap domain method reading).values.value.apply
    ((eraseMotive domain method reading).beta entry)).trans
    (((relativeMotiveMap domain method reading).beta entry).trans
      (reading.reading.data.computation_line (over.apply entry)).symm)

theorem displayedBeta_faces {d : Nat} (entry : P.At d) :
    let displayed := totalMotive domain method reading
    let value := ((displayedBeta domain method reading).apply entry).2.value
    displayed.total.restrict value (CubeSub.close false) = displayed.eliminate ((displayedPointed domain).reflValue entry) ∧
    displayed.total.restrict value (CubeSub.close true) = (methodWitness domain method reading).apply entry :=
  ⟨(totalMotive domain method reading).beta_lower entry,
    (totalMotive domain method reading).beta_upper entry⟩

theorem displayedBeta_substitution {Q : Context.{u}} (change : Map Q P) {d : Nat} (entry : Q.At d) :
    let displayed := totalMotive domain method reading
    let value := (displayed.reindexMap change).values.value.apply ((displayed.reindex change).beta entry)
    (relativeMotiveMap domain method reading).values.value.apply
      ((eraseMotive domain method reading).values.value.apply value) =
      reading.reading.data.betaLineValue (reading.reading.data.computation.apply ((change.thenMap over).apply entry)) :=
  (congrArg (fun value => (relativeMotiveMap domain method reading).values.value.apply
    ((eraseMotive domain method reading).values.value.apply value))
    ((totalMotive domain method reading).beta_reindex change entry)).trans
    (displayedBeta_projects domain method reading (change.apply entry))

end DisplayedMotive

section CompiledMethod

open SignatureKaposiKovacsDisplayedDerivedMember (Derived formation fieldScope)
open SignatureKaposiKovacsDisplayedLocalCompiler (Step)
open SignatureKaposiKovacsDisplayedTelescope (fieldErase)

variable {index : Nat} {earlier : CheckedCode host over (.variable index)}
  {field : Step (host := host) (formation earlier) over}
  (found : Derived earlier field)

def boundBetaSource (index : Nat) : RawTerm :=
  .codeBeta (.variable (index+1)) motiveSource (.variable 0)

noncomputable abbrev boundReading :=
  native found.weakened found.member

theorem boundBeta_reads :
    let reading := (boundReading found).reading
    RawTerm.elaborate host (fieldScope earlier) (boundBetaSource index) =
      some (.core (SignatureSurface.Binding.beta reading.data reading.body reading.converted)) :=
  native_beta_reads found.weakened found.member

noncomputable abbrev boundBeta :=
  displayedBeta found.weakened found.member (boundReading found)

theorem boundBeta_projects {d : Nat} (entry : field.family.total.At d) :
    let reading := boundReading found
    let value := ((boundBeta found).apply entry).2.value
    (relativeMotiveMap found.weakened found.member reading).values.value.apply
      ((eraseMotive found.weakened found.member reading).values.value.apply value) =
      reading.reading.data.betaLineValue (reading.reading.data.computation.apply ((fieldErase field.family).apply entry)) :=
  displayedBeta_projects found.weakened found.member (boundReading found) entry

end CompiledMethod

end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedVaryingJ
