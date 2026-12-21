import CubicalSignatureKaposiKovacsDisplayedRecursiveCodes

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedDerivedMember

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term MemberAt)
open SignatureKaposiKovacsSyntax
open SignatureKaposiKovacsDisplayedTelescope
open SignatureKaposiKovacsDisplayedLocalCodes
open SignatureKaposiKovacsDisplayedLocalCompiler (OtherCodes CodeIdentities Step selectCode evaluatedCode compileField)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe fieldValue)
open SignatureKaposiKovacsDisplayedRecursiveCodes (MemberReads readWithMembers member_identity_iff)
open SignatureKaposiKovacsDisplayedSmallIdentity (LiftedMember relativePredicate relativeAmbient readRelativeMember memberInPrefix
  memberInPrefix_original memberInPrefix_parameter)
open SignatureKaposiKovacsDisplayedUniverse (liftMap readPredicateArgument_injective readPredicateArgument)
open SignatureKaposiKovacsDisplayedRules (predicateCodeFor)
open SignatureLargeFormations (Formed)
open SignatureLexicalTypeClosure (Value TypeAt TypeForm)

universe u

variable {host : Host.{u}} {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total}
  {index : Nat} (domain : CheckedCode host over (.variable index))

noncomputable abbrev formation := TypeForm.decoded domain.code

noncomputable abbrev fieldFamily := decodedField over domain.code domain.witness

noncomputable abbrev fieldScope := scope.bind (formation domain)

noncomputable abbrev fieldOver := fieldErase (fieldFamily domain)

noncomputable def canonicalStep (locals : Locals host over) : Step (host := host) (formation domain) over :=
  ⟨fieldFamily domain, locals.bind (fieldFamily domain) none⟩

variable (other : OtherCodes host) (identities : CodeIdentities host) (locals : Locals host over)

set_option backward.isDefEq.respectTransparency false in
/-- Recover the actual chosen displayed family from the successful
decoded-field compilation. No comparison of predicate families is
an input to this replay. -/
theorem compileField_expected (selected : locals index = some domain) :
    compileField other identities locals (Recipe.ofDerives (.decode domain.checked)) =
      some (canonicalStep domain locals) := by
  have native : Recipe.ofDerives (.decode domain.checked) = Recipe.decoded domain.checked :=
    eq_of_heq ((Recipe.ofDerives (.decode domain.checked)).source_unique (Recipe.decoded domain.checked))
  rw [native]
  unfold compileField
  change ((SignatureKaposiKovacsDisplayedLocalCompiler.decoded other locals domain.checked
    (fieldValue (formation domain) over))).map _ = _
  unfold SignatureKaposiKovacsDisplayedLocalCompiler.decoded evaluatedCode
  rw [SignatureKaposiKovacsDisplayedLocalCompiler.select_variable, selected]
  rfl

/-- Read the original domain variable at its actual shifted index
after binding the just-compiled element. -/
noncomputable def weakenedDomain :
    CheckedCode host (fieldOver domain) (.variable (index+1)) :=
  domain.weaken (ScopeWeakening.bind scope (formation domain)) (fieldPrefix (fieldFamily domain))
    (field_commutes (fieldFamily domain))

theorem weakenedDomain_lookup (selected : locals index = some domain) :
    (canonicalStep domain locals).locals (index+1) = some (weakenedDomain domain) := by
  change (locals.bind (fieldFamily domain) none) (index+1) = _
  rw [Locals.bind_old, selected]
  rfl

theorem weakenedDomain_name :
    (weakenedDomain domain).code.name = (baseProjection (formation domain)).thenMap domain.code.name :=
  (Classical.choose_spec ((ScopeWeakening.bind scope (formation domain)).variable_code domain.checked)).2

/-- The generic native point retained at position zero. Its code is the
original code weakened along the actual declaration projection. -/
noncomputable def nativePoint :
    MemberAt ((baseProjection (formation domain)).thenMap domain.code.name) :=
  SignatureLexical.member (baseProjection (formation domain)) domain.code.name
    (Value.boundTerm (TypeAt.here (formation domain))).name
    (fun point => Value.boundTerm_over (TypeAt.here (formation domain)) point)

theorem nativePoint_reads :
    (RawTerm.elaborate host (fieldScope domain) (.variable 0)).bind Value.eraseCore =
      some (.member ((baseProjection (formation domain)).thenMap domain.code.name) (nativePoint domain)) := rfl

noncomputable def sameTypePoint : MemberAt (weakenedDomain domain).code.name :=
  (weakenedDomain_name domain).symm ▸ nativePoint domain

/-- The actual native reader checks the new variable at the weakened
chosen annotation. A reflexive original conversion suffices. -/
theorem sameTypePoint_reads
    (reflexive : ∀ code : Map (fieldScope domain).total russellUniverse.{u}, host.identity.converts code code) :
    (RawTerm.elaborate host (fieldScope domain) (.variable 0)).bind (host.atMember (weakenedDomain domain).code) =
      some (sameTypePoint domain) := by
  have convert : host.identity.converts ((baseProjection (formation domain)).thenMap domain.code.name)
      (weakenedDomain domain).code.name :=
    (weakenedDomain_name domain).symm ▸ reflexive _
  have agreed := (host.identity.member_eq_some (nativePoint domain) (sameTypePoint domain)).mpr ⟨convert, rfl⟩
  obtain ⟨value, found, reads⟩ := Option.bind_eq_some_iff.mp (nativePoint_reads domain)
  refine Option.bind_eq_some_iff.mpr ⟨value, found, ?_⟩
  unfold Host.atMember
  rw [reads]
  exact agreed

private theorem decodedMap_universal {Γ Δ : Context.{u}} (change : Map Δ Γ) (code : Map Γ russellUniverse.{u}) :
    (SignatureLexical.decodedMap change code).value.thenMap (Russell.decoded.reindexFamilyMap code).value =
      (Russell.decoded.reindexFamilyMap (change.thenMap code)).value := by
  apply Map.equal_of_apply_eq
  intro d member
  have agree : (Russell.decodeFibrant code).family.reindex change =
      (Russell.decodeFibrant (change.thenMap code)).family :=
    congrArg Fibrant.family ((⟨Russell.decoded, Russell.decodedKan⟩ : Fibrant.{u+1,u} russellUniverse.{u}).reindex_compose code change)
  exact Sigma.ext (congrArg code.apply ((SignatureLexical.decodedMap change code).over member))
    ((Russell.decodeFibrant code).family.realizedMap_value change agree member)

private theorem castMember_universal {Γ : Context.{u}} {first next : Map Γ russellUniverse.{u}}
    (same : first = next) (member : MemberAt first) :
    (show MemberAt next from same ▸ member).term.name.thenMap (Russell.decoded.reindexFamilyMap next).value =
      member.term.name.thenMap (Russell.decoded.reindexFamilyMap first).value := by
  cases same
  rfl

private theorem nativePoint_original :
    (nativePoint domain).term.name.thenMap
      (Russell.decoded.reindexFamilyMap ((baseProjection (formation domain)).thenMap domain.code.name)).value =
    (Value.boundTerm (TypeAt.here (formation domain))).name.thenMap
      (Russell.decoded.reindexFamilyMap domain.code.name).value := by
  apply Map.equal_of_apply_eq
  intro d point
  let change := baseProjection (formation domain)
  let original := (Value.boundTerm (TypeAt.here (formation domain))).name
  have same := congrArg (fun map => map.apply ((nativePoint domain).term.name.apply point))
    (decodedMap_universal change domain.code.name)
  exact same.symm.trans (congrArg (Russell.decoded.reindexFamilyMap domain.code.name).value.apply
    (SignatureLexical.member_reads change domain.code.name original (fun point => Value.boundTerm_over (TypeAt.here (formation domain)) point) point))

noncomputable abbrev liftedPoint :=
  memberInPrefix (fieldOver domain) (weakenedDomain domain).code (sameTypePoint domain)

/-- The newly bound point reads the original element of the actual
displayed field, through the weakened code and checked conversion. -/
theorem latest_universal_read :
    (liftedPoint domain).thenMap (readRelativeMember (fieldOver domain) (weakenedDomain domain).code) =
      (fieldFamily domain).projection.thenMap (memberValue over domain.code) := by
  apply Map.equal_of_apply_eq
  intro d point
  have relative := memberInPrefix_original (fieldOver domain) (weakenedDomain domain).code (sameTypePoint domain) point
  have converted := castMember_universal (weakenedDomain_name domain).symm (nativePoint domain)
  exact (congrArg (Russell.decoded.reindexFamilyMap (weakenedDomain domain).code.name).value.apply relative).trans
    ((congrArg (fun map => map.apply ((fieldOver domain).apply point)) converted).trans
      (congrArg (fun map => map.apply ((fieldOver domain).apply point)) (nativePoint_original domain)))

noncomputable abbrev originalFieldCode :=
  domain.witness.apply (memberParameter over domain.code) (memberValue over domain.code) (memberValue_over over domain.code)

noncomputable abbrev originalDisplay := Russell.decodeFibrant (originalFieldCode domain)

noncomputable abbrev relativeCode :=
  (weakenedDomain domain).witness.apply (relativeAmbient (fieldOver domain) (weakenedDomain domain).code).family.projection
    (readRelativeMember (fieldOver domain) (weakenedDomain domain).code)
    (SignatureKaposiKovacsDisplayedSmallIdentity.readRelativeMember_parameter (fieldOver domain) (weakenedDomain domain).code)

/-- The two predicate calls have the same actual universe predicate
and the same decoded member. Thus the code instantiated after the
binder is the code of the compiled displayed field. -/
theorem latest_predicate_code :
    (liftedPoint domain).thenMap (relativeCode domain) = (fieldFamily domain).projection.thenMap (originalFieldCode domain) := by
  let old := domain.witness
  let weakened := (weakenedDomain domain).witness
  let parameter := (relativeAmbient (fieldOver domain) (weakenedDomain domain).code).family.projection
  let member := readRelativeMember (fieldOver domain) (weakenedDomain domain).code
  let agreement := SignatureKaposiKovacsDisplayedSmallIdentity.readRelativeMember_parameter (fieldOver domain)
    (weakenedDomain domain).code
  let before := old.argument (memberParameter over domain.code) (memberValue over domain.code) (memberValue_over over domain.code)
  let after := weakened.argument parameter member agreement
  apply Map.equal_of_apply_eq
  intro d point
  have parameters : (after.apply ((liftedPoint domain).apply point)).1 =
      (before.apply ((fieldFamily domain).projection.apply point)).1 :=
    congrArg (fun value => old.predicate.apply ((fieldPrefix (fieldFamily domain)).apply value))
      (memberInPrefix_parameter (fieldOver domain) (weakenedDomain domain).code (sameTypePoint domain) point)
  have lifted := congrArg (fun map => map.apply ((liftedPoint domain).apply point))
    (weakened.argument_reads parameter member agreement)
  have original := congrArg (fun map => map.apply ((fieldFamily domain).projection.apply point))
    (old.argument_reads (memberParameter over domain.code) (memberValue over domain.code) (memberValue_over over domain.code))
  have same := lifted.trans ((congrArg (fun map => map.apply point) (latest_universal_read domain)).trans original.symm)
  exact congrArg (predicateCodeFor old.code).apply (readPredicateArgument_injective old.code parameters same)

private theorem code_pull {Γ Δ : Context.{u}} (change : Map Δ Γ) (code : Map Γ russellUniverse.{u}) :
    (Russell.decodeFibrant code).reindex change = Russell.decodeFibrant (change.thenMap code) :=
  ((⟨Russell.decoded, Russell.decodedKan⟩ : Fibrant.{u+1,u} russellUniverse.{u}).reindex_compose code change)

/-- This equality includes the chosen Kan operations of the actual
generated field. Its relative predicate is pulled back to exactly
the newly bound generic member. -/
theorem latest_display_equal :
    (relativePredicate (fieldOver domain) (weakenedDomain domain).code
      (weakenedDomain domain).witness).reindex (liftedPoint domain) =
    (originalDisplay domain).reindex (fieldFamily domain).projection :=
  (code_pull (liftedPoint domain) (relativeCode domain)).trans
    ((congrArg Russell.decodeFibrant (latest_predicate_code domain)).trans
      (code_pull (fieldFamily domain).projection (originalFieldCode domain)).symm)

private def castTotal {X Y : Context.{u}} {A B : Fibrant.{u+1,u} Y} (same : A = B)
    (value : Map X A.family.total) : Map X B.family.total :=
  same ▸ value

private theorem castTotal_over {X Y : Context.{u}} {A B : Fibrant.{u+1,u} Y} (same : A = B)
    (value : Map X A.family.total) :
    (castTotal same value).thenMap B.family.projection = value.thenMap A.family.projection := by
  cases same
  rfl

private noncomputable abbrev selectedPredicate :=
  relativePredicate (fieldOver domain) (weakenedDomain domain).code (weakenedDomain domain).witness

private noncomputable def genericDisplayedValue :
    Map (fieldFamily domain).total ((originalDisplay domain).reindex (fieldFamily domain).projection).family.total :=
  liftMap ((originalDisplay domain).family.reindexLift (fieldFamily domain).projection)
    (Map.identityMap _) (Map.identityMap _) (fun _ => rfl)

private theorem genericDisplayedValue_over :
    (genericDisplayedValue domain).thenMap
      ((originalDisplay domain).reindex (fieldFamily domain).projection).family.projection =
        Map.identityMap _ := by
  apply Map.equal_of_apply_eq
  intro d point
  exact ((originalDisplay domain).family.reindexLift (fieldFamily domain).projection).lift_parameter point point rfl

private noncomputable def latestSection :
    Map (fieldFamily domain).total ((selectedPredicate domain).reindex (liftedPoint domain)).family.total :=
  castTotal (latest_display_equal domain).symm (genericDisplayedValue domain)

private theorem latestSection_over :
    (latestSection domain).thenMap ((selectedPredicate domain).reindex (liftedPoint domain)).family.projection =
      Map.identityMap _ :=
  (castTotal_over (latest_display_equal domain).symm (genericDisplayedValue domain)).trans (genericDisplayedValue_over domain)

noncomputable def latestLift : Map (fieldFamily domain).total (selectedPredicate domain).family.total :=
  (latestSection domain).thenMap ((selectedPredicate domain).family.reindexFamilyMap (liftedPoint domain)).value

theorem latestLift_projects : (latestLift domain).thenMap (selectedPredicate domain).family.projection = liftedPoint domain := by
  apply Map.equal_of_apply_eq
  intro d point
  exact (((selectedPredicate domain).family.reindexFamilyMap (liftedPoint domain)).over
    ((latestSection domain).apply point)).trans
    (congrArg (liftedPoint domain).apply (congrArg (fun map => map.apply point) (latestSection_over domain)))

/-- The newly bound displayed coordinate is the displayed reading of
the newly bound native variable, at its independently read code. -/
noncomputable def latestMember
    (reflexive : ∀ code : Map (fieldScope domain).total russellUniverse.{u}, host.identity.converts code code) :
    LiftedMember (fieldOver domain) (weakenedDomain domain).code (weakenedDomain domain).witness host (.variable 0) :=
  ⟨sameTypePoint domain, sameTypePoint_reads domain reflexive, latestLift domain, latestLift_projects domain⟩

/-- The native point and displayed witness are indexed by the actual
compiled field and its returned lexical valuation. -/
structure Derived (field : Step (host := host) (formation domain) over) where
  weakened : CheckedCode host (fieldErase field.family) (.variable (index+1))
  inValuation : field.locals (index+1) = some weakened
  member : LiftedMember (fieldErase field.family) weakened.code weakened.witness host (.variable 0)

noncomputable def fromAccepted (selected : locals index = some domain)
    {field : Step (host := host) (formation domain) over}
    (success : compileField other identities locals (Recipe.ofDerives (.decode domain.checked)) = some field)
    (reflexive : ∀ code : Map (fieldScope domain).total russellUniverse.{u}, host.identity.converts code code) :
    Derived domain field :=
  Option.some.inj ((compileField_expected domain other identities locals selected).symm.trans success) ▸
    ⟨weakenedDomain domain, weakenedDomain_lookup domain locals selected, latestMember domain reflexive⟩

variable {domain}

/-- Recognize a written member identity in the next source field,
independently of the lexical compilation for the preceding element. -/
noncomputable def Derived.identity {field : Step (host := host) (formation domain) over}
    (found : Derived domain field) :
    CheckedCode host (fieldErase field.family)
      (.memberIdentity (.variable (index+1)) (.variable 0) (.variable 0)) :=
  SignatureKaposiKovacsDisplayedSmallIdentity.memberIdentityChecked found.weakened found.member found.member

theorem Derived.identity_declaration {field : Step (host := host) (formation domain) over}
    (found : Derived domain field) :
    RawType.Derives host (fieldScope domain)
      (.decode (.memberIdentity (.variable (index+1)) (.variable 0) (.variable 0)))
      (.decoded found.identity.code) :=
  .decode found.identity.checked

noncomputable def Derived.identity_display {field : Step (host := host) (formation domain) over}
    (found : Derived domain field) :
    Formed (FieldContext (.decoded found.identity.code) (fieldErase field.family)) :=
  decodedField (fieldErase field.family) found.identity.code found.identity.witness

private structure MemberQuery (host : Host.{u}) where
  scope : Scope.{u}
  context : Context.{u}
  over : Map context scope.total
  source : RawTerm
  domain : CheckedCode host over source
  written : RawTerm

private abbrev MemberQuery.Result {host : Host.{u}} (query : MemberQuery host) :=
  LiftedMember query.over query.domain.code query.domain.witness host query.written

private noncomputable abbrev Derived.query {field : Step (host := host) (formation domain) over}
    (found : Derived domain field) : MemberQuery host where
  scope := fieldScope domain
  context := field.family.total
  over := fieldErase field.family
  source := .variable (index+1)
  domain := found.weakened
  written := .variable 0

/-- Use the actual bound-coordinate member in the just-compiled scope
when the recursive reader requests exactly its checked domain. -/
noncomputable def Derived.readMember {field : Step (host := host) (formation domain) over}
    (found : Derived domain field) (fallback : MemberReads host) : MemberReads host := by
  classical
  intro scope context over locals source domain written
  let query : MemberQuery host := ⟨scope, context, over, source, domain, written⟩
  exact if same : found.query = query then some (cast (congrArg MemberQuery.Result same) found.member)
    else fallback locals domain written

theorem Derived.readMember_exact {field : Step (host := host) (formation domain) over}
    (found : Derived domain field) (fallback : MemberReads host) :
    found.readMember fallback field.locals found.weakened (.variable 0) = some found.member := by
  classical
  unfold Derived.readMember
  rw [dite_eq_left rfl]
  rfl

theorem Derived.identity_read {field : Step (host := host) (formation domain) over}
    (found : Derived domain field) (other : OtherCodes host) (fallback : MemberReads host) :
    readWithMembers other (found.readMember fallback) field.locals
      (.memberIdentity (.variable (index+1)) (.variable 0) (.variable 0)) = some found.identity := by
  apply (member_identity_iff other (found.readMember fallback) field.locals found.identity).mpr
  exact ⟨found.weakened, found.inValuation, found.member, found.member,
    found.readMember_exact fallback, found.readMember_exact fallback, rfl⟩

noncomputable def Derived.identity_step {field : Step (host := host) (formation domain) over}
    (found : Derived domain field) :
    Step (host := host) (.decoded found.identity.code) (fieldErase field.family) :=
  ⟨found.identity_display, field.locals.bind found.identity_display none⟩

/-- The ordinary displayed field compiler accepts the next written
identity type using recursive code and native member readings. -/
theorem Derived.identity_compiles {field : Step (host := host) (formation domain) over}
    (found : Derived domain field) (other : OtherCodes host) (fallback : MemberReads host)
    (identities : CodeIdentities host) :
    compileField (readWithMembers other (found.readMember fallback)) identities field.locals
      (Recipe.ofDerives found.identity_declaration) = some found.identity_step := by
  have native : Recipe.ofDerives found.identity_declaration = Recipe.decoded found.identity.checked :=
    eq_of_heq ((Recipe.ofDerives found.identity_declaration).source_unique (Recipe.decoded found.identity.checked))
  rw [native]
  unfold compileField
  change ((SignatureKaposiKovacsDisplayedLocalCompiler.decoded
    (readWithMembers other (found.readMember fallback)) field.locals found.identity.checked
    (fieldValue (.decoded found.identity.code) (fieldErase field.family))).map _) = _
  have selected : selectCode (readWithMembers other (found.readMember fallback)) field.locals
      (.memberIdentity (.variable (index+1)) (.variable 0) (.variable 0)) = some found.identity :=
    found.identity_read other fallback
  unfold SignatureKaposiKovacsDisplayedLocalCompiler.decoded evaluatedCode
  rw [selected]
  rfl

end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedDerivedMember
