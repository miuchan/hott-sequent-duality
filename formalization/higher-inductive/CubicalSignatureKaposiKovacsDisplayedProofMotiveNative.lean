import CubicalSignatureKaposiKovacsDisplayedProofMotive

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedProofMotiveNative

open SignatureIdentityCompiler (Context Binder MemberIdentity)
open SignatureSurface (Term MemberAt SectionAt)
open SignatureLexicalTypeClosure (Value TypeForm)
open SignatureLargeApplication (Over weakenTerm decodedArgument decodedArgument_at)
open SignatureKaposiKovacsSyntax
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode)
open SignatureKaposiKovacsDisplayedSmallIdentity (LiftedMember)
open SignatureKaposiKovacsDisplayedDerivedJ (binder)
open SignatureKaposiKovacsDisplayedProofMotive (opened Branch firstApplication ReflexiveOperands)
open SignatureKaposiKovacsDisplayedRules (memberProof)
open SignatureKaposiKovacsDisplayedVaryingJ (universal)
open BasedIdentity
open BoundSides (CubeSub)

universe u

variable {host : Host.{u}} {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total}
  {domainSource pointSource : RawTerm} (domain : CheckedCode host over domainSource)
  (point : LiftedMember over domain.code domain.witness host pointSource)
  {slot : Nat}

/-- The one earlier native function used at both arguments of the
proof-dependent motive. The dependent proof domain is kept over its
original decoded endpoint. -/
structure Head (slot : Nat) where
  origin : Context.{u}
  code : Term origin russellUniverse.{u}
  proofCode : Term (Russell.decodeFibrant code.name).family.total russellUniverse.{u}
  parameters : Map scope.total origin
  term : Term scope.total (TypeForm.inductiveProduct code (.inductiveProduct proofCode .universeType)).formed.total
  projects : Over (TypeForm.inductiveProduct code (.inductiveProduct proofCode .universeType)).formed.projection parameters term
  reads : RawTerm.elaborate host scope (.variable slot) =
    some (.bound ⟨origin, .inductiveProduct code (.inductiveProduct proofCode .universeType), parameters⟩ term projects)
  argumentName : parameters.thenMap code.name = domain.code.name

/-- Recognize the actual native declaration and the strict equality of
its first domain with the selected point's annotation. -/
noncomputable def readHead (slot : Nat) : Option (Head domain slot) := by
  classical
  exact match found : RawTerm.elaborate host scope (.variable slot) with
  | some (.bound ⟨origin, .inductiveProduct input (.inductiveProduct target .universeType), parameters⟩ fn over) =>
      if aligned : parameters.thenMap input.name = domain.code.name then
        some ⟨origin, input, target, parameters, fn, over, found, aligned⟩
      else none
  | _ => none

variable (family : Head domain slot)

theorem read_head_exact : readHead domain slot = some family := by
  unfold readHead
  split
  · rename_i origin input target parameters term over observed
    have same := Option.some.inj (observed.symm.trans family.reads)
    cases family
    cases same
    rw [dite_eq_left ‹_›]
  · rename_i rejected
    exact (rejected _ _ _ _ _ _ family.reads).elim

noncomputable abbrev Head.body := TypeForm.inductiveProduct family.proofCode .universeType

abbrev forget := (binder domain point).forget
abbrev endpoint := (binder domain point).endpoint

abbrev EndpointReflexivity := host.identity.converts
  ((forget domain point).thenMap domain.code.name) ((forget domain point).thenMap domain.code.name)

private def endpointMember : MemberAt ((forget domain point).thenMap domain.code.name) :=
  SignatureLexical.member (forget domain point) domain.code.name (endpoint domain point) (binder domain point).endpoint_over

theorem endpoint_reads :
    RawTerm.elaborate host (opened domain point) (.variable 1) =
      some (.core (.member ((forget domain point).thenMap domain.code.name) (endpointMember domain point))) := rfl

private def startArgument : MemberAt (family.parameters.thenMap family.code.name) :=
  family.argumentName.symm ▸ point.member

private def openedArgument : MemberAt (((forget domain point).thenMap family.parameters).thenMap family.code.name) :=
  (congrArg (forget domain point).thenMap family.argumentName.symm) ▸ endpointMember domain point

private noncomputable abbrev weakenedFamily := weakenTerm (forget domain point) family.term

private theorem weakenedFamily_projects :
    Over (TypeForm.inductiveProduct family.code family.body).formed.projection
      ((forget domain point).thenMap family.parameters) (weakenedFamily domain point family) :=
  fun input => family.projects ((forget domain point).apply input)

theorem opened_family_reads :
    RawTerm.elaborate host (opened domain point) (.variable (slot+2)) =
      some (.bound ⟨family.origin, .inductiveProduct family.code family.body, (forget domain point).thenMap family.parameters⟩
        (weakenedFamily domain point family) (weakenedFamily_projects domain point family)) := by
  have found : scope.locals[slot]? = some (.bound ⟨family.origin, .inductiveProduct family.code family.body, family.parameters⟩
      family.term family.projects) := family.reads
  change (opened domain point).locals[slot+2]? = _
  rw [Scope.underMotive_local, found]
  rfl

private theorem reading_member {written : RawTerm}
    (atCode : MemberAt domain.code.name)
    (success : (RawTerm.elaborate host scope written).bind (host.atMember domain.code) = some atCode)
    {target : Map scope.total russellUniverse.{u}} (same : domain.code.name = target) :
    ∃ (value : Value scope.total) (actual : Map scope.total russellUniverse.{u}) (supplied : MemberAt actual),
      RawTerm.elaborate host scope written = some value ∧ value.eraseCore = some (.member actual supplied) ∧
        host.identity.member (expected := target) supplied = some (same ▸ atCode) := by
  subst target
  obtain ⟨value, observed, found⟩ := Option.bind_eq_some_iff.mp success
  unfold Host.atMember at found
  cases erased : value.eraseCore with
  | none => simp [erased] at found
  | some selected =>
    cases selected with
    | code _ => simp [erased] at found
    | codePath _ _ => simp [erased] at found
    | member actual supplied =>
      exact ⟨value, actual, supplied, observed, erased, by simpa [erased] using found⟩

private theorem native_map_universal {X Y : Context.{u}} (change : Map X Y) (code : Map Y russellUniverse.{u}) :
    (SignatureLexical.decodedMap change code).value.thenMap (Russell.decoded.reindexFamilyMap code).value =
      (Russell.decoded.reindexFamilyMap (change.thenMap code)).value := by
  apply Map.equal_of_apply_eq
  intro d value
  let agreement := congrArg Fibrant.family ((universal.{u}).reindex_compose code change)
  let compare := SignatureLexical.decodedMap change code
  exact Sigma.ext (congrArg code.apply (compare.over value))
    ((Russell.decodeFibrant code).family.realizedMap_value change agreement value)

private theorem cast_member_universal {X : Context.{u}} {first next : Map X russellUniverse.{u}} (same : first = next)
    (value : MemberAt first) :
    (show MemberAt next from same ▸ value).term.name.thenMap (Russell.decoded.reindexFamilyMap next).value =
      value.term.name.thenMap (Russell.decoded.reindexFamilyMap first).value := by
  cases same
  rfl

private theorem checked_argument_reads {X Y : Context.{u}} {code : Term Y russellUniverse.{u}} {change : Map X Y}
    {target : Map X russellUniverse.{u}} (same : target = change.thenMap code.name) (value : MemberAt target) :
    (decodedArgument change code (same ▸ value)).name.thenMap (Russell.decoded.reindexFamilyMap code.name).value =
      value.term.name.thenMap (Russell.decoded.reindexFamilyMap target).value :=
  (congrArg (fun read => (show MemberAt (change.thenMap code.name) from same ▸ value).term.name.thenMap read)
    (native_map_universal change code.name)).trans (cast_member_universal same value)

private theorem native_endpoint_original :
    (endpointMember domain point).term.name.thenMap
      (Russell.decoded.reindexFamilyMap ((forget domain point).thenMap domain.code.name)).value =
      (endpoint domain point).thenMap (Russell.decoded.reindexFamilyMap domain.code.name).value := by
  let change := forget domain point
  let name := endpoint domain point
  have comparison := congrArg (endpointMember domain point).term.name.thenMap (native_map_universal change domain.code.name)
  have selected : (endpointMember domain point).term.name.thenMap (SignatureLexical.decodedMap change domain.code.name).value = name :=
    Map.equal_of_apply_eq (SignatureLexical.member_reads change domain.code.name name (binder domain point).endpoint_over)
  exact comparison.symm.trans (congrArg (fun map => map.thenMap (Russell.decoded.reindexFamilyMap domain.code.name).value) selected)

/-- The opened endpoint and the original point give exactly the same
decoded argument in the earlier function's domain at reflexivity. -/
theorem argument_specialization :
    (binder domain point).refl.thenMap
      (decodedArgument ((forget domain point).thenMap family.parameters) family.code (openedArgument domain point family)).name =
      (decodedArgument family.parameters family.code (startArgument domain point family)).name := by
  let original := decodedArgument family.parameters family.code (startArgument domain point family)
  let opened := decodedArgument ((forget domain point).thenMap family.parameters) family.code (openedArgument domain point family)
  let coordinate := (Russell.decoded.reindexFamilyMap family.code.name).value
  have start := checked_argument_reads (code := family.code) (change := family.parameters) family.argumentName.symm point.member
  have ends := checked_argument_reads (code := family.code) (change := (forget domain point).thenMap family.parameters)
    (congrArg (forget domain point).thenMap family.argumentName.symm) (endpointMember domain point)
  have pointAt : (binder domain point).refl.thenMap (endpoint domain point) = point.member.term.name :=
    Map.equal_of_apply_eq (binder domain point).refl_endpoint
  have memberSame : ((binder domain point).refl.thenMap opened.name).thenMap coordinate = original.name.thenMap coordinate :=
    (congrArg (binder domain point).refl.thenMap (ends.trans (native_endpoint_original domain point))).trans
      ((congrArg (fun name => name.thenMap (Russell.decoded.reindexFamilyMap domain.code.name).value) pointAt).trans start.symm)
  apply Map.equal_of_apply_eq
  intro d input
  apply (Russell.decoded.reindexLift family.code.name).ext
  · exact (decodedArgument_at ((forget domain point).thenMap family.parameters) family.code (openedArgument domain point family)
      ((binder domain point).refl.apply input)).trans
      (decodedArgument_at family.parameters family.code (startArgument domain point family) input).symm
  · exact congrArg (fun map => map.apply input) memberSame

noncomputable abbrev atPointArgument :=
  decodedArgument family.parameters family.code (startArgument domain point family)

noncomputable abbrev openedCutArgument :=
  decodedArgument ((forget domain point).thenMap family.parameters) family.code (openedArgument domain point family)

noncomputable def atPointFunction : Term scope.total family.body.formed.total :=
  SignatureLargeApplication.apply family.parameters family.body.formed family.term family.projects
    (atPointArgument domain point family) (decodedArgument_at _ _ (startArgument domain point family))

noncomputable def openedFunction : Term (binder domain point).scope family.body.formed.total :=
  SignatureLargeApplication.apply ((forget domain point).thenMap family.parameters) family.body.formed
    (weakenedFamily domain point family) (weakenedFamily_projects domain point family)
    (openedCutArgument domain point family) (decodedArgument_at _ _ (openedArgument domain point family))

theorem atPoint_function_over :
    Over family.body.formed.projection (atPointArgument domain point family).name (atPointFunction domain point family) :=
  SignatureLargeApplication.apply_at family.parameters family.body.formed family.term family.projects
    (atPointArgument domain point family) (decodedArgument_at _ _ (startArgument domain point family))

theorem opened_function_over :
    Over family.body.formed.projection (openedCutArgument domain point family).name (openedFunction domain point family) :=
  SignatureLargeApplication.apply_at ((forget domain point).thenMap family.parameters) family.body.formed
    (weakenedFamily domain point family) (weakenedFamily_projects domain point family)
    (openedCutArgument domain point family) (decodedArgument_at _ _ (openedArgument domain point family))

theorem atPoint_branch_reads :
    RawTerm.elaborate host scope (.positiveApply (.variable slot) pointSource) =
      some (.bound ⟨(Russell.decodeFibrant family.code.name).family.total, family.body, (atPointArgument domain point family).name⟩
        (atPointFunction domain point family) (atPoint_function_over domain point family)) := by
  obtain ⟨input, actual, supplied, raw, core, converted⟩ :=
    reading_member domain point.member point.reads family.argumentName.symm
  rw [RawTerm.elaborate, family.reads, raw]
  exact (Value.positiveApply_product_iff host.identity family.parameters family.code family.body family.term family.projects input _).mpr
    ⟨actual, supplied, startArgument domain point family, core, converted, rfl⟩

private theorem endpoint_conversion
    (reflexive : EndpointReflexivity domain point) :
    host.identity.member (endpointMember domain point) = some (openedArgument domain point family) :=
  (host.identity.member_eq_some _ _).mpr
    ⟨(congrArg (forget domain point).thenMap family.argumentName.symm) ▸ reflexive, rfl⟩

theorem opened_branch_reads
    (reflexive : EndpointReflexivity domain point) :
    RawTerm.elaborate host (opened domain point) (firstApplication slot) =
      some (.bound ⟨(Russell.decodeFibrant family.code.name).family.total, family.body, (openedCutArgument domain point family).name⟩
        (openedFunction domain point family) (opened_function_over domain point family)) := by
  rw [firstApplication, RawTerm.elaborate, opened_family_reads domain point family, endpoint_reads]
  exact (Value.positiveApply_product_iff host.identity ((forget domain point).thenMap family.parameters)
    family.code family.body (weakenedFamily domain point family) (weakenedFamily_projects domain point family)
    (.core (.member _ (endpointMember domain point))) _).mpr
    ⟨_, endpointMember domain point, openedArgument domain point family, rfl,
      endpoint_conversion domain point family reflexive, rfl⟩

noncomputable def reflexiveBranch : Branch host scope (.positiveApply (.variable slot) pointSource) family.proofCode :=
  ⟨(atPointArgument domain point family).name, atPointFunction domain point family, atPoint_function_over domain point family,
    atPoint_branch_reads domain point family⟩

noncomputable def openedBranch
    (reflexive : EndpointReflexivity domain point) :
    Branch host (opened domain point) (firstApplication slot) family.proofCode :=
  ⟨(openedCutArgument domain point family).name, openedFunction domain point family, opened_function_over domain point family,
    opened_branch_reads domain point family reflexive⟩

/-- Evaluate the same original function on the same actual endpoint.
The returned dependent positive functions therefore coincide at the
native reflexivity substitution. -/
theorem function_specialization :
    (binder domain point).refl.thenMap (openedFunction domain point family).name =
      (atPointFunction domain point family).name := by
  apply Map.equal_of_apply_eq
  intro d entry
  let refl := (binder domain point).refl.apply entry
  let left := (openedCutArgument domain point family).name.apply refl
  let right := (atPointArgument domain point family).name.apply entry
  let value := family.term.name.apply entry
  have leftAt : (Russell.decodeFibrant family.code.name).family.projection.apply left = value.1 :=
    (decodedArgument_at _ _ (openedArgument domain point family) refl).trans (family.projects entry).symm
  have rightAt : (Russell.decodeFibrant family.code.name).family.projection.apply right = value.1 :=
    (decodedArgument_at _ _ (startArgument domain point family) entry).trans (family.projects entry).symm
  exact DependentProduct.evaluate_eq (b := family.body.formed.projection) (first := value) (next := value) rfl
    (congrArg (fun map => map.apply entry) (argument_specialization domain point family)) leftAt rightAt

variable (endpointReflexive : EndpointReflexivity domain point)

theorem proof_domain_specialization :
    (binder domain point).refl.thenMap (openedBranch domain point family endpointReflexive).target =
      (reflexiveBranch domain point family).target :=
  congrArg (fun map => map.thenMap family.proofCode.name) (argument_specialization domain point family)

open SignatureKaposiKovacsDisplayedProofMotive (proofIdentity proofCode nativeProof native_proof_cube)

private noncomputable abbrev reflexiveIdentity :=
  SignatureKaposiKovacsDisplayedSmallIdentity.identity domain point point

private noncomputable abbrev reflexivityProof :=
  SignatureKaposiKovacsDisplayedSmallIdentityReflexivity.nativeProof domain point

/-- Decode the two actual terms before comparing the compact proof
presentations. They give exactly the same degenerate native path. -/
theorem native_proof_cubes_specialize {d : Nat} (entry : scope.total.At d) :
    (SignatureLexical.decodedMap (forget domain point) domain.code.name).value.apply
      (((memberProof (proofIdentity domain point) (nativeProof domain point)).apply
        ((binder domain point).refl.apply entry)).2.value) =
      ((memberProof (reflexiveIdentity domain point) (reflexivityProof domain point)).apply entry).2.value := by
  have openedPath := native_proof_cube domain point ((binder domain point).refl.apply entry)
  have closedPath := congrArg (fun map => (map.apply entry).2.value)
    (SignatureKaposiKovacsDisplayedSmallIdentityReflexivity.nativeProof_line domain point)
  exact openedPath.trans closedPath.symm

variable
  (proofConversion : host.identity.converts (proofCode domain point) (openedBranch domain point family endpointReflexive).target)
  (reflexivityConversion : host.identity.converts (reflexiveIdentity domain point).code (reflexiveBranch domain point family).target)

include proofConversion reflexivityConversion in
theorem proof_code_specialization :
    (binder domain point).refl.thenMap (proofCode domain point) = (reflexiveIdentity domain point).code :=
  (congrArg (binder domain point).refl.thenMap (host.identity.sound proofConversion)).trans
    ((proof_domain_specialization domain point family endpointReflexive).trans (host.identity.sound reflexivityConversion).symm)

/-- The only remaining proof-coordinate condition compares the
actual checked terms in the universal decoded family, after the
code comparison has been derived from the selected source branches. -/
def ProofValueCompatibility : Prop :=
  (binder domain point).refl.thenMap ((nativeProof domain point).term.name.thenMap
    (Russell.decoded.reindexFamilyMap (proofCode domain point)).value) =
  (reflexivityProof domain point).term.name.thenMap
    (Russell.decoded.reindexFamilyMap (reflexiveIdentity domain point).code).value

def pulledNativeProof : MemberAt ((binder domain point).refl.thenMap (proofCode domain point)) :=
  SignatureLexical.member (binder domain point).refl (proofCode domain point)
    ((binder domain point).refl.thenMap (nativeProof domain point).term.name)
    (fun entry => (nativeProof domain point).atParameter ((binder domain point).refl.apply entry))

/-- Substitute reflexivity in the actual opened proof and interpret
the result using the strict code equality for the selected branches. -/
noncomputable def specializedProof
    (codeEquality : (binder domain point).refl.thenMap (proofCode domain point) = (reflexiveIdentity domain point).code) :
    MemberAt (reflexiveIdentity domain point).code :=
  codeEquality ▸ pulledNativeProof domain point

theorem specialized_proof_universal
    (codeEquality : (binder domain point).refl.thenMap (proofCode domain point) = (reflexiveIdentity domain point).code) :
    (specializedProof domain point codeEquality).term.name.thenMap
      (Russell.decoded.reindexFamilyMap (reflexiveIdentity domain point).code).value =
    (binder domain point).refl.thenMap ((nativeProof domain point).term.name.thenMap
      (Russell.decoded.reindexFamilyMap (proofCode domain point)).value) := by
  let refl := (binder domain point).refl
  let selected := refl.thenMap (nativeProof domain point).term.name
  let projects := fun {d : Nat} (entry : scope.total.At d) => (nativeProof domain point).atParameter (refl.apply entry)
  have comparison := congrArg (pulledNativeProof domain point).term.name.thenMap
    (native_map_universal refl (proofCode domain point))
  have retains : (pulledNativeProof domain point).term.name.thenMap
      (SignatureLexical.decodedMap refl (proofCode domain point)).value = selected :=
    Map.equal_of_apply_eq (SignatureLexical.member_reads refl (proofCode domain point) selected projects)
  exact (cast_member_universal codeEquality (pulledNativeProof domain point)).trans
    (comparison.symm.trans (congrArg (fun name => name.thenMap (Russell.decoded.reindexFamilyMap (proofCode domain point)).value) retains))

private theorem equal_member_names_after_cast {Γ : Context.{u}} {A B : Fibrant.{u+1,u} Γ}
    (same : A = B) (first next : SectionAt A)
    (names : (cast (congrArg SectionAt same) first).term.name = (cast (congrArg SectionAt same) next).term.name) :
    first.term.name = next.term.name := by
  cases same
  exact names

private theorem equal_member_proof_names {Γ : Context.{u}} (identity : MemberIdentity Γ)
    (first next : MemberAt identity.code)
    (cubes : ∀ {d} (entry : Γ.At d), ((memberProof identity first).apply entry).2.value =
      ((memberProof identity next).apply entry).2.value) :
    first.term.name = next.term.name := by
  let left : SectionAt identity.family := cast (congrArg SectionAt identity.code_decodes) first
  let right : SectionAt identity.family := cast (congrArg SectionAt identity.code_decodes) next
  apply equal_member_names_after_cast identity.code_decodes
  apply Map.equal_of_apply_eq
  intro d entry
  have sameBase : ((memberProof identity first).apply entry).1 = ((memberProof identity next).apply entry).1 :=
    (SignatureKaposiKovacsDisplayedRules.memberProof_over identity first entry).trans
      (SignatureKaposiKovacsDisplayedRules.memberProof_over identity next entry).symm
  have sameValue : (memberProof identity first).apply entry = (memberProof identity next).apply entry :=
    Sigma.ext sameBase (PathLine.Member.heq_value sameBase (cubes entry))
  let decode := SmallDisplayedPaths.decodeMap identity.ambient identity.line
  have encoded := congrArg decode.apply sameValue
  have before : decode.apply ((memberProof identity first).apply entry) = left.term.name.apply entry :=
    Sigma.ext rfl (heq_of_eq (left.term.name.apply entry).2.decode_encode)
  have after : decode.apply ((memberProof identity next).apply entry) = right.term.name.apply entry :=
    Sigma.ext rfl (heq_of_eq (right.term.name.apply entry).2.decode_encode)
  exact before.symm.trans (encoded.trans after)

/-- Exact proof compatibility can be checked on the whole resulting
cube in the one selected compact identity. Both terms are already
over the same parameter, so their signed witnesses are determined. -/
theorem proof_value_iff_specialized_cube
    (codeEquality : (binder domain point).refl.thenMap (proofCode domain point) = (reflexiveIdentity domain point).code) :
    ProofValueCompatibility domain point ↔
      ∀ {d} (entry : scope.total.At d),
        ((memberProof (reflexiveIdentity domain point) (specializedProof domain point codeEquality)).apply entry).2.value =
          ((memberProof (reflexiveIdentity domain point) (reflexivityProof domain point)).apply entry).2.value := by
  let identity := reflexiveIdentity domain point
  let pull := specializedProof domain point codeEquality
  let old := reflexivityProof domain point
  let read := (Russell.decoded.reindexFamilyMap identity.code).value
  have published := specialized_proof_universal domain point codeEquality
  constructor
  · intro accepted
    have observed : pull.term.name.thenMap read = old.term.name.thenMap read := published.trans accepted
    have names : pull.term.name = old.term.name := Map.equal_of_apply_eq fun entry =>
      (Russell.decoded.reindexLift identity.code).ext
        ((pull.atParameter entry).trans (old.atParameter entry).symm)
        (congrArg (fun map => map.apply entry) observed)
    have overNames {A B : Fibrant.{u+1,u} scope.total} (same : A = B) (first next : SectionAt A)
        (names : first.term.name = next.term.name) :
        (cast (congrArg SectionAt same) first).term.name = (cast (congrArg SectionAt same) next).term.name := by
      cases same
      exact names
    have actual := overNames identity.code_decodes pull old names
    intro d entry
    exact congrArg (fun map => ((SmallDisplayedPaths.encodeMap identity.ambient identity.line).apply (map.apply entry)).2.value) actual
  · intro cubes
    have names := equal_member_proof_names identity pull old cubes
    exact published.symm.trans (congrArg (fun name => name.thenMap read) names)

/-- It is enough that the common compact identity's decoder commutes
with the selected strict transport. The equality of the underlying
reflexive cubes is already proved independently. -/
theorem proof_value_of_decoding_square
    (codeEquality : (binder domain point).refl.thenMap (proofCode domain point) = (reflexiveIdentity domain point).code)
    (square : ∀ {d} (entry : scope.total.At d),
      ((memberProof (reflexiveIdentity domain point) (specializedProof domain point codeEquality)).apply entry).2.value =
        (SignatureLexical.decodedMap (forget domain point) domain.code.name).value.apply
          (((memberProof (proofIdentity domain point) (nativeProof domain point)).apply
            ((binder domain point).refl.apply entry)).2.value)) :
    ProofValueCompatibility domain point :=
  (proof_value_iff_specialized_cube domain point codeEquality).mpr fun entry =>
    (square entry).trans (native_proof_cubes_specialize domain point entry)

theorem reflexive_operands (proof : ProofValueCompatibility domain point) :
    ReflexiveOperands domain point (openedBranch domain point family endpointReflexive) proofConversion
      (reflexiveBranch domain point family) reflexivityConversion :=
  ReflexiveOperands.ofUniversal domain point (openedBranch domain point family endpointReflexive) proofConversion
    (reflexiveBranch domain point family) reflexivityConversion (function_specialization domain point family) proof

open SignatureKaposiKovacsDisplayedProofMotive (checkedProof checkedReflexivity motive_at_reflexivity)

theorem body_specialization (proof : ProofValueCompatibility domain point) :
    let branch := openedBranch domain point family endpointReflexive
    let companion := reflexiveBranch domain point family
    (binder domain point).refl.thenMap (branch.app (checkedProof domain point branch proofConversion)).name =
      (companion.app (checkedReflexivity domain point companion reflexivityConversion)).name :=
  motive_at_reflexivity domain point (openedBranch domain point family endpointReflexive) proofConversion
    (reflexiveBranch domain point family) reflexivityConversion
      (reflexive_operands domain point family endpointReflexive proofConversion reflexivityConversion proof)

section NativeBeta

open SignatureKaposiKovacsDisplayedProofMotive (Native motiveSource reflexiveSource)

variable {methodSource : RawTerm}
  (result : CheckedCode host over (reflexiveSource slot domainSource pointSource))
  (method : LiftedMember over result.code result.witness host methodSource)
  (proof : ProofValueCompatibility domain point)

noncomputable def nativeBeta :
    Native domain point (openedBranch domain point family endpointReflexive) proofConversion
      (reflexiveBranch domain point family) reflexivityConversion
      (reflexive_operands domain point family endpointReflexive proofConversion reflexivityConversion proof) result method :=
  SignatureKaposiKovacsDisplayedProofMotive.native domain point (openedBranch domain point family endpointReflexive) proofConversion
    (reflexiveBranch domain point family) reflexivityConversion
    (reflexive_operands domain point family endpointReflexive proofConversion reflexivityConversion proof) result method

/-- The ordinary checker reads the complete written β over the two
branches generated from the same original declared function. -/
theorem native_beta_reads :
    let reading := (nativeBeta domain point family endpointReflexive proofConversion reflexivityConversion result method proof).reading
    RawTerm.elaborate host scope (.memberBeta domainSource pointSource (motiveSource slot) methodSource) =
      some (.core (SignatureSurface.Binding.beta reading.data reading.body reading.converted)) :=
  SignatureKaposiKovacsDisplayedProofMotive.native_beta_reads domain point (openedBranch domain point family endpointReflexive) proofConversion
    (reflexiveBranch domain point family) reflexivityConversion
    (reflexive_operands domain point family endpointReflexive proofConversion reflexivityConversion proof) result method

end NativeBeta

end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedProofMotiveNative
