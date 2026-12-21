import CubicalSignatureMemberIdentitySubstitution

namespace NatCubical.Glue.Sections.SignatureIdentityCompiler.MemberIdentity

universe u

noncomputable section

variable {Γ Δ : Context.{u}} (identity : MemberIdentity Γ) (change : Map Δ Γ)

private def retagTotal {S : Context.{u}} {A B : Fibrant.{u+1,u} S} (same : A = B) :
    Map A.family.total B.family.total := same ▸ Map.identityMap A.family.total

private theorem retag_parameter {S : Context.{u}} {A B : Fibrant.{u+1,u} S} (same : A = B)
    {d : Nat} (value : A.family.total.At d) : ((retagTotal same).apply value).1 = value.1 := by
  cases same
  rfl

private theorem retag_payload {S : Context.{u}} {A B : Fibrant.{u+1,u} S} (same : A = B)
    {d : Nat} (value : A.family.total.At d) : HEq ((retagTotal same).apply value).2 value.2 := by
  cases same
  rfl

def proofDecode : Map (Russell.decodeFibrant identity.code).family.total identity.line.displayed.total :=
  (retagTotal identity.code_decodes).thenMap (SmallDisplayedPaths.encodeMap identity.ambient identity.line)

theorem proof_decode_parameter {d : Nat} (value : (Russell.decodeFibrant identity.code).family.total.At d) :
    ((proofDecode identity).apply value).1 = value.1 :=
  retag_parameter identity.code_decodes value

theorem proof_decode_eq_member (proof : SignatureSurface.MemberAt identity.code) :
    proof.term.name.thenMap (proofDecode identity) =
      (cast (congrArg SignatureSurface.SectionAt identity.code_decodes) proof).term.name.thenMap
        (SmallDisplayedPaths.encodeMap identity.ambient identity.line) := by
  suffices ∀ (other : Fibrant.{u+1,u} Γ) (equal : Russell.decodeFibrant identity.code = other),
      (cast (congrArg SignatureSurface.SectionAt equal) proof).term.name = proof.term.name.thenMap (retagTotal equal) by
    exact congrArg (fun name => name.thenMap (SmallDisplayedPaths.encodeMap identity.ambient identity.line))
      (this _ identity.code_decodes).symm
  intro _ equal
  cases equal
  rfl

theorem decoded_proof_substitute : (Russell.decodeFibrant identity.code).reindex change =
    Russell.decodeFibrant (identity.substitute change).code :=
  ((⟨Russell.decoded, Russell.decodedKan⟩ : Fibrant.{u+1,u} russellUniverse.{u}).reindex_compose identity.code change).trans
    (congrArg Russell.decodeFibrant (identity.substitute_code change).symm)

/-- The original code reads the actual proof selected after the
cut. This is the realized map of the strict Russell code change. -/
def proofValueProjection : FamilyMap (Russell.decodeFibrant (identity.substitute change).code).family.projection
    (Russell.decodeFibrant identity.code).family.projection change :=
  (Russell.decodeFibrant identity.code).family.realizedMap change
    (congrArg Fibrant.family (decoded_proof_substitute identity change))

private theorem namedComparison {A B C D : Context.{u}} {original : Fibrant.{u+1,u} A}
    (line : PathLine B original.family.projection) (base : Map D B) (ambient : Map C A)
    (shape : PathLine.LinePull line base ambient) {named : Fibrant.{u+1,u} C}
    (equal : original.reindex ambient = named) :
    StrictSmallDisplayedPaths.Comparison original.family line named.family
      (StrictSmallDisplayedPaths.namedLine original line base ambient shape equal) base := by
  cases equal
  exact StrictSmallDisplayedPaths.Comparison.ofLinePull ambient shape

theorem substitution_comparison : StrictSmallDisplayedPaths.Comparison identity.ambient.family identity.line
    (identity.substitute change).ambient.family (identity.substitute change).line change :=
  (identity.substituted_line change) ▸ namedComparison identity.line change change (identity.substitutionShape change)
    (identity.substitute_ambient change)

private theorem at_payload {A : Type (u+1)} {P : A → Type u} {q r : A} (same : q = r) (value : P q) :
    HEq (show P r from same ▸ value) value := by cases same; rfl

private theorem at_payload_encode {A B : Context.{u}} {family : Fibrant.{u+1,u} A}
    (line : PathLine B family.family.projection) {d : Nat} {q r : B.At d}
    (same : q = r) (value : SmallDisplayedPaths.Member family line q) :
    (SmallDisplayedPaths.Member.encode (family := family) (show SmallDisplayedPaths.Member family line r from same ▸ value)).value =
      (SmallDisplayedPaths.Member.encode (family := family) value).value := by
  cases same
  rfl

/-- The strict code projection preserves the entire selected native
proof cube under an arbitrary contextual substitution. -/
theorem proof_projection_cube {d : Nat} (value : (Russell.decodeFibrant (identity.substitute change).code).family.total.At d) :
    ((proofDecode identity).apply ((proofValueProjection identity change).value.apply value)).2.value =
      (SignatureLexical.decodedMap change identity.type).value.apply
        (((proofDecode (identity.substitute change)).apply value).2.value) := by
  let next := identity.substitute change
  let project := proofValueProjection identity change
  let prior := project.value.apply value
  let fullPrior := (retagTotal identity.code_decodes).apply prior
  let fullNext := (retagTotal next.code_decodes).apply value
  have earlier : fullPrior.1 = change.apply value.1 := (retag_parameter identity.code_decodes prior).trans (project.over value)
  have later : fullNext.1 = value.1 := retag_parameter next.code_decodes value
  let old : SmallDisplayedPaths.Member identity.ambient identity.line (change.apply value.1) := earlier ▸ fullPrior.2
  let selected : SmallDisplayedPaths.Member next.ambient next.line value.1 := later ▸ fullNext.2
  let whole := (SmallDisplayedPaths.Member.encode (family := next.ambient) selected).value
  have original := (Russell.decodeFibrant identity.code).family.realizedMap_value change
    (congrArg Fibrant.family (decoded_proof_substitute identity change)) value
  have payload : HEq old selected :=
    (at_payload earlier fullPrior.2).trans ((retag_payload identity.code_decodes prior).trans
      (original.trans ((retag_payload next.code_decodes value).symm.trans (at_payload later fullNext.2).symm)))
  let ambient := SignatureLexical.decodedMap change identity.type
  have elements := (identity.substitution_comparison change).values value.1 payload
  have localValue : HEq (ambient.value.apply whole).2 whole.2 :=
    identity.ambient.family.realizedMap_value change (congrArg Fibrant.family (identity.substitute_ambient change)) whole
  have base : identity.line.line (change.apply value.1) = (ambient.value.apply whole).1 :=
    ((change.natural value.1 BoundSides.CubeSub.weaken).trans (ambient.over whole).symm)
  have equal : (SmallDisplayedPaths.Member.encode (family := identity.ambient) old).value = ambient.value.apply whole :=
    Sigma.ext base (elements.trans localValue.symm)
  exact (at_payload_encode identity.line earlier fullPrior.2).symm.trans
    (equal.trans (congrArg ambient.value.apply (at_payload_encode next.line later fullNext.2)))

omit change in
theorem proof_decode_injective {d : Nat} {left right : (Russell.decodeFibrant identity.code).family.total.At d}
    (parameter : left.1 = right.1)
    (cube : ((proofDecode identity).apply left).2.value = ((proofDecode identity).apply right).2.value) : left = right := by
  have site := (proof_decode_parameter identity left).trans (parameter.trans (proof_decode_parameter identity right).symm)
  have code : (proofDecode identity).apply left = (proofDecode identity).apply right :=
    Sigma.ext site (PathLine.Member.heq_value site cube)
  have inject {S : Context.{u}} {A B : Fibrant.{u+1,u} S} (same : A = B) {x y : A.family.total.At d}
      (equal : (retagTotal same).apply x = (retagTotal same).apply y) : x = y := by
    cases same
    exact equal
  apply inject identity.code_decodes
  let erase := SmallDisplayedPaths.decodeMap identity.ambient identity.line
  have roundtrip (value : identity.family.family.total.At d) :
      erase.apply ((SmallDisplayedPaths.encodeMap identity.ambient identity.line).apply value) = value :=
    Sigma.ext rfl (heq_of_eq (SmallDisplayedPaths.Member.decode_encode (family := identity.ambient) value.2))
  exact (roundtrip _).symm.trans ((congrArg erase.apply code).trans (roundtrip _))

variable (named : MemberIdentity Δ) (same : identity.substitute change = named)

include same

theorem named_ambient_eq : identity.ambient.reindex change = named.ambient :=
  (identity.substitute_ambient change).trans (congrArg MemberIdentity.ambient same)

def namedAmbientProjection : FamilyMap named.ambient.family.projection identity.ambient.family.projection change :=
  identity.ambient.family.realizedMap change (congrArg Fibrant.family (named_ambient_eq identity change named same))

theorem named_proof_eq : (Russell.decodeFibrant identity.code).reindex change = Russell.decodeFibrant named.code :=
  (decoded_proof_substitute identity change).trans (congrArg (fun source => Russell.decodeFibrant source.code) same)

def namedProofProjection : FamilyMap (Russell.decodeFibrant named.code).family.projection
    (Russell.decodeFibrant identity.code).family.projection change :=
  (Russell.decodeFibrant identity.code).family.realizedMap change (congrArg Fibrant.family (named_proof_eq identity change named same))

theorem named_proof_projection_cube {d : Nat} (value : (Russell.decodeFibrant named.code).family.total.At d) :
    (identity.proofDecode.apply ((namedProofProjection identity change named same).value.apply value)).2.value =
      (namedAmbientProjection identity change named same).value.apply ((named.proofDecode.apply value).2.value) := by
  subst named
  exact proof_projection_cube identity change value

omit same in
private theorem realized_projection_read {A B : Context.{u}} (base : Map B A)
    {before : Map A russellUniverse.{u}} {after : Map B russellUniverse.{u}}
    (type : (Russell.decodeFibrant before).reindex base = Russell.decodeFibrant after)
    (name : base.thenMap before = after) :
    ((Russell.decodeFibrant before).family.realizedMap base (congrArg Fibrant.family type)).value.thenMap
      (Russell.decoded.reindexFamilyMap before).value = (Russell.decoded.reindexFamilyMap after).value := by
  apply Map.equal_of_apply_eq
  intro d value
  let projection := (Russell.decodeFibrant before).family.realizedMap base (congrArg Fibrant.family type)
  have beforeCode := congrArg before.apply (projection.over value)
  have afterCode := congrArg (fun read => read.apply value.1) name
  exact Sigma.ext (beforeCode.trans afterCode)
    ((Russell.decodeFibrant before).family.realizedMap_value base (congrArg Fibrant.family type) value)

theorem named_ambient_projection_read : (namedAmbientProjection identity change named same).value.thenMap
      (Russell.decoded.reindexFamilyMap identity.type).value = (Russell.decoded.reindexFamilyMap named.type).value :=
  realized_projection_read change (named_ambient_eq identity change named same) (congrArg MemberIdentity.type same)

theorem named_proof_projection_read : (namedProofProjection identity change named same).value.thenMap
      (Russell.decoded.reindexFamilyMap identity.code).value = (Russell.decoded.reindexFamilyMap named.code).value :=
  realized_projection_read change (named_proof_eq identity change named same)
    ((identity.substitute_code change).symm.trans (congrArg MemberIdentity.code same))

end
end NatCubical.Glue.Sections.SignatureIdentityCompiler.MemberIdentity
