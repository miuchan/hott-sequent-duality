import CubicalSignatureMemberIdentityProofSubstitution
import CubicalSignatureBasedSourceReindex

namespace NatCubical.Glue.Sections.SignatureLexicalReflexivityRecheck

open PrincipalMatching PrincipalMatching.DecodedConstructors
open LedgerIteration
open BoundSides (CubeSub)
open BasedIdentity
open SignatureIdentityCompiler SignatureSurface
open SignatureBasedSourceReindex (universeRead)
open SignatureLexicalTypeClosure (Value)
open ConstructorIdentityIntegration (NamedLine)

universe m u

noncomputable section

section Geometric

variable {Γ Δ : Context.{u}}

/-- The small identity and its exact proof as synthesized by the
native reflexivity rule. -/
def memberIdentity (code : Map Γ russellUniverse.{u}) (point : MemberAt code) : MemberIdentity Γ :=
  MemberIdentity.reflexive code point.term.name point.atParameter

def memberReflexivity (code : Map Γ russellUniverse.{u}) (point : MemberAt code) :
    MemberAt (memberIdentity code point).code :=
  cast (congrArg SectionAt (memberIdentity code point).code_decodes.symm)
    ⟨Term.named (MemberIdentity.refl code point.term.name point.atParameter), fun _ => rfl⟩

def codeReflexivity (point : Term Γ russellUniverse.{u}) : LargePathAt (CodeIdentity.reflexive point.name) :=
  ⟨Term.named (CodeIdentity.refl point.name), fun _ => rfl⟩

theorem reflectsMember (code : Map Γ russellUniverse.{u}) (point : MemberAt code) :
    Binding.reflectReflexivity (.member code point) =
      some (.member (memberIdentity code point).code (memberReflexivity code point)) :=
  rfl

theorem reflectsCode (point : Term Γ russellUniverse.{u}) :
    Binding.reflectReflexivity (.code point) =
      some (.codePath (CodeIdentity.reflexive point.name) (codeReflexivity point)) :=
  rfl

/-- Decode the actual emitted member in the ambient family. The full
cube is restriction of the original selected point along weakening. -/
theorem member_cube (code : Map Γ russellUniverse.{u}) (point : MemberAt code)
    {d : Nat} (sample : Γ.At d) :
    ((memberIdentity code point).proofDecode.apply ((memberReflexivity code point).term.name.apply sample)).2.value =
      (Russell.decodeFibrant code).family.total.restrict (point.term.name.apply sample) CubeSub.weaken := by
  let identity := memberIdentity code point
  let proof := memberReflexivity code point
  let canonical : SectionAt identity.family :=
    ⟨Term.named (MemberIdentity.refl code point.term.name point.atParameter), fun _ => rfl⟩
  have checked : cast (congrArg SectionAt identity.code_decodes) proof = canonical := by
    unfold proof memberReflexivity canonical
    rw [cast_cast]
    rfl
  have named := identity.proof_decode_eq_member proof
  rw [checked] at named
  let cube := (identity.binder.identityReflexivity.apply sample).2
  exact (congrArg (fun reading => (reading.apply sample).2.value) named).trans
    (congrArg PathLine.Member.value (SmallDisplayedPaths.Member.encode_decode (family := identity.ambient) cube))

/-- The raw universe path carries the whole degenerate cube. -/
theorem code_cube (point : Term Γ russellUniverse.{u}) {d : Nat} (sample : Γ.At d) :
    (SignatureLexical.largeLine (CodeIdentity.reflexive point.name) (codeReflexivity point)).value sample =
      russellUniverse.restrict (point.name.apply sample) CubeSub.weaken :=
  rfl

theorem member_face (code : Map Γ russellUniverse.{u}) (point : MemberAt code)
    {d : Nat} (sample : Γ.At d) (side : Bool) :
    (Russell.decodeFibrant code).family.total.restrict
      (((memberIdentity code point).proofDecode.apply ((memberReflexivity code point).term.name.apply sample)).2.value)
      (CubeSub.close side) = point.term.name.apply sample := by
  rw [member_cube]
  exact restrict_weaken_close _ _ _

variable (change : Map Δ Γ)

section MemberChart

variable {oldCode : Map Γ russellUniverse.{u}} {nextCode : Map Δ russellUniverse.{u}}
  (old : MemberAt oldCode) (next : MemberAt nextCode)
  (type : nextCode = change.thenMap oldCode)
  (coordinates : next.term.name.thenMap (universeRead nextCode) =
    (change.thenMap old.term.name).thenMap (universeRead oldCode))

set_option hygiene false in
local notation "Original" => memberIdentity oldCode old
set_option hygiene false in
local notation "Reindexed" => memberIdentity nextCode next

include type coordinates in
/-- Equal native endpoint charts identify the strict written identity
type after substitution, independently of the two term derivations. -/
theorem member_identity_along : (Original).substitute change = (Reindexed) :=
  MemberIdentity.eq_of_endpoints type.symm
    (((Original).substitute_endpoint change false).trans coordinates.symm)
    (((Original).substitute_endpoint change true).trans coordinates.symm)

include type coordinates in
theorem member_code_along : (Reindexed).code = change.thenMap (Original).code :=
  (congrArg MemberIdentity.code (member_identity_along change old next type coordinates)).symm.trans
    ((Original).substitute_code change)

set_option hygiene false in
local notation "Projection" =>
  (Original).namedAmbientProjection change (Reindexed) (member_identity_along change old next type coordinates)

private theorem member_point_along {d : Nat} (sample : Δ.At d) :
    (Projection).value.apply (next.term.name.apply sample) = old.term.name.apply (change.apply sample) := by
  let selected := next.term.name.apply sample
  apply (Russell.decoded.reindexLift oldCode).ext
  · exact ((Projection).over selected).trans
      ((congrArg change.apply (next.atParameter sample)).trans (old.atParameter (change.apply sample)).symm)
  · have projection := (Original).named_ambient_projection_read change (Reindexed)
      (member_identity_along change old next type coordinates)
    exact (congrArg (fun read => read.apply selected) projection).trans
      (congrArg (fun read => read.apply sample) coordinates)

/-- The actual reflected proof compares after decoding its entire
cube. Both faces restrict to the selected point. -/
theorem member_cube_along {d : Nat} (sample : Δ.At d) :
    (Projection).value.apply
      (((Reindexed).proofDecode.apply ((memberReflexivity nextCode next).term.name.apply sample)).2.value) =
      ((Original).proofDecode.apply ((memberReflexivity oldCode old).term.name.apply (change.apply sample))).2.value := by
  rw [member_cube, member_cube]
  exact ((Projection).value.natural (next.term.name.apply sample) CubeSub.weaken).symm.trans
    (congrArg (fun value => (Original).ambient.family.total.restrict value CubeSub.weaken)
      (member_point_along change old next type coordinates sample))

set_option hygiene false in
local notation "ProofProjection" =>
  (Original).namedProofProjection change (Reindexed) (member_identity_along change old next type coordinates)

/-- In the strict decoded proof family, the two actual reflected
members agree as sections after base change. -/
theorem member_proof_along :
    (memberReflexivity nextCode next).term.name.thenMap (ProofProjection).value =
      change.thenMap (memberReflexivity oldCode old).term.name := by
  apply Map.equal_of_apply_eq
  intro d sample
  let value := (memberReflexivity nextCode next).term.name.apply sample
  apply (Original).proof_decode_injective
  · exact ((ProofProjection).over value).trans
      ((congrArg change.apply ((memberReflexivity nextCode next).atParameter sample)).trans
        ((memberReflexivity oldCode old).atParameter (change.apply sample)).symm)
  · exact ((Original).named_proof_projection_cube change (Reindexed)
      (member_identity_along change old next type coordinates) value).trans
      (member_cube_along change old next type coordinates sample)

include type coordinates in
theorem member_coordinates_along :
    (memberReflexivity nextCode next).term.name.thenMap (universeRead (Reindexed).code) =
      (change.thenMap (memberReflexivity oldCode old).term.name).thenMap (universeRead (Original).code) := by
  have viewed := (Original).named_proof_projection_read change (Reindexed)
    (member_identity_along change old next type coordinates)
  have original := congrArg (fun read => read.thenMap (universeRead (Original).code))
    (member_proof_along change old next type coordinates)
  exact (congrArg (memberReflexivity nextCode next).term.name.thenMap viewed).symm.trans original

end MemberChart

section CodeChart

variable (old : Term Γ russellUniverse.{u}) (next : Term Δ russellUniverse.{u})
  (name : next.name = change.thenMap old.name)

set_option hygiene false in
local notation "Line" point:arg => SignatureLexical.largeLine (CodeIdentity.reflexive (point).name) (codeReflexivity point)

include name in
theorem code_cube_along {d : Nat} (sample : Δ.At d) :
    (Line next).value sample = (Line old).value (change.apply sample) := by
  rw [code_cube, code_cube]
  exact congrArg (fun code => russellUniverse.restrict (code.apply sample) CubeSub.weaken) name

include name in
theorem code_endpoint_along (side : Bool) :
    (Line next).endpoint side = change.thenMap ((Line old).endpoint side) := by
  cases side <;> exact name

include name in
/-- The universe reflexivity proof gives the whole substituted line
with its two prescribed endpoints. -/
theorem code_line_along :
    (Line next) = (Line old).substitute change := by
  have exactLine (first second : NamedLine Δ russellUniverse.{u})
      (values : @first.value = @second.value) (ends : first.endpoint = second.endpoint) : first = second := by
    cases first
    cases second
    cases values
    cases ends
    rfl
  apply exactLine
  · exact funext fun _ => funext fun sample => code_cube_along change old next name sample
  · exact funext (code_endpoint_along change old next name)

end CodeChart

end Geometric

section Source

open SignatureBasedJReplay (coreReadWithOutput)

variable {J : SortCategory.{m,m}} {signature : InterleavedSignature J} {registry : HeadResolution.Registry signature}
  {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains rows}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget rows (domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier registry environment Value}
  {output : SignatureCompleteTerms.OutputReader environment Value}

set_option hygiene false in
local notation "Adapter" => SignatureCompleteSignature.termAdapter environment.localCompiler.identity external
set_option hygiene false in
local notation "Check" => SignatureCompleteTerms.elaborateWithOutput registry environment external full supplier Adapter output
set_option hygiene false in
local notation "ReadCore" => coreReadWithOutput registry environment external full supplier Adapter output

variable {Γ : Context.{u}} {locals : List (Value Γ)} {written : SignatureCompleteTerms.Raw registry}

/-- Re-run the recursive source checker at reflexivity. The exact
option retains both a successful reflection and an invalid input. -/
theorem refl_reads {point : Synthesized Γ}
    (operand : ReadCore Γ locals written = some point) :
    Check Γ locals (.refl written) = (Binding.reflectReflexivity point).map Value.core := by
  rw [SignatureCompleteTerms.elaborateWithOutput]
  change (ReadCore Γ locals written).bind (fun input => (Binding.reflectReflexivity input).map (Adapter).reflect) = _
  rw [operand, Option.bind_some]
  rfl

theorem refl_rechecks {point result : Synthesized Γ}
    (operand : ReadCore Γ locals written = some point)
    (reflected : Binding.reflectReflexivity point = some result) :
    Check Γ locals (.refl written) = some (.core result) :=
  (refl_reads operand).trans (congrArg (Option.map Value.core) reflected)

theorem member_rechecks {code : Map Γ russellUniverse.{u}} {point : MemberAt code}
    (operand : ReadCore Γ locals written = some (.member code point)) :
    Check Γ locals (.refl written) =
      some (.core (.member (memberIdentity code point).code (memberReflexivity code point))) :=
  refl_rechecks operand (reflectsMember code point)

theorem code_rechecks {point : Term Γ russellUniverse.{u}}
    (operand : ReadCore Γ locals written = some (.code point)) :
    Check Γ locals (.refl written) =
      some (.core (.codePath (CodeIdentity.reflexive point.name) (codeReflexivity point))) :=
  refl_rechecks operand (reflectsCode point)

end Source

end
end NatCubical.Glue.Sections.SignatureLexicalReflexivityRecheck
