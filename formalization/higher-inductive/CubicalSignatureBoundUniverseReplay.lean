import CubicalSignatureFormationAtomicReplay
import CubicalSignatureDeclaredVariableReplay

namespace NatCubical.Glue.Sections.SignatureBoundUniverseReplay

open SignatureIdentityCompiler (CodeIdentity Context)
open SignatureSurface (LargePathAt Synthesized Term)
open SignatureLargeFormations (Formed)
open SignatureLexicalTypeClosure (TypeAt TypeForm Value)
open SignatureLargeApplication (Over codePathLine)
open SignatureDeclaredVariableReplay (BoundTransport bindMap boundTerm_along)
open SignatureFormationAtomicReplay (typeUniverse universeFamily_reindex codeIdentity codeIdentity_cube)
open ConstructorIdentityIntegration (NamedLine)

universe u

noncomputable section

variable {Γ Δ X Y : Context.{u}} (change : Map Δ Γ) (base : Map Y X)
  {first : Map Γ X} {later : Map Δ Y}

section UniverseCase

set_option hygiene false in
local notation "Universe" region:arg => (TypeForm.universeType : TypeForm region).formed

/-- The lexical reader projects the actual code from a universe member. -/
def universeCode (entry : Term Γ (Universe X).total) : Term Γ russellUniverse.{u} :=
  entry.follow ⟨fun cube => cube.2, fun _ _ => rfl⟩

variable (original : Term Γ (Universe X).total) (shifted : Term Δ (Universe Y).total)
  (originalAt : Over (Universe X).projection first original)
  (shiftedAt : Over (Universe Y).projection later shifted)

set_option hygiene false in
local notation "OldValue" =>
  Value.bound ⟨X, .universeType, first⟩ original originalAt
set_option hygiene false in
local notation "NextValue" =>
  Value.bound ⟨Y, .universeType, later⟩ shifted shiftedAt

theorem universe_eraseCore :
    (OldValue).eraseCore = some (.code (universeCode original)) :=
  rfl

private theorem universe_payload {d : Nat} (entry : (Universe Y).total.At d) :
    (((typeUniverse base).project.value.apply entry).2) = entry.2 :=
  eq_of_heq ((Formed.universeFamily X).family.realizedMap_value base
    (congrArg Fibrant.family (universeFamily_reindex base)) entry)

variable (parameters : later.thenMap base = change.thenMap first)
  (named : shifted.name.thenMap (typeUniverse base).project.value = change.thenMap original.name)

include parameters named in
/-- These are the same parameter and term squares used to relate the
two historically declared universe variables. -/
theorem universe_transport : BoundTransport change (OldValue) (NextValue) :=
  .along (typeUniverse base).project ⟨(typeUniverse base).lift⟩ parameters named

include named in
theorem universe_name_along :
    (universeCode shifted).name = change.thenMap (universeCode original).name := by
  apply Map.equal_of_apply_eq
  intro d sample
  have same := congrArg (fun map => (map.apply sample).2) named
  exact (universe_payload base (shifted.name.apply sample)).symm.trans same

include named in
/-- The actual outputs of lexical erasure retain the independently
checked code names under the contextual change. -/
theorem universe_eraseCore_along :
    (OldValue).eraseCore = some (.code (universeCode original)) ∧
    (NextValue).eraseCore = some (.code (universeCode shifted)) ∧
    (universeCode shifted).name = change.thenMap (universeCode original).name :=
  ⟨rfl, rfl, universe_name_along change base original shifted named⟩

end UniverseCase

private theorem namedLine_equal {A : Context.{u}} (first next : NamedLine A russellUniverse.{u})
    (values : @first.value = @next.value) (ends : first.endpoint = next.endpoint) : first = next := by
  cases first
  cases next
  cases values
  cases ends
  rfl

def namedCodeProof {A : Context.{u}} (line : NamedLine A russellUniverse.{u}) : LargePathAt line.codeIdentity :=
  ⟨Term.named line.codeProof, fun _ => rfl⟩

theorem namedCodeProof_reads {A : Context.{u}} (line : NamedLine A russellUniverse.{u}) :
    SignatureLexical.largeLine line.codeIdentity (namedCodeProof line) = line := by
  apply namedLine_equal
  · rfl
  · funext side
    cases side <;> rfl

section CodeIdentityCase

variable (oldFirst oldLast : Term X russellUniverse.{u}) (newFirst newLast : Term Y russellUniverse.{u})
  (firstName : newFirst.name = base.thenMap oldFirst.name) (lastName : newLast.name = base.thenMap oldLast.name)

set_option hygiene false in
local notation "OldForm" => TypeForm.codeIdentity oldFirst oldLast
set_option hygiene false in
local notation "NextForm" => TypeForm.codeIdentity newFirst newLast
set_option hygiene false in
local notation "Comparison" => codeIdentity base oldFirst oldLast newFirst newLast firstName lastName

variable (original : Term Γ (OldForm).formed.total) (shifted : Term Δ (NextForm).formed.total)
  (originalAt : Over (OldForm).formed.projection first original)
  (shiftedAt : Over (NextForm).formed.projection later shifted)

set_option hygiene false in
local notation "OldValue" => Value.bound ⟨X, OldForm, first⟩ original originalAt
set_option hygiene false in
local notation "NextValue" => Value.bound ⟨Y, NextForm, later⟩ shifted shiftedAt
set_option hygiene false in
local notation "OriginalLine" => codePathLine first ⟨oldFirst.name, oldLast.name⟩ original originalAt
set_option hygiene false in
local notation "ShiftedLine" => codePathLine later ⟨newFirst.name, newLast.name⟩ shifted shiftedAt

variable (parameters : later.thenMap base = change.thenMap first)
  (named : shifted.name.thenMap (Comparison).project.value = change.thenMap original.name)

include parameters named in
theorem codeIdentity_transport : BoundTransport change (OldValue) (NextValue) :=
  .along (Comparison).project ⟨(Comparison).lift⟩ parameters named

include parameters named in
/-- The formed square compares the whole native line in the common
Russell universe, including its two named endpoints. -/
theorem codeIdentity_line_along :
    (ShiftedLine) = (OriginalLine).substitute change := by
  apply namedLine_equal
  · funext d sample
    have payload := codeIdentity_cube base oldFirst oldLast newFirst newLast firstName lastName (shifted.name.apply sample)
    have selected := congrArg (fun map => map.apply sample) named
    exact payload.symm.trans (congrArg (fun cube => cube.2.value.2) selected)
  · funext side
    cases side
    · exact (congrArg later.thenMap firstName).trans (congrArg (fun map => map.thenMap oldFirst.name) parameters)
    · exact (congrArg later.thenMap lastName).trans (congrArg (fun map => map.thenMap oldLast.name) parameters)

include parameters named in
/-- Erasure returns actual code path terms whose complete lines are
related by the original contextual base change. -/
theorem codeIdentity_eraseCore_along :
    (OldValue).eraseCore = some (.codePath (OriginalLine).codeIdentity (namedCodeProof (OriginalLine))) ∧
    (NextValue).eraseCore = some (.codePath (ShiftedLine).codeIdentity (namedCodeProof (ShiftedLine))) ∧
    SignatureLexical.largeLine (ShiftedLine).codeIdentity (namedCodeProof (ShiftedLine)) =
      (SignatureLexical.largeLine (OriginalLine).codeIdentity (namedCodeProof (OriginalLine))).substitute change := by
  refine ⟨rfl, rfl, ?_⟩
  rw [namedCodeProof_reads, namedCodeProof_reads]
  exact codeIdentity_line_along change base oldFirst oldLast newFirst newLast firstName lastName
    original shifted originalAt shiftedAt parameters named

end CodeIdentityCase

section FreshVariables

/-- The actual generic universe variables introduced by the two
declarations erase to codes related by the declaration square. -/
theorem universe_boundVariable_eraseCore_along :
    let old : TypeForm X := .universeType
    let next : TypeForm Y := .universeType
    let square := bindMap old next base (typeUniverse base).project
    ∃ oldCode nextCode,
      (Value.boundVariable (TypeAt.here old)).eraseCore = some (.code oldCode) ∧
      (Value.boundVariable (TypeAt.here next)).eraseCore = some (.code nextCode) ∧
      nextCode.name = square.value.thenMap oldCode.name := by
  dsimp only
  let old : TypeForm X := .universeType
  let next : TypeForm Y := .universeType
  let square := bindMap old next base (typeUniverse base).project
  have names := (boundTerm_along old next base (typeUniverse base).project).symm
  exact ⟨_, _, universe_eraseCore_along square.value base (Value.boundTerm (TypeAt.here old))
    (Value.boundTerm (TypeAt.here next)) (Value.boundTerm_over (TypeAt.here old))
    (Value.boundTerm_over (TypeAt.here next)) names⟩

/-- The new generic code-path variables erase to the entire path
selected at the two actual declaration scopes. -/
theorem codeIdentity_boundVariable_eraseCore_along
    (oldFirst oldLast : Term X russellUniverse.{u}) (newFirst newLast : Term Y russellUniverse.{u})
    (firstName : newFirst.name = base.thenMap oldFirst.name) (lastName : newLast.name = base.thenMap oldLast.name) :
    let old := TypeForm.codeIdentity oldFirst oldLast
    let next := TypeForm.codeIdentity newFirst newLast
    let square := bindMap old next base (codeIdentity base oldFirst oldLast newFirst newLast firstName lastName).project
    ∃ (oldIdentity : CodeIdentity (TypeAt.here old).atCurrent.total) (oldProof : LargePathAt oldIdentity)
      (nextIdentity : CodeIdentity (TypeAt.here next).atCurrent.total) (nextProof : LargePathAt nextIdentity),
      (Value.boundVariable (TypeAt.here old)).eraseCore = some (.codePath oldIdentity oldProof) ∧
      (Value.boundVariable (TypeAt.here next)).eraseCore = some (.codePath nextIdentity nextProof) ∧
      SignatureLexical.largeLine nextIdentity nextProof =
        (SignatureLexical.largeLine oldIdentity oldProof).substitute square.value := by
  dsimp only
  let old := TypeForm.codeIdentity oldFirst oldLast
  let next := TypeForm.codeIdentity newFirst newLast
  let formed := (codeIdentity base oldFirst oldLast newFirst newLast firstName lastName).project
  let square := bindMap old next base formed
  have parameters : ((TypeAt.here next).atCurrent.projection.thenMap (Map.identityMap Y)).thenMap base =
      square.value.thenMap ((TypeAt.here old).atCurrent.projection.thenMap (Map.identityMap X)) :=
    Map.equal_of_apply_eq fun sample => (square.over sample).symm
  have names := (boundTerm_along old next base formed).symm
  exact ⟨_, _, _, _, codeIdentity_eraseCore_along square.value base oldFirst oldLast newFirst newLast firstName lastName
    (Value.boundTerm (TypeAt.here old)) (Value.boundTerm (TypeAt.here next))
    (Value.boundTerm_over (TypeAt.here old)) (Value.boundTerm_over (TypeAt.here next)) parameters names⟩

end FreshVariables

end
end NatCubical.Glue.Sections.SignatureBoundUniverseReplay
