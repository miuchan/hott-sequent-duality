import CubicalObservationTowerReplacement

namespace NatCubical.DependentVectors

open SimpleFunctions (Ty)

local instance : DecidableEq (SimpleFunctions.Term Γ d A) := SimpleFunctions.termDecidableEq

deriving instance DecidableEq for Family

/-- The ordered shape retains constructor data and hidden type indices,
    while omitting proofs of result and constructor equations. -/
private inductive TermShape : List Ty → Nat → Type
  | base (type : Ty) (value : SimpleFunctions.Term Γ d type) : TermShape Γ d
  | nilOf (length : NatIndex Γ d) : TermShape Γ d
  | replicate (length : NatIndex Γ d) (value : TermShape Γ d) : TermShape Γ d
  | cons (length : NatIndex Γ d) (first rest : TermShape Γ d) : TermShape Γ d
  | head (length : NatIndex Γ d) (value : TermShape Γ d) : TermShape Γ d
  | tail (length : NatIndex Γ d) (value : TermShape Γ d) : TermShape Γ d
  | lam (family : Family (.nat :: Γ) d) (body : TermShape (.nat :: Γ) d) : TermShape Γ d
  | appOf (family : Family (.nat :: Γ) d) (result : Family Γ d)
      (function : TermShape Γ d) (index : NatIndex Γ d) : TermShape Γ d

deriving instance DecidableEq for TermShape

private def Term.literalShape : Term Γ d family → TermShape Γ d
  | .base (type := type) value => .base type value
  | .nilOf length _ => .nilOf length
  | .replicate length value => .replicate length value.literalShape
  | .cons (length := length) first rest => .cons length first.literalShape rest.literalShape
  | .head (length := length) value => .head length value.literalShape
  | .tail (length := length) value => .tail length value.literalShape
  | .lam (body := family) value => .lam family value.literalShape
  | .appOf (body := family) (result := result) function index _ =>
    .appOf family result function.literalShape index

private theorem Term.literalShape_reflect {left : Term Γ d family} {right : Term Γ d other}
    (same : left.literalShape = right.literalShape) : family = other ∧ HEq left right := by
  induction left with
  | base value =>
    cases right <;> simp [Term.literalShape] at same
    obtain ⟨types, values⟩ := same
    cases types
    cases values
    exact ⟨rfl, HEq.rfl⟩
  | nilOf length guard =>
    cases right <;> simp [Term.literalShape] at same
    cases same
    exact ⟨rfl, HEq.rfl⟩
  | replicate length value ih =>
    cases right <;> simp [Term.literalShape] at same
    obtain ⟨lengths, shapes⟩ := same
    cases lengths
    cases (ih shapes).2
    exact ⟨rfl, HEq.rfl⟩
  | cons first rest ihFirst ihRest =>
    cases right <;> simp [Term.literalShape] at same
    obtain ⟨lengths, firstShape, restShape⟩ := same
    cases lengths
    cases (ihFirst firstShape).2
    cases (ihRest restShape).2
    exact ⟨rfl, HEq.rfl⟩
  | head value ih =>
    cases right <;> simp [Term.literalShape] at same
    obtain ⟨lengths, shapes⟩ := same
    cases lengths
    cases (ih shapes).2
    exact ⟨rfl, HEq.rfl⟩
  | tail value ih =>
    cases right <;> simp [Term.literalShape] at same
    obtain ⟨lengths, shapes⟩ := same
    cases lengths
    cases (ih shapes).2
    exact ⟨rfl, HEq.rfl⟩
  | lam value ih =>
    cases right <;> simp [Term.literalShape] at same
    obtain ⟨families, bodies⟩ := same
    cases families
    cases (ih bodies).2
    exact ⟨rfl, HEq.rfl⟩
  | appOf function index cut ih =>
    cases right <;> simp [Term.literalShape] at same
    obtain ⟨families, results, functions, indices⟩ := same
    cases families
    cases results
    cases (ih functions).2
    cases indices
    exact ⟨rfl, HEq.rfl⟩

def dependentTermDecidableEq : DecidableEq (Term Γ d family) := fun left right =>
  decidable_of_iff (left.literalShape = right.literalShape)
    ⟨fun same => eq_of_heq (Term.literalShape_reflect same).2, congrArg Term.literalShape⟩

local instance : DecidableEq (Term Γ d family) := dependentTermDecidableEq

private inductive LocalShape : List Ty → Nat → Type
  | inherited (family : Family Γ d) (value : Term Γ d family) : LocalShape Γ d
  | var (family : Family Γ d) (position : Nat) : LocalShape Γ d
  | cons (length : NatIndex Γ d) (first rest : LocalShape Γ d) : LocalShape Γ d
  | head (length : NatIndex Γ d) (value : LocalShape Γ d) : LocalShape Γ d
  | tail (length : NatIndex Γ d) (value : LocalShape Γ d) : LocalShape Γ d
  | replicate (length : NatIndex Γ d) (value : LocalShape Γ d) : LocalShape Γ d
  | lamOf (lifted : LocalContext (.nat :: Γ) d) (family : Family (.nat :: Γ) d)
      (body : LocalShape (.nat :: Γ) d) : LocalShape Γ d
  | appOf (family : Family (.nat :: Γ) d) (result : Family Γ d)
      (function : LocalShape Γ d) (index : NatIndex Γ d) : LocalShape Γ d

deriving instance DecidableEq for LocalShape

private def LocalTerm.literalShape : LocalTerm Γ d ctx family → LocalShape Γ d
  | .inherited (type := family) value => .inherited family value
  | .var (type := family) name => .var family name.position
  | .cons (length := length) first rest => .cons length first.literalShape rest.literalShape
  | .head (length := length) value => .head length value.literalShape
  | .tail (length := length) value => .tail length value.literalShape
  | .replicate length value => .replicate length value.literalShape
  | .lamOf (lifted := lifted) (body := family) value _ => .lamOf lifted family value.literalShape
  | .appOf (body := family) (result := result) function index _ =>
    .appOf family result function.literalShape index

private theorem LocalTerm.literalShape_reflect {left : LocalTerm Γ d ctx family} {right : LocalTerm Γ d ctx other}
    (same : left.literalShape = right.literalShape) : family = other ∧ HEq left right := by
  induction left with
  | inherited value =>
    cases right <;> simp [LocalTerm.literalShape] at same
    obtain ⟨families, values⟩ := same
    cases families
    cases values
    exact ⟨rfl, HEq.rfl⟩
  | var name =>
    cases right <;> simp [LocalTerm.literalShape] at same
    obtain ⟨families, positions⟩ := same
    cases families
    have names := LocalVar.heq_of_position rfl rfl positions
    cases names
    exact ⟨rfl, HEq.rfl⟩
  | cons first rest ihFirst ihRest =>
    cases right <;> simp [LocalTerm.literalShape] at same
    obtain ⟨lengths, firstShape, restShape⟩ := same
    cases lengths
    cases (ihFirst firstShape).2
    cases (ihRest restShape).2
    exact ⟨rfl, HEq.rfl⟩
  | head value ih =>
    cases right <;> simp [LocalTerm.literalShape] at same
    obtain ⟨lengths, shapes⟩ := same
    cases lengths
    cases (ih shapes).2
    exact ⟨rfl, HEq.rfl⟩
  | tail value ih =>
    cases right <;> simp [LocalTerm.literalShape] at same
    obtain ⟨lengths, shapes⟩ := same
    cases lengths
    cases (ih shapes).2
    exact ⟨rfl, HEq.rfl⟩
  | replicate length value ih =>
    cases right <;> simp [LocalTerm.literalShape] at same
    obtain ⟨lengths, shapes⟩ := same
    cases lengths
    cases (ih shapes).2
    exact ⟨rfl, HEq.rfl⟩
  | lamOf value extension ih =>
    cases right <;> simp [LocalTerm.literalShape] at same
    obtain ⟨telescopes, families, bodies⟩ := same
    cases telescopes
    cases families
    cases (ih bodies).2
    exact ⟨rfl, HEq.rfl⟩
  | appOf function index cut ih =>
    cases right <;> simp [LocalTerm.literalShape] at same
    obtain ⟨families, results, functions, indices⟩ := same
    cases families
    cases results
    cases (ih functions).2
    cases indices
    exact ⟨rfl, HEq.rfl⟩

/-- Literal equality of proof-erased, intrinsically typed local terms. -/
def localTermDecidableEq : DecidableEq (LocalTerm Γ d ctx family) := fun left right =>
  decidable_of_iff (left.literalShape = right.literalShape)
    ⟨fun same => eq_of_heq (LocalTerm.literalShape_reflect same).2, congrArg LocalTerm.literalShape⟩

local instance : DecidableEq (LocalTerm Γ d ctx family) := localTermDecidableEq

deriving instance DecidableEq for ObservationTower

end NatCubical.DependentVectors
