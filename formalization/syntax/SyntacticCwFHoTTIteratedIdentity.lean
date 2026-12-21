import SyntacticCwFHoTTRelativePath

namespace SyntacticCwF.HoTTComprehension

open HoTTJudgments (substitute_identityType)
open RawBinders (Expr)

variable {Γ Δ X : TelescopeContext}

def identityAt (A : TypeAt Γ) (left right : TermAt A) : TypeAt Γ :=
  ⟨HoTTRaw.identity A.val left.val right.val, .identity A.property left.property right.property⟩

theorem identityAt_pull (A : TypeAt Γ) (left right : TermAt A) (u : Hom X Γ) :
    pullType (identityAt A left right) u = identityAt (pullType A u) (pullTerm u left) (pullTerm u right) :=
  Subtype.ext (substitute_identityType A.val left.val right.val u.val)

/-- At each successor depth the two boundaries are terms of the actual type
    constructed at the previous depth. -/
inductive IdentityBoundary (Γ : TelescopeContext) : Nat → TypeAt Γ → Type where
  | base (A : TypeAt Γ) : IdentityBoundary Γ 0 A
  | next {depth : Nat} {A : TypeAt Γ} : IdentityBoundary Γ depth A → (left right : TermAt A) →
      IdentityBoundary Γ (depth+1) (identityAt A left right)

/-- Reindex every endpoint, including endpoints that are themselves
    iterated identity proofs, by the very same written substitution. -/
def IdentityBoundary.pull (u : Hom X Γ) : {depth : Nat} → {A : TypeAt Γ} → IdentityBoundary Γ depth A →
    IdentityBoundary X depth (pullType A u)
  | _, _, .base A => .base (pullType A u)
  | _, _, .next prior left right =>
    (identityAt_pull _ left right u).symm ▸ .next (prior.pull u) (pullTerm u left) (pullTerm u right)

abbrev Over (A : TypeAt Γ) (u : Hom X Γ) := { f : Hom X (extend A) // thenDo f (project A) = u }

/-- A proof at the prescribed base map names the newest coordinate of an
    actual substitution into the displayed type. -/
def nameOver (A : TypeAt Γ) (u : Hom X Γ) (proof : TermAt (pullType A u)) : Over A u :=
  ⟨pair A u proof, pair_project A u proof⟩

def readOver (A : TypeAt Γ) (u : Hom X Γ) (lift : Over A u) : TermAt (pullType A u) :=
  (congrArg (pullType A) lift.property) ▸ member A lift.val

@[simp] theorem readOver_value (A : TypeAt Γ) (u : Hom X Γ) (lift : Over A u) :
    (readOver A u lift).val = lift.val.val (0 : Fin (Γ.size+1)) := by
  obtain ⟨map, commute⟩ := lift
  subst u
  rfl

@[simp] theorem readOver_nameOver (A : TypeAt Γ) (u : Hom X Γ) (proof : TermAt (pullType A u)) :
    readOver A u (nameOver A u proof) = proof := by
  exact eq_of_heq ((by cases pair_project A u proof; rfl : HEq (readOver A u (nameOver A u proof))
    (member A (nameOver A u proof).val)).trans (pair_member A u proof))

@[simp] theorem nameOver_readOver (A : TypeAt Γ) (u : Hom X Γ) (lift : Over A u) :
    nameOver A u (readOver A u lift) = lift := by
  obtain ⟨f, commute⟩ := lift
  subst u
  exact Subtype.ext (member_pair A f)

def Over.pull {A : TypeAt Γ} {u : Hom X Γ} (lift : Over A u) (v : Hom Δ X) : Over A (thenDo v u) :=
  ⟨thenDo v lift.val, (contexts.assoc v lift.val (project A)).trans (congrArg (thenDo v) lift.property)⟩

/-- Transfer of a proof along a substitution agrees with pulling its
    actual named section. The type comparison is strict substitution fusion. -/
theorem readOver_pull (A : TypeAt Γ) (u : Hom X Γ) (lift : Over A u) (v : Hom Δ X) :
    HEq (readOver A (thenDo v u) (lift.pull v)) (pullTerm v (readOver A u lift)) := by
  have underlying : (readOver A (thenDo v u) (lift.pull v)).val = (pullTerm v (readOver A u lift)).val := by
    change (readOver A (thenDo v u) (lift.pull v)).val = (readOver A u lift).val.substitute v.val
    simp only [readOver_value]
    rfl
  exact sameTerm (pullType_comp A u v).symm underlying
where
  sameTerm {first next : TypeAt Δ} {a : TermAt first} {b : TermAt next}
      (family : first = next) (value : a.val = b.val) : HEq a b := by
    cases family
    exact heq_of_eq (Subtype.ext value)

def pairedOver (A : TypeAt Γ) (u : Hom X Γ) (left right : Over A u) : Hom X (endpoints A) :=
  endpointPair A left.val right.val (left.property.trans right.property.symm)

def identityOver (A : TypeAt Γ) (u : Hom X Γ) (left right : Over A u) : TypeAt X :=
  identityAt (pullType A u) (readOver A u left) (readOver A u right)

/-- Pulling the actual path display back along the ordered pair of sections
    produces exactly the internal identity type of their written coordinates. -/
theorem identityOver_reads (A : TypeAt Γ) (u : Hom X Γ) (left right : Over A u) :
    pullType (pathType A) (pairedOver A u left right) = identityOver A u left right := by
  apply Subtype.ext
  change (pullType (pathType A) (endpointPair A left.val right.val _)).val =
    HoTTRaw.identity (pullType A u).val (readOver A u left).val (readOver A u right).val
  rw [pathType_paired, readOver_value, readOver_value, left.property]

/-- The endpoint tuple and its internal identity family commute with
    substitution of the common base, including both named section coordinates. -/
theorem pairedOver_pull (A : TypeAt Γ) (u : Hom X Γ) (left right : Over A u) (v : Hom Δ X) :
    thenDo v (pairedOver A u left right) = pairedOver A (thenDo v u) (left.pull v) (right.pull v) := by
  apply endpoints_ext A
  · calc
      _ = thenDo v (thenDo (pairedOver A u left right) (leftEndpoint A)) := contexts.assoc _ _ _
      _ = thenDo v left.val := congrArg (thenDo v) (endpointPair_left A _ _ _)
      _ = _ := (endpointPair_left A _ _ _).symm
  · calc
      _ = thenDo v (thenDo (pairedOver A u left right) (rightEndpoint A)) := contexts.assoc _ _ _
      _ = thenDo v right.val := congrArg (thenDo v) (endpointPair_right A _ _ _)
      _ = _ := (endpointPair_right A _ _ _).symm

theorem identityOver_pull (A : TypeAt Γ) (u : Hom X Γ) (left right : Over A u) (v : Hom Δ X) :
    pullType (identityOver A u left right) v = identityOver A (thenDo v u) (left.pull v) (right.pull v) := by
  calc
    _ = pullType (pullType (pathType A) (pairedOver A u left right)) v :=
      congrArg (fun family => pullType family v) (identityOver_reads A u left right).symm
    _ = pullType (pathType A) (thenDo v (pairedOver A u left right)) := pullType_comp _ _ _
    _ = pullType (pathType A) (pairedOver A (thenDo v u) (left.pull v) (right.pull v)) :=
      congrArg (pullType (pathType A)) (pairedOver_pull A u left right v)
    _ = _ := identityOver_reads A (thenDo v u) (left.pull v) (right.pull v)

/-- Naming and reading paths are mutually inverse over the specified
    endpoints. The construction can be applied again to the resulting family. -/
theorem identityOver_sections (A : TypeAt Γ) (u : Hom X Γ) (left right : Over A u) :
    ∃ name : TermAt (identityOver A u left right) → Over (pathType A) (pairedOver A u left right),
    ∃ read : Over (pathType A) (pairedOver A u left right) → TermAt (identityOver A u left right),
      Function.LeftInverse read name ∧ Function.RightInverse read name := by
  rw [← identityOver_reads]
  exact ⟨nameOver _ _, readOver _ _, readOver_nameOver _ _, nameOver_readOver _ _⟩

/-- At any specified finite depth, the proof of the iterated identity type
    over `u` is interchangeable with a substitution through its display. -/
theorem iteratedSection {depth : Nat} {A : TypeAt Γ} (_boundary : IdentityBoundary Γ depth A) (u : Hom X Γ) :
    ∃ name : TermAt (pullType A u) → Over A u, ∃ read : Over A u → TermAt (pullType A u),
      Function.LeftInverse read name ∧ Function.RightInverse read name := by
  exact ⟨nameOver A u, readOver A u, readOver_nameOver A u, nameOver_readOver A u⟩

end SyntacticCwF.HoTTComprehension
