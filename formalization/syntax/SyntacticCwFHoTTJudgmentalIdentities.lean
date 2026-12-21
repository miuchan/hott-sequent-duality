import SyntacticCwFHoTTJudgmentalProducts
import SyntacticCwFHoTTJudgmentalPathObjects
import SyntacticCwFHoTTIteratedIdentity

namespace SyntacticCwF.HoTTComprehension.Judgmental

open HoTTJudgments (HasTerm TermEquality TypeEquality substitute_identityType)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers (Pullback)

variable {Γ Δ : TelescopeContext}

/-- Choosing a representative of a reindexed member gives a term
    judgmentally equal to the actual reindexing of the old representative. -/
theorem memberAt_pull_congr (A : Family Γ) (a : Member A) (map : Arrow Δ Γ) :
    TermEquality Δ.written
      (memberAt (familyRepresentative (pullFamily A map)) (pullMember map a).val
        ((pullMember map a).property.trans (familyClass_representative (pullFamily A map)).symm)).val
      ((memberAt (familyRepresentative A) a.val (a.property.trans (familyClass_representative A).symm)).val.substitute (representative map).val)
      (familyRepresentative (pullFamily A map)).val := by
  let old := familyRepresentative A
  let current := familyRepresentative (pullFamily A map)
  let oldTerm := memberAt old a.val (a.property.trans (familyClass_representative A).symm)
  let newTerm := memberAt current (pullMember map a).val ((pullMember map a).property.trans (familyClass_representative (pullFamily A map)).symm)
  have original : judgmentClass ⟨pullType old (representative map), pullTerm (representative map) oldTerm⟩ = (pullMember map a).val := calc
    _ = pullJudgment (judgmentClass ⟨old, oldTerm⟩) (classOf (representative map)) := rfl
    _ = pullJudgment a.val (classOf (representative map)) :=
      congrArg (fun term => pullJudgment term (classOf (representative map))) (memberAt_reads old a.val _)
    _ = _ := congrArg (pullJudgment a.val) (classOf_representative map)
  have chosen : judgmentClass ⟨current, newTerm⟩ = (pullMember map a).val :=
    memberAt_reads current (pullMember map a).val ((pullMember map a).property.trans (familyClass_representative (pullFamily A map)).symm)
  exact (judgmentClass_eq_iff.mp (chosen.trans original.symm)).2

namespace Identities

private noncomputable def value (A : Family Γ) (a : Member A) : TermAt (familyRepresentative A) :=
  memberAt _ a.val (a.property.trans (familyClass_representative A).symm)

/-- Identity formation uses the actual written endpoints chosen for the
    two members and the same typed family representative. -/
noncomputable def written (A : Family Γ) (a b : Member A) : TypeAt Γ :=
  identityAt (familyRepresentative A) (value A a) (value A b)

noncomputable def form (A : Family Γ) (a b : Member A) : Family Γ := familyClass (written A a b)

noncomputable def refl (A : Family Γ) (a : Member A) : Member (form A a a) :=
  named (A := written A a a) ⟨HoTTRaw.refl (familyRepresentative A).val (value A a).val,
    .refl (familyRepresentative A).property (value A a).property⟩

private theorem pulledType (A : Family Γ) (a b : Member A) (f : Arrow Δ Γ) :
    TypeEquality Δ.written (written (pullFamily A f) (pullMember f a) (pullMember f b)).val
      (pullType (written A a b) (representative f)).val := by
  change TypeEquality Δ.written
    (HoTTRaw.identity (familyRepresentative (pullFamily A f)).val (value (pullFamily A f) (pullMember f a)).val
      (value (pullFamily A f) (pullMember f b)).val)
    ((HoTTRaw.identity (familyRepresentative A).val (value A a).val (value A b).val).substitute (representative f).val)
  rw [substitute_identityType]
  exact .identityCongr (Products.pulledDeclaration A f) (memberAt_pull_congr A a f) (memberAt_pull_congr A b f)

/-- Identity formation commutes with substitution of both written endpoints. -/
theorem pull_form (A : Family Γ) (a b : Member A) (f : Arrow Δ Γ) :
    pullFamily (form A a b) f = form (pullFamily A f) (pullMember f a) (pullMember f b) := by
  have read : pullFamily (form A a b) f = familyClass (pullType (written A a b) (representative f)) := by
    change pullFamily (form A a b) f = pullFamily (form A a b) (classOf (representative f))
    rw [classOf_representative]
  exact read.trans (familyClass_eq_iff.mpr (pulledType A a b f).symm)

private theorem castMember_val {B C : Family Δ} (same : B = C) (term : Member B) :
    (cast (congrArg (fun T => Member T) same) term).val = term.val := by
  cases same
  rfl

/-- Reflexivity is natural under any quotient substitution, including the
    conversion of the chosen written carrier and endpoint representatives. -/
theorem pull_refl (A : Family Γ) (a : Member A) (f : Arrow Δ Γ) :
    cast (congrArg (fun T => Member T) (pull_form A a a f)) (pullMember f (refl A a)) =
      refl (pullFamily A f) (pullMember f a) := by
  let old := familyRepresentative A
  let new := familyRepresentative (pullFamily A f)
  let oldValue := value A a
  let newValue := value (pullFamily A f) (pullMember f a)
  let map := representative f
  let original : TermAt (written A a a) := ⟨HoTTRaw.refl old.val oldValue.val, .refl old.property oldValue.property⟩
  let chosen : TermAt (written (pullFamily A f) (pullMember f a) (pullMember f a)) :=
    ⟨HoTTRaw.refl new.val newValue.val, .refl new.property newValue.property⟩
  have relatedTypes := pulledType A a a f
  have transported : HasTerm Δ.written (HoTTRaw.refl (old.val.substitute map.val) (oldValue.val.substitute map.val))
      (written (pullFamily A f) (pullMember f a) (pullMember f a)).val := by
    have actual := (pullTerm map original).property.convert relatedTypes.symm
    change HasTerm Δ.written ((HoTTRaw.refl old.val oldValue.val).substitute map.val) _ at actual
    rw [HoTTRaw.substitute_refl] at actual
    exact actual
  have checked := TermEquality.reflexivityCongr (Products.pulledDeclaration A f) (memberAt_pull_congr A a f)
    chosen.property transported
  have terms : TermEquality Δ.written chosen.val (pullTerm map original).val
      (written (pullFamily A f) (pullMember f a) (pullMember f a)).val := by
    change TermEquality Δ.written _ ((HoTTRaw.refl old.val oldValue.val).substitute map.val) _
    rw [HoTTRaw.substitute_refl]
    exact checked
  have reads : (pullMember f (refl A a)).val = judgmentClass ⟨pullType (written A a a) map, pullTerm map original⟩ := by
    change pullJudgment (judgmentClass ⟨written A a a, original⟩) f = _
    rw [← classOf_representative f]
    rfl
  apply Subtype.ext
  exact (castMember_val (pull_form A a a f) (pullMember f (refl A a))).trans
    (reads.trans (judgmentClass_eq_iff.mpr ⟨relatedTypes, terms⟩).symm)

/-- The relative `Id` telescope for the actual chosen representative. -/
noncomputable abbrev path (A : Family Γ) : ContextPath category (extension A) :=
  mapContextPath (relativePath (familyRepresentative A))

/-- Induction in the actual relative path context into any quotient family. -/
noncomputable def eliminate (A : Family Γ) (C : Family (path A).total) (d : Member (pullFamily C (path A).refl)) : Member C := by
  let family := familyRepresentative C
  let diagonal := (relativePath (familyRepresentative A)).refl
  have methodType : familyOf d.val = familyClass (pullType family diagonal) :=
    d.property.trans (congrArg (fun F => pullFamily F (classOf diagonal)) (familyClass_representative C).symm)
  let method := memberAt (pullType family diagonal) d.val methodType
  let term := (relativeElimination (familyRepresentative A)).fill family method
  exact ⟨(named term).val, familyClass_representative C⟩

/-- Identity elimination computes judgmentally at the original relative
    reflexivity substitution, including its dependent motive. -/
theorem beta (A : Family Γ) (C : Family (path A).total) (d : Member (pullFamily C (path A).refl)) :
    pullMember (path A).refl (eliminate A C d) = d := by
  let family := familyRepresentative C
  let diagonal := (relativePath (familyRepresentative A)).refl
  have methodType : familyOf d.val = familyClass (pullType family diagonal) :=
    d.property.trans (congrArg (fun F => pullFamily F (classOf diagonal)) (familyClass_representative C).symm)
  let method := memberAt (pullType family diagonal) d.val methodType
  let elimination := relativeElimination (familyRepresentative A)
  let term := elimination.fill family method
  have computation := elimination.computes family method
  have computesClass : judgmentClass ⟨pullType family diagonal, pullTerm diagonal term⟩ =
      judgmentClass ⟨pullType family diagonal, method⟩ :=
    judgmentClass_eq_iff.mpr ⟨.refl (pullType family diagonal).property, computation⟩
  apply Subtype.ext
  change judgmentClass ⟨pullType family diagonal, pullTerm diagonal term⟩ = d.val
  exact computesClass.trans (memberAt_reads (pullType family diagonal) d.val methodType)

/-- A quotient member names a written endpoint section of the chosen
    declaration. Its base tuple is the literal identity. -/
noncomputable def endpoint (A : Family Γ) (a : Member A) :
    Over (familyRepresentative A) (identity Γ) :=
  nameOver _ _ ((pullType_identity (familyRepresentative A)).symm ▸ value A a)

private theorem endpoint_coordinate (A : Family Γ) (a : Member A) :
    (readOver (familyRepresentative A) (identity Γ) (endpoint A a)).val = (value A a).val := by
  rw [endpoint, readOver_nameOver]
  exact cast_value (pullType_identity (familyRepresentative A)).symm (value A a)
where
  cast_value {P Q : TypeAt Γ} (equal : P = Q) (a : TermAt P) :
      (equal ▸ a : TermAt Q).val = a.val := by
    cases equal
    rfl

/-- The relative endpoint tuple names both original members in the written
    motive telescope of identity elimination. -/
noncomputable def endpointTuple (A : Family Γ) (a b : Member A) :
    Hom Γ (endpoints (familyRepresentative A)) :=
  pairedOver _ _ (endpoint A a) (endpoint A b)

theorem endpointTuple_source (A : Family Γ) (a b : Member A) :
    thenDo (endpointTuple A a b) (leftEndpoint (familyRepresentative A)) = (endpoint A a).val :=
  endpointPair_left _ _ _ ((endpoint A a).property.trans (endpoint A b).property.symm)

theorem endpointTuple_target (A : Family Γ) (a b : Member A) :
    thenDo (endpointTuple A a b) (rightEndpoint (familyRepresentative A)) = (endpoint A b).val :=
  endpointPair_right _ _ _ ((endpoint A a).property.trans (endpoint A b).property.symm)

/-- Reading the left leg of the endpoint pullback gives literally the same
    written type used by judgmental identity formation. -/
theorem fixedType (A : Family Γ) (a b : Member A) :
    pullType (pathType (familyRepresentative A)) (endpointTuple A a b) = written A a b := by
  rw [endpointTuple, identityOver_reads]
  apply Subtype.ext
  change HoTTRaw.identity (pullType _ (identity Γ)).val (readOver _ _ (endpoint A a)).val
    (readOver _ _ (endpoint A b)).val = HoTTRaw.identity (familyRepresentative A).val (value A a).val (value A b).val
  rw [endpoint_coordinate, endpoint_coordinate, pullType_identity]

/-- The actual square in the judgmental category. Its apex is the original
    display of the pulled identity family and its right leg preserves the
    entire written path along with both endpoint coordinates. -/
noncomputable def fixedEndpointSquare (A : Family Γ) (a b : Member A) :
    Pullback (D := category) (classOf (endpointTuple A a b)) (classOf (project (pathType (familyRepresentative A)))) :=
  displayPullback _ (endpointTuple A a b)

theorem fixedEndpointSquare_apex (A : Family Γ) (a b : Member A) :
    (fixedEndpointSquare A a b).apex = extend (written A a b) :=
  congrArg extend (fixedType A a b)

/-- The whole relative path in the pullback starts and ends at the original
    named members pulled along the same left projection. -/
theorem fixedEndpointSquare_ends (A : Family Γ) (a b : Member A) :
    let square := fixedEndpointSquare A a b
    comp square.right (path A).source = comp square.left (classOf (endpoint A a).val) ∧
      comp square.right (path A).target = comp square.left (classOf (endpoint A b).val) := by
  let square := fixedEndpointSquare A a b
  let joint := classOf (project (pathType (familyRepresentative A)))
  constructor
  · let source := classOf (leftEndpoint (familyRepresentative A))
    change comp square.right (comp joint source) = _
    calc
      _ = comp (comp square.right joint) source := (category.assoc square.right joint source).symm
      _ = comp (comp square.left (classOf (endpointTuple A a b))) source := congrArg (fun f => comp f source) square.square.symm
      _ = comp square.left (comp (classOf (endpointTuple A a b)) source) :=
        category.assoc square.left (classOf (endpointTuple A a b)) source
      _ = _ := congrArg (comp square.left) (congrArg classOf (endpointTuple_source A a b))
  · let target := classOf (rightEndpoint (familyRepresentative A))
    change comp square.right (comp joint target) = _
    calc
      _ = comp (comp square.right joint) target := (category.assoc square.right joint target).symm
      _ = comp (comp square.left (classOf (endpointTuple A a b))) target := congrArg (fun f => comp f target) square.square.symm
      _ = comp square.left (comp (classOf (endpointTuple A a b)) target) :=
        category.assoc square.left (classOf (endpointTuple A a b)) target
      _ = _ := congrArg (comp square.left) (congrArg classOf (endpointTuple_target A a b))

/-- A finite iterated identity is indexed by the actual family at its last
    level. Its two next endpoints are judgmental terms of that very family. -/
inductive Boundary (Γ : TelescopeContext) : Nat → Family Γ → Type where
  | base (A : Family Γ) : Boundary Γ 0 A
  | next {n : Nat} {A : Family Γ} : Boundary Γ n A → (a b : Member A) → Boundary Γ (n+1) (form A a b)

/-- Each successor substitutes both previous-level members. The same
    substitution acts on the carrier and every lower identity boundary. -/
noncomputable def Boundary.pull (f : Arrow Δ Γ) : {n : Nat} → {A : Family Γ} →
    Boundary Γ n A → Boundary Δ n (pullFamily A f)
  | _, _, .base A => .base (pullFamily A f)
  | _, _, .next prior a b =>
    (pull_form _ a b f).symm ▸ .next (prior.pull f) (pullMember f a) (pullMember f b)

end Identities
end SyntacticCwF.HoTTComprehension.Judgmental
