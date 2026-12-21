import SyntacticCwFHoTTContextConversion
import SyntacticCwFHoTTJudgmentalPiLifting

namespace SyntacticCwF.HoTTComprehension.Judgmental.Products

open HoTTJudgments (HasTerm TermEquality TypeEquality TypedSubstitution)
open HoTTProductEta (etaBody etaBody_typed etaBody_beta etaBody_congruent etaEquality)

variable {Γ Δ : TelescopeContext}

/-- The written representative of a dependent product in the typed quotient. -/
noncomputable def written (A : Family Γ) (B : Family (extension A)) : TypeAt Γ :=
  ⟨HoTTRaw.pi (familyRepresentative A).val (familyRepresentative B).val,
    .pi (familyRepresentative A).property (familyRepresentative B).property⟩

noncomputable def form (A : Family Γ) (B : Family (extension A)) : Family Γ := familyClass (written A B)

noncomputable def abstract (A : Family Γ) (B : Family (extension A)) (a : Member B) : Member (form A B) :=
  let body := memberAt (familyRepresentative B) a.val (a.property.trans (familyClass_representative B).symm)
  named (A := written A B) ⟨HoTTRaw.lambda (familyRepresentative A).val (familyRepresentative B).val body.val,
    .lambda (familyRepresentative A).property (familyRepresentative B).property body.property⟩

noncomputable def apply (A : Family Γ) (B : Family (extension A)) (f : Member (form A B)) : Member B :=
  let function := memberAt (written A B) f.val f.property
  let body : TermAt (familyRepresentative B) :=
    ⟨etaBody (familyRepresentative A).val (familyRepresentative B).val function.val,
      etaBody_typed (familyRepresentative A).property (familyRepresentative B).property function.property⟩
  ⟨(named body).val, familyClass_representative B⟩

/-- Product abstraction followed by application to the newest variable
    equals the original term in its exact family class. -/
theorem beta (A : Family Γ) (B : Family (extension A)) (a : Member B) : apply A B (abstract A B a) = a := by
  let C := familyRepresentative B
  let body := memberAt C a.val (a.property.trans (familyClass_representative B).symm)
  let lambda : TermAt (written A B) :=
    ⟨HoTTRaw.lambda (familyRepresentative A).val C.val body.val,
      .lambda (familyRepresentative A).property C.property body.property⟩
  let f := (abstract A B a)
  let chosen := memberAt (written A B) f.val f.property
  have same : TermEquality Γ.written chosen.val lambda.val (written A B).val :=
    memberAt_named lambda f.property
  have applied := etaBody_congruent (familyRepresentative A).property C.property same
  have contracted := etaBody_beta (familyRepresentative A).property C.property body.property
  apply Subtype.ext
  have computed := (judgmentClass_eq_iff (first := ⟨C, ⟨_, (applied.trans contracted).endpoints.1⟩⟩)
    (next := ⟨C, body⟩)).mpr ⟨.refl C.property, applied.trans contracted⟩
  exact computed.trans (memberAt_reads C a.val (a.property.trans (familyClass_representative B).symm))

/-- Application to the newest variable followed by abstraction is the
    typed η equation in the same family class. -/
theorem eta (A : Family Γ) (B : Family (extension A)) (f : Member (form A B)) : abstract A B (apply A B f) = f := by
  let domain := familyRepresentative A
  let codomain := familyRepresentative B
  let original := memberAt (written A B) f.val f.property
  let etaBodyTerm : TermAt codomain := ⟨etaBody domain.val codomain.val original.val,
    etaBody_typed domain.property codomain.property original.property⟩
  let bodyClass := apply A B f
  let body := memberAt codomain bodyClass.val (bodyClass.property.trans (familyClass_representative B).symm)
  have chosenBody : TermEquality (extension A).written body.val etaBodyTerm.val codomain.val :=
    memberAt_named etaBodyTerm (bodyClass.property.trans (familyClass_representative B).symm)
  have abstracted : TermEquality Γ.written _ _ (written A B).val :=
    TermEquality.lambdaCongr domain.property codomain.property chosenBody
  have expanded := etaEquality domain.property codomain.property original.property
  have same : TermEquality Γ.written _ original.val (written A B).val := abstracted.trans expanded.symm
  apply Subtype.ext
  have computed := (judgmentClass_eq_iff (first := ⟨written A B, ⟨_, same.endpoints.1⟩⟩)
    (next := ⟨written A B, original⟩)).mpr ⟨.refl (written A B).property, same⟩
  exact computed.trans (memberAt_reads (written A B) f.val f.property)

theorem pulledDeclaration (A : Family Γ) (f : Arrow Δ Γ) :
    TypeEquality Δ.written (familyRepresentative (pullFamily A f)).val (pullType (familyRepresentative A) (representative f)).val :=
  familyClass_eq_iff.mp ((familyClass_representative (pullFamily A f)).trans (pullFamily_representatives A f))

/-- The chosen written representative of the new declaration is related to
    the actual substitution of the old declaration by identity coordinates. -/
noncomputable def reindexing (A : Family Γ) (f : Arrow Δ Γ) : Hom (extension (pullFamily A f)) (extension A) :=
  thenDo (convertExtension (pulledDeclaration A f)) (liftDisplay (familyRepresentative A) (representative f))

theorem reindexing_raw (A : Family Γ) (f : Arrow Δ Γ) : (reindexing A f).val = (representative f).val.lift := by
  funext i
  exact RawBinders.Expr.substitute_identity _

private theorem reindexing_project (A : Family Γ) (f : Arrow Δ Γ) :
    thenDo (reindexing A f) (project (familyRepresentative A)) =
      thenDo (project (familyRepresentative (pullFamily A f))) (representative f) := by
  let a := familyRepresentative A
  let lifted := liftDisplay a (representative f)
  let before := convertExtension (pulledDeclaration A f)
  change thenDo (thenDo before lifted) (project a) = _
  rw [show thenDo (thenDo before lifted) (project a) = thenDo before (thenDo lifted (project a)) from contexts.assoc _ _ _,
    liftDisplay_project]
  exact (contexts.assoc before _ _).symm.trans (congrArg (fun arrow => thenDo arrow (representative f))
    (convertExtension_projection (pulledDeclaration A f)))

/-- Reindexing in split comprehension has the literal lifted representative,
    transported across the checked change of the newest declaration. -/
theorem reindexing_class (A : Family Γ) (f : Arrow Δ Γ) : classOf (reindexing A f) = comprehension.lift A f := by
  let old := familyRepresentative A
  let new := familyRepresentative (pullFamily A f)
  let w := reindexing A f
  let target := extension (pullFamily A f)
  have readsBase : comp (classOf w) (projection A) = comp (projection (pullFamily A f)) f := by
    have raw := congrArg classOf (reindexing_project A f)
    change comp (classOf w) (projection A) = comp (projection (pullFamily A f)) (classOf (representative f)) at raw
    exact raw.trans (congrArg (comp (projection (pullFamily A f))) (classOf_representative f))
  have genericType : pullFamily A (comp (classOf w) (projection A)) =
      pullFamily (pullFamily A f) (comp (category.id target) (projection (pullFamily A f))) := by
    rw [readsBase]
    exact (pullFamily_comp A f (projection (pullFamily A f))).symm.trans
      (congrArg (pullFamily (pullFamily A f)) (category.id_then (projection (pullFamily A f))).symm)
  have oldProjection : pullType old (thenDo w (project old)) = pullType (pullType old (representative f)) (project new) :=
    (congrArg (pullType old) (reindexing_project A f)).trans (pullType_comp old (representative f) (project new)).symm
  have nextProjection : pullType new (project new) = pullType new (thenDo (identity target) (project new)) :=
    congrArg (pullType new) (contexts.id_then (project new)).symm
  have types : TypeEquality target.written (pullType old (thenDo w (project old))).val
      (pullType new (thenDo (identity target) (project new))).val := by
    rw [oldProjection, ← nextProjection]
    exact (pulledDeclaration A f).symm.substitute (project new).property
  have last : (member old w).val = (member new (identity target)).val := by
    change w.val (0 : Fin (Γ.size+1)) = HoTTJudgments.newest Δ.size
    exact congrFun (reindexing_raw A f) (0 : Fin (Γ.size+1))
  have values : (readMember A (classOf w)).val = (readMember (pullFamily A f) (category.id target)).val := by
    rw [readMember_literal A w rfl, readMember_literal (pullFamily A f) (identity target) rfl]
    refine judgmentClass_eq_iff.mpr ⟨types, ?_⟩
    exact last ▸ TermEquality.refl (member old w).property
  have generic := member_heq genericType values
  have actual : HEq (readMember A (comprehension.lift A f)) (readMember (pullFamily A f) (category.id target)) :=
    (comprehension.member_congr A (category.id_then (comprehension.lift A f)).symm).trans
      (comprehension.lift_member A f (category.id target))
  exact comprehension.extension_ext A (readsBase.trans (comprehension.lift_project A f).symm) (generic.trans actual.symm)

/-- Compare both written codomains in the context of the chosen reindexed
    declaration. Its conversion is the literal identity on coordinates. -/
theorem pulledCodomain (A : Family Γ) (B : Family (extension A)) (f : Arrow Δ Γ) :
    TypeEquality (extension (pullFamily A f)).written
      (familyRepresentative (pullFamily B (comprehension.lift A f))).val
      ((familyRepresentative B).val.substitute (representative f).val.lift) := by
  let F := pullFamily A f
  let G : Family (extension F) := pullFamily B (comprehension.lift A f)
  let old := familyRepresentative A
  let left := pullType old (representative f)
  let lift := liftDisplay old (representative f)
  let converted := reindexing A f
  have bodyClass : familyClass (familyRepresentative G) = familyClass (pullType (familyRepresentative B) converted) := by
    rw [familyClass_representative]
    change pullFamily B (comprehension.lift A f) = pullFamily (familyClass (familyRepresentative B)) (classOf converted)
    rw [familyClass_representative, reindexing_class]
    rfl
  have bodyEq := familyClass_eq_iff.mp bodyClass
  have bodyRaw : (pullType (familyRepresentative B) converted).val = (pullType (familyRepresentative B) lift).val :=
    congrArg (fun map => (familyRepresentative B).val.substitute map) (reindexing_raw A f)
  exact Eq.mp (congrArg (TypeEquality (extension F).written (familyRepresentative G).val) bodyRaw) bodyEq

/-- Product formation commutes strictly with quotient substitution. The
    comparison of bound codomains uses the converted newest declaration. -/
theorem pull_form (A : Family Γ) (B : Family (extension A)) (f : Arrow Δ Γ) :
    pullFamily (form A B) f = form (pullFamily A f) (pullFamily B (comprehension.lift A f)) := by
  let F := pullFamily A f
  let G : Family (extension F) := pullFamily B (comprehension.lift A f)
  let old := familyRepresentative A
  let lift := liftDisplay old (representative f)
  have productEq : TypeEquality Δ.written (written F G).val (pullType (written A B) (representative f)).val := by
    change TypeEquality Δ.written (HoTTRaw.pi (familyRepresentative F).val (familyRepresentative G).val)
      ((HoTTRaw.pi old.val (familyRepresentative B).val).substitute (representative f).val)
    rw [HoTTRaw.substitute_pi]
    exact .piCongr (pulledDeclaration A f) (pulledCodomain A B f) (pullType (familyRepresentative B) lift).property
  have first : pullFamily (form A B) f = familyClass (pullType (written A B) (representative f)) := by
    change pullFamily (familyClass (written A B)) f = pullFamily (familyClass (written A B)) (classOf (representative f))
    rw [classOf_representative]
  exact first.trans (familyClass_eq_iff.mpr productEq.symm)

private theorem openProduct_congruent {A A' : TypeAt Γ} {B : TypeAt (extend A)} {B' : TypeAt (extend A')}
    {f g : HoTTRaw.Term Γ.size} (domains : TypeEquality Γ.written A.val A'.val)
    (codomains : TypeEquality (extend A).written B.val B'.val)
    (functions : TermEquality Γ.written f g (HoTTRaw.pi A.val B.val))
    (target : HasTerm Γ.written g (HoTTRaw.pi A'.val B'.val)) :
    TermEquality (extend A).written (etaBody A.val B.val f) (etaBody A'.val B'.val g) B.val := by
  let p := project A
  let weakA := HoTTJudgments.weaken A.val
  have domainRead := domains.substitute p.property
  change TypeEquality (extend A).written (A.val.substitute (RawBinders.Substitution.projection Γ.size))
    (A'.val.substitute (RawBinders.Substitution.projection Γ.size)) at domainRead
  rw [HoTTJudgments.substitute_projection A.val, HoTTJudgments.substitute_projection A'.val] at domainRead
  have lift := p.property.lift (extend A).formed A.property
  change TypedSubstitution (extend A).written ((extend A).written.snoc (A.val.substitute (RawBinders.Substitution.projection Γ.size)))
    (RawBinders.Substitution.projection Γ.size).lift at lift
  rw [HoTTJudgments.substitute_projection A.val] at lift
  have codomainRead := codomains.substitute lift
  have functionRead := functions.substitute p.property
  change TermEquality (extend A).written (f.substitute (RawBinders.Substitution.projection Γ.size))
    (g.substitute (RawBinders.Substitution.projection Γ.size))
    ((HoTTRaw.pi A.val B.val).substitute (RawBinders.Substitution.projection Γ.size)) at functionRead
  rw [HoTTJudgments.substitute_projection f, HoTTJudgments.substitute_projection g, HoTTProductEta.product_project] at functionRead
  have argument : HasTerm (extend A).written (HoTTJudgments.newest Γ.size) weakA := .var 0 (extend A).formed
  have original := etaBody_typed A.property B.property functions.endpoints.1
  have next := (convertExtension domains).property.convertTerm (etaBody_typed A'.property B'.property target)
  exact .applicationCongr domainRead codomainRead functionRead (.refl argument) original (next.convert codomains.symm)

private theorem castMember_val {B C : Family Δ} (same : B = C) (term : Member B) :
    (cast (congrArg (fun T => Member T) same) term).val = term.val := by
  cases same
  rfl

/-- Application to the newest variable is natural under reindexing. Both
    changed application annotations are compared in the converted context. -/
theorem pull_apply (A : Family Γ) (B : Family (extension A)) (f : Arrow Δ Γ) (term : Member (form A B)) :
    pullMember (comprehension.lift A f) (apply A B term) =
      apply (pullFamily A f) (pullFamily B (comprehension.lift A f))
        (cast (congrArg (fun T => Member T) (pull_form A B f)) (pullMember f term)) := by
  let F := pullFamily A f
  let G : Family (extension F) := pullFamily B (comprehension.lift A f)
  let oldDomain := familyRepresentative A
  let oldCodomain := familyRepresentative B
  let newDomain := familyRepresentative F
  let newCodomain := familyRepresentative G
  let map := representative f
  let moved := reindexing A f
  let reindexedDomain := pullType oldDomain map
  let reindexedCodomain := pullType oldCodomain (liftDisplay oldDomain map)
  let original := memberAt (written A B) term.val term.property
  let after : Member (form F G) := cast (congrArg (fun T => Member T) (pull_form A B f)) (pullMember f term)
  let chosen := memberAt (written F G) after.val after.property
  have termAt : HasTerm Δ.written (original.val.substitute map.val) (HoTTRaw.pi reindexedDomain.val reindexedCodomain.val) := by
    have checked := original.property.substitute map.property
    change HasTerm Δ.written _ ((HoTTRaw.pi oldDomain.val oldCodomain.val).substitute map.val) at checked
    rw [HoTTRaw.substitute_pi] at checked
    exact checked
  have originalClass : judgmentClass ⟨pullType (written A B) map, pullTerm map original⟩ = (pullMember f term).val := calc
    _ = pullJudgment (judgmentClass ⟨written A B, original⟩) (classOf map) := rfl
    _ = pullJudgment term.val (classOf map) := congrArg (fun j => pullJudgment j (classOf map)) (memberAt_reads _ _ _)
    _ = _ := congrArg (pullJudgment term.val) (classOf_representative f)
  have chosenClass : judgmentClass ⟨written F G, chosen⟩ = judgmentClass ⟨pullType (written A B) map, pullTerm map original⟩ :=
    (memberAt_reads _ _ _).trans ((castMember_val (pull_form A B f) (pullMember f term)).trans originalClass.symm)
  have sourceEquality := (judgmentClass_eq_iff.mp chosenClass).2
  have openEquality := openProduct_congruent (pulledDeclaration A f) (pulledCodomain A B f) sourceEquality termAt
  let originalBody : TermAt oldCodomain := ⟨etaBody oldDomain.val oldCodomain.val original.val,
    etaBody_typed oldDomain.property oldCodomain.property original.property⟩
  let opened := pullTerm moved originalBody
  have oldTypeRead : (pullType oldCodomain moved).val = reindexedCodomain.val :=
    congrArg (fun writtenMap => oldCodomain.val.substitute writtenMap) (reindexing_raw A f)
  have oldValueRead : opened.val = etaBody reindexedDomain.val reindexedCodomain.val (original.val.substitute map.val) :=
    (congrArg (fun writtenMap => originalBody.val.substitute writtenMap) (reindexing_raw A f)).trans
      (HoTTProductEta.etaBody_substitute oldDomain.val oldCodomain.val original.val map.val)
  have sameType : TypeEquality (extension F).written newCodomain.val (pullType oldCodomain moved).val :=
    Eq.mp (congrArg (TypeEquality (extension F).written newCodomain.val) oldTypeRead.symm) (pulledCodomain A B f)
  have sameTerm : TermEquality (extension F).written (etaBody newDomain.val newCodomain.val chosen.val) opened.val newCodomain.val :=
    oldValueRead.symm ▸ openEquality
  have equal : (apply F G after).val = judgmentClass ⟨pullType oldCodomain moved, opened⟩ :=
    judgmentClass_eq_iff.mpr ⟨sameType, sameTerm⟩
  have earlier : (pullMember (comprehension.lift A f) (apply A B term)).val = judgmentClass ⟨pullType oldCodomain moved, opened⟩ := by
    change pullJudgment (judgmentClass ⟨oldCodomain, originalBody⟩) (comprehension.lift A f) = _
    rw [← reindexing_class]
    rfl
  exact Subtype.ext (earlier.trans equal.symm)

/-- Dependent products on the actual judgmental context category. -/
noncomputable def dependentProducts : DependentProducts comprehension where
  form := form
  abstract := abstract
  apply := apply
  beta := beta
  pull_form := pull_form
  pull_apply := pull_apply

end SyntacticCwF.HoTTComprehension.Judgmental.Products
