import SyntacticCwFHoTTJudgmentalLifting
import SyntacticCwFHoTTProductEta

namespace SyntacticCwF.HoTTProductEta

open HoTTJudgments (Context Formed HasTerm TermEquality TypedSubstitution WellFormed newest pi_beta substitute_projection weaken)
open HoTTRaw (Sub Term Ty signature)
open RawBinders (Arguments Expr Substitution)

variable {n m : Nat} {Γ : Context n}

theorem etaBody_substitute (A : Ty n) (B : Ty (n+1)) (f : Term n) (map : Sub n m) :
    (etaBody A B f).substitute map.lift = etaBody (A.substitute map) (B.substitute map.lift) (f.substitute map) := by
  have applied : (etaBody A B f).substitute map.lift =
      HoTTRaw.apply ((weaken A).substitute map.lift) ((liftedCodomain B).substitute map.lift.lift)
        ((weaken f).substitute map.lift) (newest m) :=
    Arguments.substitute_node (S := signature) .apply
      (.cons (weaken A) (.cons (liftedCodomain B) (.cons (weaken f) (.cons (newest n) .nil)))) map.lift
  have codomain : (liftedCodomain B).substitute map.lift.lift = liftedCodomain (B.substitute map.lift) :=
    HoTTSequent.reindex_projection_under 1 B map
  rw [applied, HoTTRaw.weaken_lift, HoTTRaw.weaken_lift, codomain]
  rfl

theorem etaBody_congruent {A : Ty n} {B : Ty (n+1)} {f g : Term n}
    (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B) (same : TermEquality Γ f g (HoTTRaw.pi A B)) :
    TermEquality (Γ.snoc A) (etaBody A B f) (etaBody A B g) B := by
  have weak := same.substitute (TypedSubstitution.project domain)
  rw [substitute_projection f, substitute_projection g, product_project] at weak
  have extended := WellFormed.snoc (HoTTSequent.formed_context domain) domain
  have applied := TermEquality.applyFunction (domain.weaken domain) (liftedCodomain_formed domain codomain) weak
    (HasTerm.var 0 extended)
  rw [etaBody_result] at applied
  exact applied

theorem etaBody_beta {A : Ty n} {B : Ty (n+1)} {body : Term (n+1)}
    (domain : Formed Γ A) (codomain : Formed (Γ.snoc A) B) (typed : HasTerm (Γ.snoc A) body B) :
    TermEquality (Γ.snoc A) (etaBody A B (HoTTRaw.lambda A B body)) body B := by
  let projection : Sub n (n+1) := Substitution.projection n
  have weakenedLambda : weaken (HoTTRaw.lambda A B body) =
      HoTTRaw.lambda (weaken A) (liftedCodomain B) (body.substitute projection.lift) := by
    have read : (HoTTRaw.lambda A B body).substitute projection =
        HoTTRaw.lambda (A.substitute projection) (liftedCodomain B) (body.substitute projection.lift) :=
      Arguments.substitute_node (S := signature) .lambda (.cons A (.cons B (.cons body .nil))) projection
    rw [substitute_projection, substitute_projection] at read
    exact read
  have extended := WellFormed.snoc (HoTTSequent.formed_context domain) domain
  have projected := (TypedSubstitution.project domain).lift extended domain
  rw [substitute_projection A] at projected
  have contracted := (pi_beta extended (domain.weaken domain) (liftedCodomain_formed domain codomain)
    (typed.substitute projected) (HasTerm.var 0 extended)).equality
  have bodyRead : (body.substitute projection.lift).substitute (Substitution.termSection (newest n)) = body :=
    (Expr.substitute_comp _ _ body).trans
      ((congrArg (fun map => body.substitute map) Substitution.lift_projection_section).trans (Expr.substitute_identity body))
  change TermEquality (Γ.snoc A)
    (HoTTRaw.apply (weaken A) (liftedCodomain B) (HoTTRaw.lambda (weaken A) (liftedCodomain B) (body.substitute projection.lift)) (newest n))
    ((body.substitute projection.lift).substitute (Substitution.termSection (newest n)))
    ((liftedCodomain B).substitute (Substitution.termSection (newest n))) at contracted
  rw [bodyRead, etaBody_result] at contracted
  unfold etaBody
  rw [weakenedLambda]
  exact contracted

end SyntacticCwF.HoTTProductEta

namespace SyntacticCwF.HoTTComprehension.Judgmental

open HoTTProductEta (etaBody etaBody_typed etaBody_substitute etaBody_congruent etaBody_beta)
open HoTTJudgments (HasTerm TermEquality)

variable {X Y : TelescopeContext}

/-- Dependent abstraction and typed β extend the actual term lifting
    property across a displayed family in the chosen written pullback. -/
theorem extendsMembers_lift (i : Hom X Y) (A : TypeAt Y) (extension : ExtendsMembers i) :
    ExtendsMembers (liftDisplay A i) := by
  intro B a
  let newA := pullType A i
  let newB := pullType B (liftDisplay A i)
  let product : TypeAt Y := ⟨HoTTRaw.pi A.val B.val, .pi A.property B.property⟩
  let abstract := HoTTRaw.lambda newA.val newB.val a.val
  have productRead : (pullType product i).val = HoTTRaw.pi newA.val newB.val := HoTTRaw.substitute_pi i.val A.val B.val
  have method : HasTerm X.written abstract (pullType product i).val :=
    productRead.symm ▸ HasTerm.lambda newA.property newB.property a.property
  obtain ⟨f, reads⟩ := extension product ⟨abstract, method⟩
  let result : TermAt B := ⟨etaBody A.val B.val f.val, etaBody_typed A.property B.property f.property⟩
  have converted : TermEquality X.written (pullTerm i f).val abstract (HoTTRaw.pi newA.val newB.val) :=
    Eq.mp (congrArg (TermEquality X.written (pullTerm i f).val abstract) productRead) reads
  have applied := etaBody_congruent newA.property newB.property converted
  have beta := etaBody_beta newA.property newB.property a.property
  have computed := applied.trans beta
  refine ⟨result, ?_⟩
  change TermEquality (extend newA).written ((etaBody A.val B.val f.val).substitute i.val.lift) a.val newB.val
  rw [etaBody_substitute]
  exact computed

theorem display_lifting_stable (i : Hom X Y) (A : TypeAt Y) (lifting : LiftsDisplays (classOf i)) :
    LiftsDisplays (classOf (liftDisplay A i)) :=
  liftsDisplays_of_extends (extendsMembers_lift i A (extends_of_liftsDisplays lifting))

/-- Stability under each actual pullback leg of a written telescope. -/
theorem telescope_lifting_stable (i : Hom X Y) (lifting : LiftsDisplays (classOf i)) :
    ∀ {E : TelescopeContext} (tower : Telescope HoTTComprehension.comprehension Y E),
      LiftsDisplays (classOf (tower.reindex i).pullback.right)
  | _, .empty => lifting
  | _, .snoc prior A => by
    intro R
    change LeftLifts (classOf (HoTTComprehension.comprehension.lift A (prior.reindex i).pullback.right)) (classOf (project R))
    rw [← liftDisplay_eq]
    exact display_lifting_stable (prior.reindex i).pullback.right A (telescope_lifting_stable i lifting prior) R

end SyntacticCwF.HoTTComprehension.Judgmental
