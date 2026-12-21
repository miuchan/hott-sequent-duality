import SyntacticCwFHoTTJudgmentalArrows

namespace SyntacticCwF.HoTTComprehension.Judgmental

open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers (Pullback)
open HoTTJudgments (HasTerm TermEquality TypedSubstitution substitute_projection)
open RawBinders (Substitution)

variable {Γ Δ X : TelescopeContext}

private theorem represented (arrow : Arrow X Γ) : ∃ f : Hom X Γ, classOf f = arrow :=
  Quotient.inductionOn arrow fun f => ⟨f, rfl⟩

noncomputable def representative (arrow : Arrow X Γ) : Hom X Γ := Classical.choose (represented arrow)

@[simp] theorem classOf_representative (arrow : Arrow X Γ) : classOf (representative arrow) = arrow :=
  Classical.choose_spec (represented arrow)

/-- The lifted written substitution preserves the actual newest member. -/
def liftDisplay (A : TypeAt Γ) (u : Hom Δ Γ) : Hom (extend (pullType A u)) (extend A) :=
  ⟨u.val.lift, u.property.lift Δ.formed A.property⟩

theorem liftDisplay_project (A : TypeAt Γ) (u : Hom Δ Γ) :
    thenDo (liftDisplay A u) (project A) = thenDo (project (pullType A u)) u :=
  Subtype.ext (funext fun i => (substitute_projection (u.val i)).symm)

theorem liftDisplay_eq (A : TypeAt Γ) (u : Hom Δ Γ) : liftDisplay A u = HoTTComprehension.comprehension.lift A u := by
  apply HoTTComprehension.comprehension.extension_ext A
  · exact (liftDisplay_project A u).trans (HoTTComprehension.comprehension.lift_project A u).symm
  · let selected := HoTTComprehension.comprehension.lift A u
    let apex := extend (pullType A u)
    have first := HoTTComprehension.comprehension.lift_member A u (identity apex)
    have selectedRead : HEq (member A selected) (member (pullType A u) (identity apex)) :=
      (HoTTComprehension.comprehension.member_congr A (contexts.id_then selected).symm).trans first
    have liftedType : pullType A (thenDo (liftDisplay A u) (project A)) =
        pullType (pullType A u) (thenDo (identity apex) (project (pullType A u))) :=
      (congrArg (pullType A) (liftDisplay_project A u)).trans
        ((pullType_comp A u (project (pullType A u))).symm.trans
          (congrArg (pullType (pullType A u)) (contexts.id_then (project (pullType A u))).symm))
    exact (literalMember liftedType rfl).trans selectedRead.symm
where
  literalMember {Y : TelescopeContext} {B C : TypeAt Y} {b : TermAt B} {c : TermAt C}
      (types : B = C) (written : b.val = c.val) : HEq b c := by
    cases types
    exact heq_of_eq (Subtype.ext written)

private theorem liftDisplay_member_type (A : TypeAt Γ) (u : Hom Δ Γ) (s : Hom X (extend (pullType A u))) :
    pullType A (thenDo (thenDo s (liftDisplay A u)) (project A)) =
      pullType (pullType A u) (thenDo s (project (pullType A u))) := by
  have commute : thenDo (thenDo s (liftDisplay A u)) (project A) = thenDo (thenDo s (project (pullType A u))) u := calc
    _ = thenDo s (thenDo (liftDisplay A u) (project A)) := contexts.assoc _ _ _
    _ = thenDo s (thenDo (project (pullType A u)) u) := congrArg (thenDo s) (liftDisplay_project A u)
    _ = _ := (contexts.assoc _ _ _).symm
  exact (congrArg (pullType A) commute).trans (pullType_comp A u (thenDo s (project (pullType A u)))).symm

private theorem liftDisplay_ext (A : TypeAt Γ) (u : Hom Δ Γ) {s t : Hom X (extend (pullType A u))}
    (left : CoordinatesEqual (thenDo s (project (pullType A u))) (thenDo t (project (pullType A u))))
    (right : CoordinatesEqual (thenDo s (liftDisplay A u)) (thenDo t (liftDisplay A u))) : CoordinatesEqual s t := by
  have latest : TermEquality X.written (member (pullType A u) s).val (member (pullType A u) t).val
      (pullType A (thenDo (thenDo s (liftDisplay A u)) (project A))).val := right.member_congr A
  have memberType := congrArg (fun family : TypeAt X =>
    TermEquality X.written (member (pullType A u) s).val (member (pullType A u) t).val family.val)
    (liftDisplay_member_type A u s)
  exact CoordinatesEqual.extension_ext (pullType A u) left (Eq.mp memberType latest)

private def corner (A : TypeAt Γ) (u : Hom Δ Γ) (left : Hom X Δ) (right : Hom X (extend A))
    (square : CoordinatesEqual (thenDo left u) (thenDo right (project A))) : Hom X (extend (pullType A u)) := by
  let value := member A right
  have converted := value.property.convert (square.typeEquality A).symm
  have read := congrArg Subtype.val (pullType_comp A u left)
  exact pair (pullType A u) left ⟨value.val, read.symm ▸ converted⟩

private theorem corner_left (A : TypeAt Γ) (u : Hom Δ Γ) (left : Hom X Δ) (right : Hom X (extend A))
    (square : CoordinatesEqual (thenDo left u) (thenDo right (project A))) :
    thenDo (corner A u left right square) (project (pullType A u)) = left := rfl

private theorem corner_right (A : TypeAt Γ) (u : Hom Δ Γ) (left : Hom X Δ) (right : Hom X (extend A))
    (square : CoordinatesEqual (thenDo left u) (thenDo right (project A))) :
    CoordinatesEqual (thenDo (corner A u left right square) (liftDisplay A u)) right := by
  let built := corner A u left right square
  let lifted := thenDo built (liftDisplay A u)
  have baseRead : thenDo lifted (project A) = thenDo left u := calc
    _ = thenDo built (thenDo (liftDisplay A u) (project A)) := contexts.assoc _ _ _
    _ = thenDo built (thenDo (project (pullType A u)) u) := congrArg (thenDo built) (liftDisplay_project A u)
    _ = thenDo (thenDo built (project (pullType A u))) u := (contexts.assoc _ _ _).symm
    _ = _ := congrArg (fun base => thenDo base u) (corner_left A u left right square)
  have sameBase : CoordinatesEqual (thenDo lifted (project A)) (thenDo right (project A)) := baseRead.symm ▸ square
  have sameMember : TermEquality X.written (member A lifted).val (member A right).val
      (pullType A (thenDo lifted (project A))).val := .refl (member A lifted).property
  exact CoordinatesEqual.extension_ext A sameBase sameMember

private theorem quotientSquare (A : TypeAt Γ) (u : Hom Δ Γ) (left : Arrow X Δ) (right : Arrow X (extend A))
    (square : comp left (classOf u) = comp right (classOf (project A))) :
    CoordinatesEqual (thenDo (representative left) u) (thenDo (representative right) (project A)) := by
  apply class_eq_iff.mp
  change comp (classOf (representative left)) (classOf u) = comp (classOf (representative right)) (classOf (project A))
  simpa only [classOf_representative] using square

/-- Pullbacks of display projections in the category of typed substitutions
    modulo judgmental equality. The commuting square is given in that category. -/
noncomputable def displayPullback (A : TypeAt Γ) (u : Hom Δ Γ) : Pullback (D := category) (classOf u) (classOf (project A)) where
  apex := extend (pullType A u)
  left := classOf (project (pullType A u))
  right := classOf (liftDisplay A u)
  square := congrArg classOf (liftDisplay_project A u).symm
  lift left right agree := classOf (corner A u (representative left) (representative right) (quotientSquare A u left right agree))
  lift_left left right agree :=
    (congrArg classOf (corner_left A u (representative left) (representative right) (quotientSquare A u left right agree))).trans
      (classOf_representative left)
  lift_right left right agree :=
    (class_eq_iff.mpr (corner_right A u (representative left) (representative right) (quotientSquare A u left right agree))).trans
      (classOf_representative right)
  unique left right agree map alongLeft alongRight := by
    let shown := corner A u (representative left) (representative right) (quotientSquare A u left right agree)
    have firstLeg : comp (classOf shown) (classOf (project (pullType A u))) = left :=
      (congrArg classOf (corner_left A u _ _ (quotientSquare A u left right agree))).trans (classOf_representative left)
    have lastLeg : comp (classOf shown) (classOf (liftDisplay A u)) = right :=
      (class_eq_iff.mpr (corner_right A u _ _ (quotientSquare A u left right agree))).trans (classOf_representative right)
    let chosen := representative map
    have projected : CoordinatesEqual (thenDo chosen (project (pullType A u))) (thenDo shown (project (pullType A u))) := by
      apply class_eq_iff.mp
      change comp (classOf (representative map)) (classOf (project (pullType A u))) =
        comp (classOf shown) (classOf (project (pullType A u)))
      rw [classOf_representative]
      exact alongLeft.trans firstLeg.symm
    have read : CoordinatesEqual (thenDo chosen (liftDisplay A u)) (thenDo shown (liftDisplay A u)) := by
      apply class_eq_iff.mp
      change comp (classOf (representative map)) (classOf (liftDisplay A u)) = comp (classOf shown) (classOf (liftDisplay A u))
      rw [classOf_representative]
      exact alongRight.trans lastLeg.symm
    exact (classOf_representative map).symm.trans (class_eq_iff.mpr (liftDisplay_ext A u projected read))

noncomputable def displayPullbackAt (A : TypeAt Γ) (u : Arrow Δ Γ) : Pullback (D := category) u (classOf (project A)) :=
  (classOf_representative u) ▸ displayPullback A (representative u)

/-- Any written telescope projection has a pullback along a quotient
    substitution. The construction preserves the order of the declarations. -/
noncomputable def telescopePullback {E : TelescopeContext} (tower : Telescope comprehension Γ E) (u : Arrow Δ Γ) :
    Pullback (D := category) u (classOf tower.projection) :=
  match tower with
  | .empty => identityPullback (D := category) u
  | .snoc prior A =>
    let outer := telescopePullback prior u
    pastePullbacks outer (displayPullbackAt A outer.right)

/-- The universal property for the original apex and both original legs of
    a written pullback, now with commuting squares in the judgmental category. -/
structure PullbackImage {B : TelescopeContext} {f : Hom X B} {g : Hom Y B}
    (written : Pullback (D := contexts) f g) where
  lift : ∀ {P : TelescopeContext} (p : Arrow P X) (q : Arrow P Y),
    comp p (classOf f) = comp q (classOf g) → Arrow P written.apex
  lift_left : ∀ {P : TelescopeContext} (p : Arrow P X) (q : Arrow P Y) (agreement),
    comp (lift p q agreement) (classOf written.left) = p
  lift_right : ∀ {P : TelescopeContext} (p : Arrow P X) (q : Arrow P Y) (agreement),
    comp (lift p q agreement) (classOf written.right) = q
  unique : ∀ {P : TelescopeContext} (p : Arrow P X) (q : Arrow P Y) (agreement) (map : Arrow P written.apex),
    comp map (classOf written.left) = p → comp map (classOf written.right) = q → map = lift p q agreement

def PullbackImage.pullback {B : TelescopeContext} {f : Hom X B} {g : Hom Y B}
    {written : Pullback (D := contexts) f g} (image : PullbackImage written) : Pullback (D := category) (classOf f) (classOf g) where
  apex := written.apex
  left := classOf written.left
  right := classOf written.right
  square := congrArg classOf written.square
  lift := image.lift
  lift_left := image.lift_left
  lift_right := image.lift_right
  unique := image.unique

/-- Use the actual written lift and its original coordinates when mapping
    a single-declaration pullback to the judgmental category. -/
noncomputable def projectionPullbackImage (A : TypeAt Γ) (u : Hom Δ Γ) :
    PullbackImage (HoTTComprehension.comprehension.projectionPullback A u) := by
  let quotient := displayPullback A u
  have right : classOf (HoTTComprehension.comprehension.projectionPullback A u).right = quotient.right :=
    congrArg classOf (liftDisplay_eq A u).symm
  refine ⟨quotient.lift, quotient.lift_left, ?_, ?_⟩
  · intro P left next agrees
    rw [right]
    exact quotient.lift_right left next agrees
  · intro P left next agrees map readsLeft readsRight
    exact quotient.unique left next agrees map readsLeft ((congrArg (comp map) right).symm.trans readsRight)

/-- The original chosen strict pullback of any written finite telescope
    remains a pullback with exactly the same apex and named legs. -/
noncomputable def telescopePullbackImage (u : Hom Δ Γ) : ∀ {E : TelescopeContext} (tower : Telescope HoTTComprehension.comprehension Γ E),
    PullbackImage (tower.reindex u).pullback
  | _, .empty =>
    let base := identityPullback (D := category) (classOf u)
    ⟨base.lift, base.lift_left, base.lift_right, base.unique⟩
  | _, .snoc prior A =>
    let outer := (telescopePullbackImage u prior).pullback
    let inner := (projectionPullbackImage A (prior.reindex u).pullback.right).pullback
    let pasted := pastePullbacks outer inner
    ⟨pasted.lift, pasted.lift_left, pasted.lift_right, pasted.unique⟩

end SyntacticCwF.HoTTComprehension.Judgmental
