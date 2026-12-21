import CubicalSignatureBrownMappingPaths
import CubicalLiftedBoxes

namespace NatCubical.Glue.Sections.SignatureNativeRightPathDeformation

open BoundSides (CubeSub Dimension)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths applyPaths endpoint constant)

universe u

noncomputable section

private def joinAt (time : Dimension d) : CubeSub (d+1) (d+1) :=
  Fin.cases (.join (.literal 0 true) (time.subst CubeSub.weaken)) (fun name => .literal name.succ true)

private theorem weaken_joinAt (time : Dimension d) : CubeSub.weaken.thenDo (joinAt time) = CubeSub.weaken := rfl

private theorem joinAt_lift (time : Dimension d) (sub : CubeSub d e) :
    (joinAt time).thenDo sub.lift = sub.lift.thenDo (joinAt (time.subst sub)) := by
  funext name
  refine Fin.cases ?_ (fun old => ?_) name
  · change Dimension.join (.literal 0 true) ((time.subst CubeSub.weaken).subst sub.lift) =
      Dimension.join (.literal 0 true) ((time.subst sub).subst CubeSub.weaken)
    rw [Dimension.subst_compose, weaken_lift, Dimension.subst_compose]
  · change (sub old).subst CubeSub.weaken = ((sub old).subst CubeSub.weaken).subst (joinAt (time.subst sub))
    rw [Dimension.subst_compose, weaken_joinAt]

private def joinClock (d : Nat) : CubeSub (d+1) ((d+1)+1) :=
  CubeSub.weaken.lift.thenDo (joinAt (.literal 0 true))

private theorem joinClock_lift (sub : CubeSub d e) :
    (joinClock d).thenDo sub.lift.lift = sub.lift.thenDo (joinClock e) := by
  unfold joinClock
  rw [cube_compose, joinAt_lift, ← cube_compose, CubeSub.lift_compose,
    weaken_lift, ← CubeSub.lift_compose, cube_compose]
  rfl

private theorem join_inner_false :
    CubeEquivalent ((joinClock d).thenDo (CubeSub.close false)) CubeSub.identity := by
  intro axis valuation
  refine Fin.cases ?_ (fun _ => rfl) axis
  change (false || valuation (0, true)) = valuation (0, true)
  rfl

private theorem join_inner_true :
    CubeEquivalent ((joinClock d).thenDo (CubeSub.close true)) ((CubeSub.close true).thenDo CubeSub.weaken) := by
  intro axis valuation
  refine Fin.cases ?_ (fun _ => rfl) axis
  change (true || valuation (0, true)) = true
  rfl

private theorem join_outer_false :
    CubeEquivalent ((joinClock d).thenDo (CubeSub.close false : CubeSub (d+1) d).lift) CubeSub.identity := by
  intro axis valuation
  refine Fin.cases ?_ (fun _ => rfl) axis
  change (valuation (0, true) || false) = valuation (0, true)
  exact Bool.or_false _

private theorem join_outer_true :
    CubeEquivalent ((joinClock d).thenDo (CubeSub.close true : CubeSub (d+1) d).lift)
      ((CubeSub.close true).thenDo CubeSub.weaken) := by
  intro axis valuation
  refine Fin.cases ?_ (fun _ => rfl) axis
  change (valuation (0, true) || true) = true
  exact Bool.or_true _

/-- At exterior time t, read the remaining path by the actual joined
    substitution h(t ∨ s), where s is the inner witness clock. -/
def suffix (V : Presheaf.{u}) : Map (paths V) (paths (paths V)) where
  apply {d} line := V.restrict line (joinClock d)
  natural {d e} line sub :=
    (V.compose line (joinClock d) sub.lift.lift).trans
      ((congrArg (V.restrict line) (joinClock_lift sub)).trans
        (V.compose line sub.lift (joinClock e)).symm)

theorem suffix_lower {V : Presheaf.{u}} {d : Nat} (line : V.At (d+1)) :
    V.restrict ((suffix V).apply line) (CubeSub.close false) = line :=
  (V.compose line (joinClock d) (CubeSub.close false)).trans
    ((V.congruent line join_inner_false).trans (V.identity line))

theorem suffix_upper {V : Presheaf.{u}} {d : Nat} (line : V.At (d+1)) :
    V.restrict ((suffix V).apply line) (CubeSub.close true) =
      V.restrict (V.restrict line (CubeSub.close true)) CubeSub.weaken :=
  (V.compose line (joinClock d) (CubeSub.close true)).trans
    ((V.congruent line join_inner_true).trans (V.compose line (CubeSub.close true) CubeSub.weaken).symm)

theorem suffix_at_lower {V : Presheaf.{u}} {d : Nat} (line : V.At (d+1)) :
    V.restrict ((suffix V).apply line) (CubeSub.close false : CubeSub (d+1) d).lift = line :=
  (V.compose line (joinClock d) (CubeSub.close false : CubeSub (d+1) d).lift).trans
    ((V.congruent line join_outer_false).trans (V.identity line))

theorem suffix_at_upper {V : Presheaf.{u}} {d : Nat} (line : V.At (d+1)) :
    V.restrict ((suffix V).apply line) (CubeSub.close true : CubeSub (d+1) d).lift =
      V.restrict (V.restrict line (CubeSub.close true)) CubeSub.weaken :=
  (V.compose line (joinClock d) (CubeSub.close true : CubeSub (d+1) d).lift).trans
    ((V.congruent line join_outer_true).trans (V.compose line (CubeSub.close true) CubeSub.weaken).symm)

variable {A B T : Presheaf.{u}} (g : Map A B) (target : Map T B)

/-- A coherent choice has an original source value and a complete right
    witness to the specified target, over the original parameter. -/
structure Choice (d : Nat) where
  base : T.At d
  initial : A.At d
  witness : B.At (d+1)
  lower : B.restrict witness (CubeSub.close false) = g.apply initial
  upper : B.restrict witness (CubeSub.close true) = target.apply base

theorem Choice.ext {d : Nat} {first next : Choice g target d}
    (base : first.base = next.base) (initial : first.initial = next.initial) (witness : first.witness = next.witness) :
    first = next := by
  cases first
  cases next
  cases base
  cases initial
  cases witness
  rfl

include g target in
def coherent : Presheaf.{u} where
  At := Choice g target
  restrict choice sub := ⟨T.restrict choice.base sub, A.restrict choice.initial sub, B.restrict choice.witness sub.lift,
    ((endpoint B false).natural choice.witness sub).symm.trans
      ((congrArg (fun value => B.restrict value sub) choice.lower).trans (g.natural choice.initial sub)),
    ((endpoint B true).natural choice.witness sub).symm.trans
      ((congrArg (fun value => B.restrict value sub) choice.upper).trans (target.natural choice.base sub))⟩
  identity _choice := Choice.ext g target (T.identity _) (A.identity _) ((paths B).identity _)
  compose _choice first next := Choice.ext g target (T.compose _ first next) (A.compose _ first next)
    ((paths B).compose _ first next)
  congruent _choice _ _ same := Choice.ext g target (T.congruent _ same) (A.congruent _ same)
    ((paths B).congruent _ same)

abbrev strict := g.pullback target

/-- The strict choice's preservation witness is its original constant
    line, with the same parameter and the same chosen value. -/
def embed : Map (strict g target) (coherent g target) where
  apply choice := ⟨choice.val.1, choice.val.2,
    B.restrict (g.apply choice.val.2) CubeSub.weaken,
    restrict_weaken_close B _ false,
    (restrict_weaken_close B _ true).trans choice.property⟩
  natural choice sub := Choice.ext g target rfl rfl
    ((restrict_weaken_lift B (g.apply choice.val.2) sub).trans
      (congrArg (fun value => B.restrict value CubeSub.weaken) (g.natural choice.val.2 sub)))

variable (chosen : Kan Cofibrations.original g)

private def box {d : Nat} (choice : Choice g target d) : Box g d :=
  Box.emptyLine choice.witness choice.initial choice.lower.symm

private theorem box_pull {d e : Nat} (choice : Choice g target d) (sub : CubeSub d e) :
    (box g target choice).pull sub = box g target ((coherent g target).restrict choice sub) := by
  apply Box.ext_components rfl (Extent.formula_pull (.bottom : Dimension d) sub) rfl
  intro k move first next
  exact (Extent.empty_elim next).elim

/-- Lift the actual entire right witness with its original cap, using
    the specified Kan operation. -/
def lifted : Map (coherent g target) (paths A) where
  apply {d} choice := chosen.cchmFilling.fill (box g target choice) (Extent.empty_allowed d)
  natural choice sub := (chosen.cchmFilling.natural (box g target choice) (Extent.empty_allowed _) sub).trans
    (chosen.cchmFilling.fill_equal (box_pull g target choice sub) _ _)

theorem lifted_over {d : Nat} (choice : Choice g target d) :
    g.apply ((lifted g target chosen).apply choice) = choice.witness :=
  chosen.cchmFilling.atParameter (box g target choice) (Extent.empty_allowed d)

theorem lifted_cap {d : Nat} (choice : Choice g target d) :
    A.restrict ((lifted g target chosen).apply choice) (CubeSub.close false) = choice.initial :=
  chosen.cchmFilling.lower (box g target choice) (Extent.empty_allowed d)

private theorem strictifies {d : Nat} (choice : Choice g target d) :
    g.apply (A.restrict ((lifted g target chosen).apply choice) (CubeSub.close true)) = target.apply choice.base :=
  (g.natural ((lifted g target chosen).apply choice) (CubeSub.close true)).symm.trans
    ((congrArg (fun item => B.restrict item (CubeSub.close true)) (lifted_over g target chosen choice)).trans choice.upper)

/-- The upper lift has the original requested target strictly. -/
def rectify : Map (coherent g target) (strict g target) where
  apply choice := ⟨(choice.base, A.restrict ((lifted g target chosen).apply choice) (CubeSub.close true)),
    strictifies g target chosen choice⟩
  natural choice sub := Subtype.ext (Prod.ext rfl
    (((lifted g target chosen).thenMap (endpoint A true)).natural choice sub))

/-- The actual new witness at height t is the original suffix h(t ∨ s).
    The entire homotopy keeps the original target parameter. -/
def coherentMotion : Map (coherent g target) (paths (coherent g target)) where
  apply choice := ⟨T.restrict choice.base CubeSub.weaken, (lifted g target chosen).apply choice,
    (suffix B).apply choice.witness, (suffix_lower choice.witness).trans (lifted_over g target chosen choice).symm,
    (suffix_upper choice.witness).trans ((congrArg (fun item => B.restrict item CubeSub.weaken) choice.upper).trans
      (target.natural choice.base CubeSub.weaken))⟩
  natural choice sub := Choice.ext g target (restrict_weaken_lift T choice.base sub)
    ((lifted g target chosen).natural choice sub) ((suffix B).natural choice.witness sub)

theorem coherentMotion_lower :
    (coherentMotion g target chosen).thenMap (endpoint (coherent g target) false) = Map.identityMap _ :=
  Map.equal_of_apply_eq fun choice => Choice.ext g target (restrict_weaken_close T choice.base false)
    (lifted_cap g target chosen choice) (suffix_at_lower choice.witness)

theorem coherentMotion_upper :
    (coherentMotion g target chosen).thenMap (endpoint (coherent g target) true) =
      (rectify g target chosen).thenMap (embed g target) :=
  Map.equal_of_apply_eq fun choice => Choice.ext g target (restrict_weaken_close T choice.base true) rfl
    ((suffix_at_upper choice.witness).trans (congrArg (fun item => B.restrict item CubeSub.weaken)
      (choice.upper.trans (strictifies g target chosen choice).symm)))

/-- Even if the chosen Kan operation is not regular, the rectified
    constant witness is joined to the original value inside the strict
    fibre, over the same parameter. -/
def strictMotion : Map (strict g target) (paths (strict g target)) where
  apply choice :=
    ⟨(T.restrict choice.val.1 CubeSub.weaken, (lifted g target chosen).apply ((embed g target).apply choice)),
      (lifted_over g target chosen ((embed g target).apply choice)).trans
        ((congrArg (fun item => B.restrict item CubeSub.weaken) choice.property).trans
          (target.natural choice.val.1 CubeSub.weaken))⟩
  natural choice sub := Subtype.ext (Prod.ext (restrict_weaken_lift T choice.val.1 sub)
    (((embed g target).thenMap (lifted g target chosen)).natural choice sub))

theorem strictMotion_lower :
    (strictMotion g target chosen).thenMap (endpoint (strict g target) false) = Map.identityMap _ :=
  Map.equal_of_apply_eq fun choice => Subtype.ext (Prod.ext (restrict_weaken_close T choice.val.1 false)
    (lifted_cap g target chosen ((embed g target).apply choice)))

theorem strictMotion_upper :
    (strictMotion g target chosen).thenMap (endpoint (strict g target) true) =
      (embed g target).thenMap (rectify g target chosen) :=
  Map.equal_of_apply_eq fun choice => Subtype.ext (Prod.ext (restrict_weaken_close T choice.val.1 true) rfl)


section Change

variable {A' B' T' : Presheaf.{u}} {next : Map A' B'} {nextTarget : Map T' B'}
  {base : Map B B'} (compare : FamilyMap g next base) (parameter : Map T T')
  (square : target.thenMap base = parameter.thenMap nextTarget)

def changeStrict : Map (strict g target) (strict next nextTarget) where
  apply choice := ⟨(parameter.apply choice.val.1, compare.value.apply choice.val.2),
    (compare.over choice.val.2).trans
      ((congrArg base.apply choice.property).trans (congrArg (fun map => map.apply choice.val.1) square))⟩
  natural choice sub := Subtype.ext (Prod.ext (parameter.natural choice.val.1 sub) (compare.value.natural choice.val.2 sub))

def changeCoherent : Map (coherent g target) (coherent next nextTarget) where
  apply choice := ⟨parameter.apply choice.base, compare.value.apply choice.initial, base.apply choice.witness,
    (base.natural choice.witness (CubeSub.close false)).trans
      ((congrArg base.apply choice.lower).trans (compare.over choice.initial).symm),
    (base.natural choice.witness (CubeSub.close true)).trans
      ((congrArg base.apply choice.upper).trans (congrArg (fun map => map.apply choice.base) square))⟩
  natural choice sub := Choice.ext next nextTarget (parameter.natural choice.base sub) (compare.value.natural choice.initial sub)
    (base.natural choice.witness sub.lift)

theorem change_embed :
    (embed g target).thenMap (changeCoherent g target compare parameter square) =
      (changeStrict g target compare parameter square).thenMap (embed next nextTarget) :=
  Map.equal_of_apply_eq fun choice => Choice.ext next nextTarget rfl rfl
    ((base.natural (g.apply choice.val.2) CubeSub.weaken).symm.trans
      (congrArg (fun value => B'.restrict value CubeSub.weaken) (compare.over choice.val.2).symm))

variable (nextKan : Kan Cofibrations.original next) (preserves : compare.Preserves chosen nextKan)

private theorem maps_box {d : Nat} (choice : Choice g target d) :
    compare.mapBox (box g target choice) =
      box next nextTarget ((changeCoherent g target compare parameter square).apply choice) := by
  apply Box.ext_components (left := compare.mapBox (box g target choice))
    (right := box next nextTarget ((changeCoherent g target compare parameter square).apply choice)) rfl rfl rfl
  intro k move first second
  exact (Extent.empty_elim second).elim

include preserves in
theorem change_lifted {d : Nat} (choice : Choice g target d) :
    compare.value.apply ((lifted g target chosen).apply choice) =
      (lifted next nextTarget nextKan).apply ((changeCoherent g target compare parameter square).apply choice) :=
  (FamilyMap.Preserves.filling compare preserves (fun _ => Extent.newest_allowed _ false)
    (box g target choice) (Extent.empty_allowed d)).trans
      (nextKan.cchmFilling.fill_equal (maps_box g target compare parameter square choice) _ (Extent.empty_allowed d))

include preserves in
/-- The rectification strictly commutes with an actual relative
    comparison preserving the chosen Kan operations. -/
theorem change_rectify :
    (rectify g target chosen).thenMap (changeStrict g target compare parameter square) =
      (changeCoherent g target compare parameter square).thenMap (rectify next nextTarget nextKan) :=
  Map.equal_of_apply_eq fun choice => Subtype.ext (Prod.ext rfl
    ((compare.value.natural ((lifted g target chosen).apply choice) (CubeSub.close true)).symm.trans
      (congrArg (fun value => A'.restrict value (CubeSub.close true))
        (change_lifted g target chosen compare parameter square nextKan preserves choice))))

include preserves in
/-- This comparison commutes with the entire coherent homotopy, not
    just the strictified right endpoint. -/
theorem change_coherentMotion :
    (coherentMotion g target chosen).thenMap (applyPaths (changeCoherent g target compare parameter square)) =
      (changeCoherent g target compare parameter square).thenMap (coherentMotion next nextTarget nextKan) :=
  Map.equal_of_apply_eq fun {d} choice => Choice.ext next nextTarget
    ((parameter.natural choice.base CubeSub.weaken).symm)
    (change_lifted g target chosen compare parameter square nextKan preserves choice)
    (base.natural choice.witness (joinClock d)).symm

end Change

end
end NatCubical.Glue.Sections.SignatureNativeRightPathDeformation
