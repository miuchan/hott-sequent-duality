import CubicalSignatureCubicalElements

namespace NatCubical.Glue.Sections.SignatureCubeSubstitutionSums

open BoundSides (CubeSub)
open SignatureCubicalElements (Substitution)

private def firstRaw (d e : Nat) : CubeSub d (d+e) :=
  fun i => .literal (Fin.castAdd e i) true

private def secondRaw (d e : Nat) : CubeSub e (d+e) :=
  fun i => .literal (Fin.natAdd d i) true

private def mergeRaw {d e a b : Nat} (f : CubeSub d a) (g : CubeSub e b) : CubeSub (d+e) (a+b) :=
  Fin.addCases (f.thenDo (firstRaw a b)) (g.thenDo (secondRaw a b))

private def foldRaw (d : Nat) : CubeSub (d+d) d :=
  Fin.addCases CubeSub.identity CubeSub.identity

private theorem merge_firstRaw {d e a b : Nat} (f : CubeSub d a) (g : CubeSub e b) :
    (firstRaw d e).thenDo (mergeRaw f g) = f.thenDo (firstRaw a b) := by
  funext i
  change mergeRaw f g (Fin.castAdd e i) = _
  rw [mergeRaw, Fin.addCases_left]

private theorem merge_secondRaw {d e a b : Nat} (f : CubeSub d a) (g : CubeSub e b) :
    (secondRaw d e).thenDo (mergeRaw f g) = g.thenDo (secondRaw a b) := by
  funext i
  change mergeRaw f g (Fin.natAdd d i) = _
  rw [mergeRaw, Fin.addCases_right]

private theorem merge_idRaw (d e : Nat) :
    mergeRaw (CubeSub.identity : CubeSub d d) (CubeSub.identity : CubeSub e e) = CubeSub.identity := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · change mergeRaw _ _ (Fin.castAdd e j) = _
    rw [mergeRaw, Fin.addCases_left, cube_left_identity]
    rfl
  · change mergeRaw _ _ (Fin.natAdd d j) = _
    rw [mergeRaw, Fin.addCases_right, cube_left_identity]
    rfl

private theorem merge_compRaw {d e a b p q : Nat} (f : CubeSub d a) (g : CubeSub e b)
    (f' : CubeSub a p) (g' : CubeSub b q) :
    (mergeRaw f g).thenDo (mergeRaw f' g') = mergeRaw (f.thenDo f') (g.thenDo g') := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · change (mergeRaw f g (Fin.castAdd e j)).subst (mergeRaw f' g') = _
    rw [mergeRaw, Fin.addCases_left]
    change ((f.thenDo (firstRaw a b)).thenDo (mergeRaw f' g')) j =
      mergeRaw (f.thenDo f') (g.thenDo g') (Fin.castAdd e j)
    rw [cube_compose, merge_firstRaw, ← cube_compose, mergeRaw, Fin.addCases_left]
  · change (mergeRaw f g (Fin.natAdd d j)).subst (mergeRaw f' g') = _
    rw [mergeRaw, Fin.addCases_right]
    change ((g.thenDo (secondRaw a b)).thenDo (mergeRaw f' g')) j =
      mergeRaw (f.thenDo f') (g.thenDo g') (Fin.natAdd d j)
    rw [cube_compose, merge_secondRaw, ← cube_compose, mergeRaw, Fin.addCases_right]

private theorem fold_firstRaw (d : Nat) : (firstRaw d d).thenDo (foldRaw d) = CubeSub.identity := by
  funext i
  change foldRaw d (Fin.castAdd d i) = _
  rw [foldRaw, Fin.addCases_left]

private theorem fold_secondRaw (d : Nat) : (secondRaw d d).thenDo (foldRaw d) = CubeSub.identity := by
  funext i
  change foldRaw d (Fin.natAdd d i) = _
  rw [foldRaw, Fin.addCases_right]

private theorem fold_compRaw {d e : Nat} (f : CubeSub d e) :
    (mergeRaw f f).thenDo (foldRaw e) = (foldRaw d).thenDo f := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · change (mergeRaw f f (Fin.castAdd d j)).subst (foldRaw e) = (foldRaw d (Fin.castAdd d j)).subst f
    rw [mergeRaw, foldRaw, Fin.addCases_left, Fin.addCases_left]
    change ((f.thenDo (firstRaw e e)).thenDo (foldRaw e)) j = f j
    rw [cube_compose, fold_firstRaw, cube_right_identity]
  · change (mergeRaw f f (Fin.natAdd d j)).subst (foldRaw e) = (foldRaw d (Fin.natAdd d j)).subst f
    rw [mergeRaw, foldRaw, Fin.addCases_right, Fin.addCases_right]
    change ((f.thenDo (secondRaw e e)).thenDo (foldRaw e)) j = f j
    rw [cube_compose, fold_secondRaw, cube_right_identity]

def first (d e : Nat) : Substitution d (d+e) := Quot.mk _ (firstRaw d e)
def second (d e : Nat) : Substitution e (d+e) := Quot.mk _ (secondRaw d e)
def fold (d : Nat) : Substitution (d+d) d := Quot.mk _ (foldRaw d)

/-- Perform the two original substitutions independently in one cube,
    with the actual disjoint coordinate ranges. -/
def merge {d e a b : Nat} (f : Substitution d a) (g : Substitution e b) : Substitution (d+e) (a+b) :=
  Quot.liftOn f
    (fun f => Quot.liftOn g (fun g => Quot.mk _ (mergeRaw f g)) (fun g g' same => Quot.sound (by
      intro i θ
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [mergeRaw, Fin.addCases_left]
      · simpa only [mergeRaw, Fin.addCases_right] using (same.after (secondRaw a b)) j θ)))
    (fun f f' same => Quot.inductionOn g fun g => Quot.sound (by
      intro i θ
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa only [mergeRaw, Fin.addCases_left] using (same.after (firstRaw a b)) j θ
      · simp only [mergeRaw, Fin.addCases_right]))

theorem merge_id (d e : Nat) : merge (Substitution.id d) (Substitution.id e) = Substitution.id (d+e) :=
  congrArg (Quot.mk _) (merge_idRaw d e)

theorem merge_first {d e a b : Nat} (f : Substitution d a) (g : Substitution e b) :
    (first d e).thenDo (merge f g) = f.thenDo (first a b) :=
  Quot.inductionOn f fun f => Quot.inductionOn g fun g => congrArg (Quot.mk _) (merge_firstRaw f g)

theorem merge_second {d e a b : Nat} (f : Substitution d a) (g : Substitution e b) :
    (second d e).thenDo (merge f g) = g.thenDo (second a b) :=
  Quot.inductionOn f fun f => Quot.inductionOn g fun g => congrArg (Quot.mk _) (merge_secondRaw f g)

theorem merge_comp {d e a b p q : Nat} (f : Substitution d a) (g : Substitution e b)
    (f' : Substitution a p) (g' : Substitution b q) :
    (merge f g).thenDo (merge f' g') = merge (f.thenDo f') (g.thenDo g') :=
  Quot.inductionOn f fun f => Quot.inductionOn g fun g =>
    Quot.inductionOn f' fun f' => Quot.inductionOn g' fun g' => congrArg (Quot.mk _) (merge_compRaw f g f' g')

theorem fold_first (d : Nat) : (first d d).thenDo (fold d) = Substitution.id d :=
  congrArg (Quot.mk _) (fold_firstRaw d)

theorem fold_second (d : Nat) : (second d d).thenDo (fold d) = Substitution.id d :=
  congrArg (Quot.mk _) (fold_secondRaw d)

theorem fold_comp {d e : Nat} (f : Substitution d e) :
    (merge f f).thenDo (fold e) = (fold d).thenDo f :=
  Quot.inductionOn f fun f => congrArg (Quot.mk _) (fold_compRaw f)

end NatCubical.Glue.Sections.SignatureCubeSubstitutionSums
