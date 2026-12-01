import CubicalParameterFullWallSearch

namespace NatCubical.Glue.Sections.ReflectedTelescope

/-- Any Boolean predicate on the numerals is an exterior face: each
generalized numeral sees the constant face at that numeral. -/
def numeralExterior (predicate : Nat → Bool) : DependentKan.Exterior PresheafNat.naturals where
  face := ⟨fun site => predicate site = true, fun ready _ => ready⟩
  test := ⟨predicate, fun _ => Iff.rfl⟩
  presented site := by
    cases visible : predicate site with
    | true =>
      refine ⟨.top, Extent.ext_holds (fun probe => ?_)⟩
      change predicate site = true ↔ _
      rw [Extent.formula_holds]
      exact ⟨fun _ => rfl, fun _ => visible⟩
    | false =>
      refine ⟨.bottom, Extent.ext_holds (fun probe => ?_)⟩
      change predicate site = true ↔ _
      rw [Extent.formula_holds]
      constructor
      · intro impossible
        rw [visible] at impossible
        cases impossible
      · intro impossible
        change false = true at impossible
        cases impossible

/-- A finite adaptive procedure using actual Boolean tests of a
numeral-indexed exterior. Branches may query different numerals. -/
inductive WallQueryTree where
  | answer (value : Bool)
  | ask (numeral : Nat) (no yes : WallQueryTree)

namespace WallQueryTree

def run (predicate : Nat → Bool) : WallQueryTree → Bool
  | .answer output => output
  | .ask label no yes => if predicate label then yes.run predicate else no.run predicate

private def bound : WallQueryTree → Nat
  | .answer _ => 0
  | .ask label no yes => max label (max no.bound yes.bound)

private theorem agree (tree : WallQueryTree) {first next : Nat → Bool}
    (same : ∀ numeral, numeral ≤ tree.bound → first numeral = next numeral) :
    tree.run first = tree.run next := by
  induction tree with
  | answer => rfl
  | ask label no yes ihNo ihYes =>
    have head := same label (Nat.le_max_left _ _)
    have falseBranch := ihNo fun label below => same label
      (Nat.le_trans below (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))
    have trueBranch := ihYes fun label below => same label
      (Nat.le_trans below (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
    simp only [run, head, falseBranch, trueBranch]

/-- There is no uniform finite decision tree for fullness on arbitrary
numeral-indexed exteriors, even when queries can be adaptive. -/
theorem no_fullness_tree (tree : WallQueryTree) : ¬
    ∀ predicate : Nat → Bool,
      tree.run predicate = true ↔
        ∀ {d} (site : PresheafNat.naturals.At d), (numeralExterior predicate).face.holds site := by
  intro exactTest
  let always : Nat → Bool := fun _ => true
  let broken : Nat → Bool := fun label => decide (label ≠ tree.bound + 1)
  have imitates : tree.run always = tree.run broken := tree.agree fun numeral below => by
    unfold always broken
    have distinct : numeral ≠ tree.bound + 1 := by omega
    exact (decide_eq_true distinct).symm
  have yes : tree.run always = true := (exactTest always).mpr fun _ => rfl
  have allBroken : ∀ {d} (site : PresheafNat.naturals.At d), (numeralExterior broken).face.holds site :=
    (exactTest broken).mp (imitates.symm.trans yes)
  have missed : broken (tree.bound + 1) = true := allBroken (d := 0) (tree.bound + 1)
  exact (of_decide_eq_true missed) rfl

end WallQueryTree

end NatCubical.Glue.Sections.ReflectedTelescope
