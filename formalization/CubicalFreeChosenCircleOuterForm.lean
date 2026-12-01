import CubicalFreeChosenCircleAtoms
import CubicalCanonicalFaceFactorization

namespace NatCubical.Glue.Sections.FreeChosenCircleOuterForm

open BoundSides (CubeSub Dimension profileDimension)
open GeneratedGuard (clampClause)
open NatCubical.DependentVectors (CircleAtom)
open NatCubical.DependentVectors.RecursiveCircle (Expr systemTyped_atom)
open FreeCircleInterpretation (forget)
open FreeChosenCircle (Algebra Hom observe mappedBox)
open FreeChosenCircleAtoms (atom)

private abbrev FreeBox (d : Nat) := Box (forget.{0,0} FreeChosenCircle.space) d

private abbrev TestLabel (model : Algebra) (k : Nat) :=
  Option (Box (forget.{0,0} model.space) k)

private abbrev ProbeSpace (model : Algebra) (k : Nat) :=
  FreeChosenCircleAtoms.ProbeTest.space k (TestLabel model k)

private def testSpace (model : Algebra) (k : Nat) : Presheaf.{0} where
  At d := model.space.At d × (ProbeSpace model k).At d
  restrict pair sub := (model.space.restrict pair.1 sub, (ProbeSpace model k).restrict pair.2 sub)
  identity pair := Prod.ext (model.space.identity pair.1) ((ProbeSpace model k).identity pair.2)
  compose pair first next := Prod.ext (model.space.compose pair.1 first next)
    ((ProbeSpace model k).compose pair.2 first next)
  congruent := by
    intro _ _ pair _ _ same
    exact Prod.ext (model.space.congruent pair.1 same) ((ProbeSpace model k).congruent pair.2 same)

private def project (model : Algebra) (k : Nat) : Map (testSpace model k) model.space :=
  ⟨fun pair => pair.1, fun _ _ => rfl⟩

private theorem readGeneric (table : (ProbeSpace model k).At d) (sub : CubeSub d k) :
    (ProbeSpace model k).restrict table sub (genericCube k) = table (Quot.mk _ sub) := by
  change table (Quot.mk CubeEquivalent (sub.thenDo CubeSub.identity)) = _
  rw [cube_right_identity]

private noncomputable def record (model : Algebra) (box : Box (forget.{0,0} (testSpace model k)) d) :
    (ProbeSpace model k).At d := fun probe => by
  classical
  refine Quot.lift (fun sub => if active : box.extent.holds sub then
    ((box.side.endpoint true).value sub active).2 (genericCube k)
    else some ((mappedBox (project model k) box).pull sub)) ?_ probe
  intro first next same
  by_cases active : box.extent.holds first
  · have afterward := (box.extent.congruent same).mp active
    rw [dite_eq_left active, dite_eq_left afterward]
    exact congrArg (fun value => value.2 (genericCube k))
      ((box.side.endpoint true).congruent same active afterward)
  · have afterward : ¬ box.extent.holds next := fun valid => active ((box.extent.congruent same).mpr valid)
    rw [dite_eq_right active, dite_eq_right afterward]
    exact congrArg some ((mappedBox (project model k) box).pull_congruent same)

/-- Adjoin cofree observations to any chosen Circle model. An off-wall
probe records the entire box pulled along the probe in the original model. -/
private noncomputable def kan (model : Algebra) (k : Nat) :
    Kan Cofibrations.original (forget.{0,0} (testSpace model k)) where
  compose box allowed := (model.kan.compose (mappedBox (project model k) box) allowed, record model box)
  atUpper _ _ := rfl
  natural box allowed sub := by
    apply Prod.ext
    · change model.space.restrict (model.kan.compose (mappedBox (project model k) box) allowed) sub =
        model.kan.compose (mappedBox (project model k) (box.pull sub)) _
      exact (model.kan.natural (mappedBox (project model k) box) allowed sub).trans
        (model.kan.compose_equal (box.map_pull (project model k) (fun _ => rfl) sub) _ _)
    · funext probe
      induction probe using Quot.ind with
      | mk q =>
        classical
        change (if active : box.extent.holds (sub.thenDo q) then
          ((box.side.endpoint true).value (sub.thenDo q) active).2 (genericCube k)
          else some ((mappedBox (project model k) box).pull (sub.thenDo q))) =
          (if active : box.extent.holds (sub.thenDo q) then
            ((box.side.endpoint true).value (sub.thenDo q) active).2 (genericCube k)
            else some ((mappedBox (project model k) (box.pull sub)).pull q))
        by_cases active : box.extent.holds (sub.thenDo q)
        · rw [dite_eq_left active, dite_eq_left active]
        · rw [dite_eq_right active, dite_eq_right active]
          exact congrArg some (((mappedBox (project model k) box).pull_compose sub q).symm.trans
            (congrArg (fun (pulled : Box (forget.{0,0} model.space) _) => pulled.pull q) (box.map_pull (project model k) (fun _ => rfl) sub)))
  full box allowed whole := by
    apply Prod.ext
    · exact model.kan.full (mappedBox (project model k) box) allowed whole
    · funext probe
      induction probe using Quot.ind with
      | mk q =>
        classical
        have actual : box.extent.holds q := cube_left_identity q ▸ box.extent.stable whole q
        change (if active : box.extent.holds q then
          ((box.side.endpoint true).value q active).2 (genericCube k)
          else some ((mappedBox (project model k) box).pull q)) = _
        rw [dite_eq_left actual]
        have result := congrArg (fun value => value.2 (genericCube k))
          ((box.side.endpoint true).natural CubeSub.identity q whole (box.extent.stable whole q))
        change (ProbeSpace model k).restrict ((box.side.endpoint true).value CubeSub.identity whole).2 q
          (genericCube k) = _ at result
        rw [readGeneric] at result
        exact (result.trans (congrArg (fun value => value.2 (genericCube k))
          ((box.side.endpoint true).congruent (by rw [cube_left_identity]; exact fun _ _ => rfl)
            (box.extent.stable whole q) actual))).symm

private noncomputable def test (model : Algebra) (k : Nat) : Algebra where
  space := testSpace model k
  kan := kan model k
  point := (model.point, fun _ => none)
  loop := (model.loop, fun _ => none)
  endpoints side := Prod.ext (model.endpoints side) rfl

private noncomputable def testProjection (model : Algebra) (k : Nat) : Hom (test model k) model where
  value := project model k
  atPoint := rfl
  atLoop := rfl
  chosen _ _ := rfl

private theorem projection_reads (model : Algebra) (k : Nat) (value : FreeChosenCircle.Cube d) :
    (observe (test model k) value).1 = observe model value := by
  have same := FreeChosenCircle.universal_unique model
    ((FreeChosenCircle.universal (test model k)).thenHom (testProjection model k))
  exact congrArg (fun (hom : Hom FreeChosenCircle.algebra model) => hom.value.apply value) same

private theorem imageProjection (model : Algebra) (k : Nat) (box : FreeBox d) :
    mappedBox (project model k) (FreeChosenCircle.imageBox (test model k) box) =
      FreeChosenCircle.imageBox model box := by
  apply Box.ext_components
  · rfl
  · rfl
  · exact projection_reads model k box.cap
  · intro e sub before after
    exact projection_reads model k (box.side.value sub before)

private theorem pullIdentity (box : Box (forget.{0,0} family) d) : box.pull CubeSub.identity = box := by
  apply Box.ext_components
  · rfl
  · exact Extent.ext_holds fun sub => by
      change box.extent.holds (CubeSub.identity.thenDo sub) ↔ box.extent.holds sub
      rw [cube_left_identity]
  · exact family.identity box.cap
  · intro e sub before after
    exact box.side.value_congr (cube_left_identity sub) before after

private theorem observe_compose_off (model : Algebra) (box : FreeBox d)
    (allowed : Cofibrations.original.allows box.extent) (off : ¬ box.extent.holds CubeSub.identity) :
    (observe (test model d) (FreeChosenCircle.compose box allowed)).2 (genericCube d) =
      some (FreeChosenCircle.imageBox model box) := by
  rw [FreeChosenCircle.observe_compose]
  classical
  change (if active : box.extent.holds CubeSub.identity then _ else
    some ((mappedBox (project model d) (FreeChosenCircle.imageBox (test model d) box)).pull CubeSub.identity)) = _
  rw [dite_eq_right off, imageProjection, pullIdentity]

private theorem eq_side {left right : Box (forget.{0,0} family) d} (same : left = right)
    (sub : CubeSub d e) (before : left.extent.holds sub) (after : right.extent.holds sub) :
    left.side.value sub before = right.side.value sub after := by
  subst right
  rfl

/-- An off-wall composition determines its entire native box, including
the cap and the line on every generalized point of its extent. -/
theorem proper_compose_eq_iff (first next : FreeBox d)
    (firstAllowed : Cofibrations.original.allows first.extent)
    (nextAllowed : Cofibrations.original.allows next.extent)
    (firstOff : ¬ first.extent.holds CubeSub.identity)
    (nextOff : ¬ next.extent.holds CubeSub.identity) :
    FreeChosenCircle.compose first firstAllowed = FreeChosenCircle.compose next nextAllowed ↔ first = next := by
  constructor
  · intro same
    have images (model : Algebra) :
        FreeChosenCircle.imageBox model first = FreeChosenCircle.imageBox model next := by
      have reading := congrArg (fun value => (observe (test model d) value).2 (genericCube d)) same
      rw [observe_compose_off model first firstAllowed firstOff,
        observe_compose_off model next nextAllowed nextOff] at reading
      exact Option.some.inj reading
    let model := FreeChosenCircle.algebra
    have extent := congrArg (fun (box : Box (forget.{0,0} model.space) d) => box.extent) (images model)
    apply Box.ext_components
    · exact Subsingleton.elim _ _
    · exact extent
    · exact FreeChosenCircle.ext fun alg => congrArg (fun (box : Box (forget.{0,0} alg.space) d) => box.cap) (images alg)
    · intro e sub before after
      apply FreeChosenCircle.ext
      intro model
      exact eq_side (images model) sub before after
  · intro same
    subst next
    rfl

/-- The absence of a full face can be seen semantically, even when the
cap and walls have complicated presentations. -/
theorem proper_compose_ne_atom (box : FreeBox d) (written : CircleAtom d)
    (allowed : Cofibrations.original.allows box.extent) (off : ¬ box.extent.holds CubeSub.identity) :
    FreeChosenCircle.compose box allowed ≠ atom written := by
  intro same
  let model := FreeChosenCircle.algebra
  have reading := congrArg (fun value => (observe (test model d) value).2 (genericCube d)) same
  rw [observe_compose_off model box allowed off] at reading
  have atomsRead : (observe (test model d) (atom written)).2 (genericCube d) = none := by
    cases written <;> rfl
  cases reading.trans atomsRead

/-- An allowed native wall is determined by its whole lines at the
finite canonical charts. The cap is compared at the generic cube. -/
theorem box_eq_iff_charts (first next : FreeBox d) {guard : Dimension d}
    (firstNamed : Extent.formula guard = first.extent)
    (nextNamed : Extent.formula guard = next.extent) :
    first = next ↔ first.cap = next.cap ∧
      ∀ chart (listed : chart ∈ FaceCharts.canonical guard),
        first.side.value (clampClause chart) (FreeChosenCircle.activeOfChart first firstNamed listed) =
          next.side.value (clampClause chart) (FreeChosenCircle.activeOfChart next nextNamed listed) := by
  constructor
  · intro same
    subst next
    exact ⟨rfl, fun _ _ => rfl⟩
  · rintro ⟨caps, charts⟩
    apply Box.ext_components (left := first) (right := next)
      (Subsingleton.elim _ _) (firstNamed.symm.trans nextNamed) caps
    intro e sub before after
    have onGuard : (Extent.formula guard).holds sub := firstNamed.symm ▸ before
    obtain ⟨chart, listed, active⟩ := (FaceCharts.covers_iff guard sub).mp onGuard
    let clamp := clampClause chart
    have absorbed := FaceCharts.chart_absorbs active
    have firstAt := FreeChosenCircle.activeOfChart first firstNamed listed
    have nextAt := FreeChosenCircle.activeOfChart next nextNamed listed
    have firstAfter := first.extent.stable firstAt sub
    have nextAfter := next.extent.stable nextAt sub
    calc
      first.side.value sub before = first.side.value (clamp.thenDo sub) firstAfter :=
        (first.side.congruent absorbed firstAfter before).symm
      _ = FreeChosenCircle.space.restrict (first.side.value clamp firstAt) sub.lift :=
        (first.side.natural clamp sub firstAt firstAfter).symm
      _ = FreeChosenCircle.space.restrict (next.side.value clamp nextAt) sub.lift :=
        congrArg (fun line => FreeChosenCircle.space.restrict line sub.lift) (charts chart listed)
      _ = next.side.value (clamp.thenDo sub) nextAfter := next.side.natural clamp sub nextAt nextAfter
      _ = next.side.value sub after := next.side.congruent absorbed nextAfter after

/-- Exact equality of proper native compositions can be reduced to
canonical guards, one cap comparison, and finitely many line comparisons. -/
theorem proper_compose_eq_iff_charts (first next : FreeBox d) {firstGuard nextGuard : Dimension d}
    (firstNamed : Extent.formula firstGuard = first.extent)
    (nextNamed : Extent.formula nextGuard = next.extent)
    (firstOff : ¬ first.extent.holds CubeSub.identity)
    (nextOff : ¬ next.extent.holds CubeSub.identity) :
    FreeChosenCircle.compose first ⟨firstGuard, firstNamed⟩ =
      FreeChosenCircle.compose next ⟨nextGuard, nextNamed⟩ ↔
      ∃ guards : FaceCharts.canonical firstGuard = FaceCharts.canonical nextGuard,
        first.cap = next.cap ∧
        ∀ chart (listed : chart ∈ FaceCharts.canonical firstGuard),
          first.side.value (clampClause chart) (FreeChosenCircle.activeOfChart first firstNamed listed) =
            next.side.value (clampClause chart) (FreeChosenCircle.activeOfChart next nextNamed (guards ▸ listed)) := by
  refine (proper_compose_eq_iff first next ⟨firstGuard, firstNamed⟩ ⟨nextGuard, nextNamed⟩ firstOff nextOff).trans ?_
  constructor
  · intro same
    subst next
    have guards := (FaceCharts.canonical_eq_iff firstGuard nextGuard).mpr (firstNamed.trans nextNamed.symm)
    exact ⟨guards, rfl, fun _ _ => rfl⟩
  · rintro ⟨guards, cap, lines⟩
    let sameGuard := (FaceCharts.canonical_eq_iff firstGuard nextGuard).mp guards
    exact (box_eq_iff_charts first next firstNamed (sameGuard.trans nextNamed)).mpr
      ⟨cap, fun chart listed => lines chart listed⟩

end NatCubical.Glue.Sections.FreeChosenCircleOuterForm
