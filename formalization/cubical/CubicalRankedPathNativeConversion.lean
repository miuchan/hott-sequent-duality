import CubicalRankedPathNativeJudgements

namespace NatCubical.RankedPathWalls

open BoundSides (CubeSub Dimension)
open NatCubical.Glue.Sections

/-- Conversion whose entire derivation stays within the judgment
with whole-wall and lower-cap compatibility. -/
inductive NativeConversion (rank : Shape) : {Γ : List Shape} → {d : Nat} → {A : Shape} →
    Term rank Γ d A → Term rank Γ d A → Prop
  | refl {term : Term rank Γ d A} : NativeFormed rank term → NativeConversion rank term term
  | step {left right : Term rank Γ d A} :
      NativeFormed rank left → Step rank left right → NativeConversion rank left right
  | geometry {left right : Term rank Γ d A} :
      NativeFormed rank left → SameCube rank left right → NativeConversion rank left right
  | symm {left right : Term rank Γ d A} : NativeConversion rank left right → NativeConversion rank right left
  | trans {left middle right : Term rank Γ d A} :
      NativeConversion rank left middle → NativeConversion rank middle right → NativeConversion rank left right

variable {rank : Shape}

theorem NativeConversion.sound {left right : Term rank Γ d A} (proof : NativeConversion rank left right) :
    NativeFormed rank left ∧ NativeFormed rank right ∧ Conversion rank left right := by
  induction proof with
  | refl checked => exact ⟨checked, checked, .refl checked.formed⟩
  | step checked move =>
    have next := checked.reduce (.single move)
    exact ⟨checked, next, .step checked.formed next.formed move⟩
  | geometry checked same =>
    have next := checked.cube same
    exact ⟨checked, next, .geometry checked.formed next.formed same⟩
  | symm _ ih => exact ⟨ih.2.1, ih.1, ih.2.2.symm⟩
  | trans _ _ first second => exact ⟨first.1, second.2.1, first.2.2.trans second.2.2⟩

theorem NativeConversion.of_steps {left right : Term rank Γ d A} (path : Steps left right)
    (checked : NativeFormed rank left) : NativeConversion rank left right := by
  induction path with
  | refl => exact .refl checked
  | more move _ rest =>
    exact (NativeConversion.step checked move).trans (rest (checked.reduce (.single move)))

theorem NativeConversion.of_join {left right : Term rank Γ d A}
    (checked : NativeFormed rank left) (other : NativeFormed rank right)
    (joined : CubeJoin left right) : NativeConversion rank left right := by
  obtain ⟨_, _, fromLeft, fromRight, same⟩ := joined
  exact (NativeConversion.of_steps fromLeft checked).trans
    ((NativeConversion.geometry (checked.reduce fromLeft) same).trans
      (NativeConversion.of_steps fromRight other).symm)

/-- Allowing intermediate ranked terms with only upper-end
compatibility adds no equalities between native formed endpoints. -/
theorem NativeConversion.iff_conversion {left right : Term rank Γ d A}
    (checked : NativeFormed rank left) (other : NativeFormed rank right) :
    NativeConversion rank left right ↔ Conversion rank left right :=
  ⟨fun proof => proof.sound.2.2, fun proof => NativeConversion.of_join checked other proof.sound.2.2⟩

def Term.normalRepresentative (term : Term rank Γ d A) : Term rank Γ d A :=
  term.normalize.normal.canonicalCube

theorem NativeFormed.normalRepresentative {term : Term rank Γ d A} (checked : NativeFormed rank term) :
    NativeFormed rank term.normalRepresentative :=
  (checked.reduce term.normalize.path).cube term.normalize.normal.same_canonicalCube

theorem Term.normalRepresentative_terminal (term : Term rank Γ d A) : Terminal term.normalRepresentative := by
  intro next move
  obtain ⟨_, opposite, _⟩ := move.cube_transport term.normalize.normal.same_canonicalCube.symm
  exact term.normalize.terminal _ opposite

theorem Term.normalRepresentative_cutFree (term : Term rank Γ d A) :
    CubeQuotient.CutFree term.normalRepresentative :=
  CubeQuotient.cutFree_of_terminal _ term.normalRepresentative_terminal

theorem NativeFormed.to_normalRepresentative {term : Term rank Γ d A} (checked : NativeFormed rank term) :
    NativeConversion rank term term.normalRepresentative :=
  (NativeConversion.of_steps term.normalize.path checked).trans
    (.geometry (checked.reduce term.normalize.path) term.normalize.normal.same_canonicalCube)

/-- With native well-formedness checked, compare two terms by
literal comparison of canonical cut-free forms. -/
def Term.checkNativeConversion (left right : Term rank Γ d A) : Bool :=
  left.checkNative && (right.checkNative && left.normalRepresentative.literalEqual right.normalRepresentative)

theorem Term.checkNativeConversion_iff (left right : Term rank Γ d A) :
    left.checkNativeConversion right = true ↔ NativeConversion rank left right := by
  simp only [Term.checkNativeConversion, Bool.and_eq_true, NativeFormed.check_iff]
  constructor
  · rintro ⟨l, r, equal⟩
    apply (NativeConversion.iff_conversion l r).mpr
    exact (Conversion.check_normal_iff l.formed r.formed).mp equal
  · intro proof
    have read := proof.sound
    exact ⟨read.1, read.2.1, (Conversion.check_normal_iff read.1.formed read.2.1.formed).mpr read.2.2⟩

theorem NativeConversion.reindex {left right : Term rank Γ d A} (proof : NativeConversion rank left right)
    (sub : CubeSub d e) : NativeConversion rank (left.reindex sub) (right.reindex sub) := by
  have read := proof.sound
  exact NativeConversion.of_join (read.1.reindex sub) (read.2.1.reindex sub) (read.2.2.sound.2.2.reindex sub)

theorem NativeConversion.subst {left right : Term rank Γ d A} (proof : NativeConversion rank left right)
    (env : Environment rank Γ Δ d) (written : ∀ {B} (name : Var Γ B), NativeFormed rank (env name)) :
    NativeConversion rank (left.subst env) (right.subst env) := by
  have read := proof.sound
  exact NativeConversion.of_join (read.1.subst env written) (read.2.1.subst env written)
    (read.2.2.sound.2.2.subst env)

/-- The composition equation at any forcing signed substitution is
the actual full-wall step at that site, including proper faces in the
original cube. -/
theorem NativeFormed.full_wall_at {cap : Term rank Γ d rank} {walls : Walls rank Γ d}
    (formed : NativeFormed rank (.box cap walls)) (row : Dimension d × Term rank Γ (d+1) rank)
    (written : row ∈ walls.entries) (sub : CubeSub d e) (active : (Extent.formula row.1).holds sub) :
    NativeConversion rank ((Term.box cap walls).reindex sub)
      ((row.2.reindex sub.lift).reindex (CubeSub.close true)) := by
  have listed : (row.1.subst sub, row.2.reindex sub.lift) ∈ (walls.reindex sub).entries := by
    rw [walls.entries_reindex]
    exact List.mem_map_of_mem written
  have forced : (Extent.formula (row.1.subst sub)).holds CubeSub.identity := by
    rw [← Extent.formula_pull]
    change (Extent.formula row.1).holds (sub.thenDo CubeSub.identity)
    rw [cube_right_identity]
    exact active
  exact .step (formed.reindex sub) (.full (cap.reindex sub) (Active.of_entry _ listed forced))

theorem NativeFormed.lower_wall_at {cap : Term rank Γ d rank} {walls : Walls rank Γ d}
    (formed : NativeFormed rank (.box cap walls)) (row : Dimension d × Term rank Γ (d+1) rank)
    (written : row ∈ walls.entries) (sub : CubeSub d e) (active : (Extent.formula row.1).holds sub) :
    NativeConversion rank (cap.reindex sub) ((row.2.reindex sub.lift).reindex (CubeSub.close false)) := by
  cases formed with
  | box capFormed wallFormed compatible =>
    exact NativeConversion.of_join (capFormed.reindex sub)
      (((wallFormed.at_entry written).reindex sub.lift).reindex (CubeSub.close false))
      (compatible.lower row written sub active).sound.2.2

theorem NativeFormed.wall_overlap_at {cap : Term rank Γ d rank} {walls : Walls rank Γ d}
    (formed : NativeFormed rank (.box cap walls)) (first next : Dimension d × Term rank Γ (d+1) rank)
    (firstIn : first ∈ walls.entries) (nextIn : next ∈ walls.entries) (probe : CubeSub (d+1) e)
    (firstOn : (Extent.formula first.1).holds (CubeSub.weaken.thenDo probe))
    (nextOn : (Extent.formula next.1).holds (CubeSub.weaken.thenDo probe)) :
    NativeConversion rank (first.2.reindex probe) (next.2.reindex probe) := by
  cases formed with
  | box _ wallFormed compatible =>
    exact NativeConversion.of_join ((wallFormed.at_entry firstIn).reindex probe)
      ((wallFormed.at_entry nextIn).reindex probe)
      (compatible.whole_at_probe first next firstIn nextIn probe firstOn nextOn).sound.2.2

namespace NativeExamples

private abbrev scope := [Shape.path .nat]
private def p : Term .nat scope d (.path .nat) := .var .here
private def atZero : Term .nat scope d .nat := .pathApp p .bottom

private def boxFrom (wall : Term .nat scope 1 .nat) : Term .nat scope 0 .nat :=
  .box atZero (.cons .top atZero (.cons .top wall .nil))

private def inconsistentInterior : Term .nat scope 0 .nat :=
  boxFrom (.pathApp p (.meet (.literal 0 true) (.literal 0 false)))

/-- Both written walls have the same endpoints. The generic line
still distinguishes them, so upper validation alone is insufficient. -/
theorem interior_mismatch : Formed .nat inconsistentInterior ∧ ¬ NativeFormed .nat inconsistentInterior := by
  refine ⟨Formed.of_check _ (by decide +kernel), ?_⟩
  intro formed
  have yes := (NativeFormed.check_iff _).mpr formed
  have no : inconsistentInterior.checkNative = false := by decide +kernel
  rw [no] at yes
  contradiction

private def body : Term .nat scope 1 .nat :=
  .pathApp (.pathLam (.cut atZero (.var .here))) .top

private def nativeProgram : Term .nat scope 0 .nat := .cut (boxFrom body) (.var .here)

theorem nativeProgram_computes : NativeConversion .nat nativeProgram atZero :=
  (nativeProgram.checkNativeConversion_iff atZero).mp (by decide +kernel)

end NativeExamples

end NatCubical.RankedPathWalls
