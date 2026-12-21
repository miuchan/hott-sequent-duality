import CubicalRussellPathInduction
import CubicalFreeChosenCirclePoints

namespace NatCubical.Glue.Sections.SignatureNativeBasedJStrictNaturalityObstruction

open BasedIdentity (PointedFamily Motive)
open BoundSides (CubeSub)
open FreeCircleInterpretation (terminal forget)
open FreeChosenCirclePoints (depthValue emptyBox emptyAllowed)
open FreeChosenCirclePoints.Counting (space algebra depthValue_exact)
open VertexLabelKernel (Vertex)

noncomputable section

private abbrev pointFamily : PointedFamily terminal.{0} where
  total := terminal.{0}
  over := Map.identityMap _
  point := Map.identityMap _
  atPoint _ := rfl

private abbrev base := pointFamily.based
private abbrev projection := (forget.{0,0} space).pullbackProjection (forget.{0,0} base)
private abbrev total := (forget.{0,0} space).pullback (forget.{0,0} base)

/-- The motive's distinct labelled fillers are those of the original
    native vertex-table model, pulled back without changing the chosen Kan. -/
def motive : Motive pointFamily where
  total := total
  over := projection
  kan := (forget.{0,0} space).pullbackLift (forget.{0,0} base) |>.liftKan algebra.kan
  method := ⟨fun p => ⟨(pointFamily.reflValue p, fun _ => 0), rfl⟩,
    fun p sub => Subtype.ext (Prod.ext (pointFamily.reflexivity.natural p sub) rfl)⟩
  atMethod _ := rfl

private def swap (n : Nat) : Nat :=
  if n = 1 then 2 else if n = 2 then 1 else n

private theorem swap_twice (n : Nat) : swap (swap n) = n := by
  by_cases first : n = 1
  · subst n
    rfl
  · by_cases second : n = 2
    · subst n
      rfl
    · simp [swap, first, second]

/-- A strict isomorphism of the actual motive display, fixing its
    based context and the reflexivity method. -/
def relabel : FamilyMap motive.over motive.over (Map.identityMap _) where
  value := ⟨fun point => ⟨(point.val.1, fun v => swap (point.val.2 v)), point.property⟩, fun _ _ => rfl⟩
  over _ := rfl

theorem relabel_involutive :
    relabel.thenFamily relabel = FamilyMap.identityFamily motive.over :=
  FamilyMap.equal_of_value_eq fun point => Subtype.ext (Prod.ext rfl (funext fun v => swap_twice (point.val.2 v)))

theorem relabel_method : motive.method.thenMap relabel.value = motive.method :=
  rfl

private abbrev reflexive := pointFamily.reflValue (d := 0) (PUnit.unit : terminal.{0}.At 0)

private theorem computed_label : (motive.eliminate reflexive).val.2 (Fin.elim0 : Vertex 0) = 1 := by
  let reader := (forget.{0,0} space).pullbackFamilyMap (forget.{0,0} base)
  have box : reader.mapBox (motive.box reflexive) = emptyBox space algebra.point := by
    apply Box.ext_components
    · rfl
    · rfl
    · rfl
    · intro e sub before after
      exact (Extent.empty_elim after).elim
  have preserved := ((forget.{0,0} space).pullbackLift (forget.{0,0} base)).liftKan_preserves
    algebra.kan (motive.box reflexive) (Extent.empty_allowed 0)
  have result := preserved.trans (algebra.kan.compose_equal box _ (emptyAllowed space algebra.point))
  exact (congrArg (fun value : space.At 0 => value Fin.elim0) result).trans (depthValue_exact 1)

/-- The actual selected J fails strict naturality already at reflexivity
    and along an involutive map fixing all the declared input data. -/
theorem relabel_j_ne : relabel.value.apply (motive.eliminate reflexive) ≠ motive.eliminate reflexive := by
  intro same
  have label := congrArg (fun point : motive.total.At 0 => point.val.2 (Fin.elim0 : Vertex 0)) same
  change swap ((motive.eliminate reflexive).val.2 Fin.elim0) = (motive.eliminate reflexive).val.2 Fin.elim0 at label
  rw [computed_label] at label
  exact (by decide : swap 1 ≠ 1) label

/-- The failure is visible on the lower signed face of the entire
    specified computation witness as well. -/
theorem relabel_beta_ne :
    relabel.value.apply (motive.beta (d := 0) (PUnit.unit : terminal.{0}.At 0)) ≠ motive.beta (d := 0) (PUnit.unit : terminal.{0}.At 0) := by
  intro same
  let item := motive.beta (d := 0) (PUnit.unit : terminal.{0}.At 0)
  have closed := congrArg (fun point => motive.total.restrict point (CubeSub.close false)) same
  have reads := (relabel.value.natural item (CubeSub.close false)).symm.trans closed
  exact relabel_j_ne
    (((congrArg relabel.value.apply (motive.beta_lower (d := 0) (PUnit.unit : terminal.{0}.At 0))).symm.trans reads).trans
      (motive.beta_lower (d := 0) (PUnit.unit : terminal.{0}.At 0)))

theorem not_preserves : ¬ relabel.Preserves motive.kan motive.kan := by
  intro preserves
  let source := motive.box reflexive
  have unchanged : relabel.mapBox source = source := by
    apply Box.ext_components
    · rfl
    · rfl
    · exact congrArg (fun map => map.apply (PUnit.unit : terminal.{0}.At 0)) relabel_method
    · intro e sub before after
      exact (Extent.empty_elim after).elim
  exact relabel_j_ne ((preserves source (Extent.empty_allowed 0)).trans (motive.kan.compose_equal unchanged _ _))

end
end NatCubical.Glue.Sections.SignatureNativeBasedJStrictNaturalityObstruction
