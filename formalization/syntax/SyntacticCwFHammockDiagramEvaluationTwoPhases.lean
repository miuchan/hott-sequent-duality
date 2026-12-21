import SyntacticCwFHammockMovingDiagramEvaluation
import SyntacticCwFHammockTimedColumns

namespace SyntacticCwF.Hammock.DiagramEvaluationTwoPhases

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation)
open RoofNerves
open NatCubical.Glue.Sections.SignatureSimplicialOrdinals (ext)

universe u
noncomputable section

variable {C J H : SortCategory.{u,u}} (F : Functor H (DiagramHypercovers.category (C := C) J))
  (phase : Nerve.Simplex H 1)
private abbrev view := phase.comp F
local infixr:70 " ≫ " => C.thenDo

private abbrev join : (Nerve.ordinal 1).Hom 0 1 := ⟨by decide⟩

def transition : Transformation ((view F phase).obj 0) ((view F phase).obj 1) := ((view F phase).map join).toTransformation

private theorem two (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨i, bound⟩
  by_cases zero : i = 0
  · exact Or.inl (Fin.ext zero)
  · exact Or.inr (Fin.ext (show i = 1 by omega))

private theorem clockCases (time : Nerve.OrdinalMap 1 1) :
    time = Nerve.constantTime 1 false ∨ time = Nerve.OrdinalMap.identity 1 ∨ time = Nerve.constantTime 1 true := by
  rcases two (time.value 0) with low | low <;> rcases two (time.value 1) with high | high
  · exact Or.inl (ext fun i => by rcases two i with rfl | rfl <;> assumption)
  · exact Or.inr (Or.inl (ext fun i => by rcases two i with rfl | rfl <;> assumption))
  · have order := time.mono (a := 0) (b := 1) (by decide)
    rw [low, high] at order
    contradiction
  · exact Or.inr (Or.inr (ext fun i => by rcases two i with rfl | rfl <;> assumption))

private theorem atZero {n : Nat} (old : Nerve.Simplex J n) :
    MovingDiagramEvaluation.diagram F old ((Nerve.constantTime n false).functor.comp phase) =
      Nerve.homotopy (transition F phase) old (Nerve.constantTime n false) := by
  refine Eq.trans ?_ (Nerve.homotopy_zero (transition F phase) old).symm
  refine Functor.ext_pointwise
    (first := MovingDiagramEvaluation.diagram F old ((Nerve.constantTime n false).functor.comp phase))
    (next := Nerve.map ((view F phase).obj 0) old) (fun _ => rfl) ?_
  intro i j f
  apply heq_of_eq
  change ((view F phase).obj 0).map (old.map f) ≫ ((view F phase).map ((Nerve.ordinal 1).id 0)).component (old.obj j) = _
  rw [(view F phase).map_id]
  exact C.then_id _

private theorem atOne {n : Nat} (old : Nerve.Simplex J n) :
    MovingDiagramEvaluation.diagram F old ((Nerve.constantTime n true).functor.comp phase) =
      Nerve.homotopy (transition F phase) old (Nerve.constantTime n true) := by
  refine Eq.trans ?_ (Nerve.homotopy_one (transition F phase) old).symm
  refine Functor.ext_pointwise
    (first := MovingDiagramEvaluation.diagram F old ((Nerve.constantTime n true).functor.comp phase))
    (next := Nerve.map ((view F phase).obj 1) old) (fun _ => rfl) ?_
  intro i j f
  apply heq_of_eq
  change ((view F phase).obj 1).map (old.map f) ≫ ((view F phase).map ((Nerve.ordinal 1).id 1)).component (old.obj j) = _
  rw [(view F phase).map_id]
  exact C.then_id _

private theorem atMixed (old : Nerve.Simplex J 1) :
    MovingDiagramEvaluation.diagram F old ((Nerve.OrdinalMap.identity 1).functor.comp phase) =
      Nerve.homotopy (transition F phase) old (Nerve.OrdinalMap.identity 1) := by
  have vertex (i : Fin 2) : (MovingDiagramEvaluation.diagram F old ((Nerve.OrdinalMap.identity 1).functor.comp phase)).obj i =
      (Nerve.homotopy (transition F phase) old (Nerve.OrdinalMap.identity 1)).obj i := by
    rcases two i with rfl | rfl <;> rfl
  apply Functor.ext_pointwise vertex
  intro i j f
  rcases two i with rfl | rfl <;> rcases two j with rfl | rfl
  · apply heq_of_eq
    change ((view F phase).obj 0).map (old.map f) ≫ ((view F phase).map ((Nerve.ordinal 1).id 0)).component (old.obj 0) =
      ((view F phase).obj 0).map (old.map f)
    rw [(view F phase).map_id]
    exact C.then_id _
  · rfl
  · exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) f.down)
  · apply heq_of_eq
    change ((view F phase).obj 1).map (old.map f) ≫ ((view F phase).map ((Nerve.ordinal 1).id 1)).component (old.obj 1) =
      ((view F phase).obj 1).map (old.map f)
    rw [(view F phase).map_id]
    exact C.then_id _

private def edge {n : Nat} {i j : Fin (n+1)} (f : (Nerve.ordinal n).Hom i j) : Nerve.OrdinalMap 1 n where
  value k := if k.val = 0 then i else j
  mono {a b} h := by
    rcases two a with rfl | rfl <;> rcases two b with rfl | rfl <;> first
    | exact Nat.le_refl _
    | exact f.down
    | exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) h)

private theorem retagMap {F G : Nerve.Simplex C 1} (same : F = G) : HEq (F.map join) (G.map join) := by
  cases same
  rfl

/-- Diagonal evaluation of an exact interval of diagrams agrees with
    the ordinary timed-column nerve homotopy in every mixed row. -/
theorem reads {n : Nat} (old : Nerve.Simplex J n) (time : Nerve.OrdinalMap n 1) :
    MovingDiagramEvaluation.diagram F old (time.functor.comp phase) = Nerve.homotopy (transition F phase) old time := by
  let left := MovingDiagramEvaluation.diagram F old (time.functor.comp phase)
  let right := Nerve.homotopy (transition F phase) old time
  have sameOnEdge {i j : Fin (n+1)} (f : (Nerve.ordinal n).Hom i j) :
      Nerve.restrict left (edge f) = Nerve.restrict right (edge f) := by
    refine (MovingDiagramEvaluation.diagram_restrict F old (time.functor.comp phase) (edge f)).symm.trans
      (Eq.trans ?_ (Nerve.homotopy_restrict (transition F phase) old time (edge f)))
    change MovingDiagramEvaluation.diagram F (Nerve.restrict old (edge f)) (((edge f).comp time).functor.comp phase) =
      Nerve.homotopy (transition F phase) (Nerve.restrict old (edge f)) ((edge f).comp time)
    rcases clockCases ((edge f).comp time) with clock | clock | clock <;> rw [clock]
    · exact atZero F phase _
    · exact atMixed F phase _
    · exact atOne F phase _
  apply Functor.ext_pointwise (fun i => congrArg (fun simplex => simplex.obj 0) (sameOnEdge ((Nerve.ordinal n).id i)))
  intro i j f
  exact retagMap (sameOnEdge f)

end
end SyntacticCwF.Hammock.DiagramEvaluationTwoPhases
