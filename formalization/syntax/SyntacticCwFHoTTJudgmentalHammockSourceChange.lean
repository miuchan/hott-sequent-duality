import SyntacticCwFHoTTJudgmentalHammockRoofCompositionHomotopy

namespace SyntacticCwF.Hammock.RoofComposition.SourceChange

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.SignatureHypercoverSpanComposition (graph pair compose refine refine_id refine_compose refine_left refine_right)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers (Cocycle HypercoverSystem)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)

universe u

variable {C : SortCategory.{u,u}} {W : ∀ {A B : C.Obj}, C.Hom A B → Prop}
  (system : HypercoverSystem (D := C) W) {S X : C.Obj} (f : C.Hom S X) (Y : C.Obj)

local infixr:70 " ≫ " => C.thenDo

/-- Precomposing an original acyclic roof uses its chosen pullback
    along the original arrow via the graph's identity denominator. -/
def pullbackAlong : Functor (Cocycle.category W X Y) (Cocycle.category W S Y) where
  obj roof := compose system (graph system f) roof
  map move := refine system (Cocycle.Refinement.identity W (graph system f)) move
  map_id roof := refine_id system (graph system f) roof
  map_comp first next := by
    have keep : Cocycle.Refinement.compose W (Cocycle.Refinement.identity W (graph system f))
        (Cocycle.Refinement.identity W (graph system f)) = Cocycle.Refinement.identity W (graph system f) :=
      (Cocycle.category W S X).id_then _
    exact (congrArg (fun a : Cocycle.Refinement W (graph system f) (graph system f) =>
      refine system a (Cocycle.Refinement.compose W first next)) keep.symm).trans (refine_compose system _ _ _ _)

theorem pullbackAlong_apex (roof : Cocycle (D := C) W X Y) :
    ((pullbackAlong system f Y).obj roof).apex = (system.baseChange f roof.left roof.cover).val.apex := rfl

theorem pullbackAlong_left (roof : Cocycle (D := C) W X Y) :
    ((pullbackAlong system f Y).obj roof).left = (system.baseChange f roof.left roof.cover).val.left :=
  C.then_id _

theorem pullbackAlong_right (roof : Cocycle (D := C) W X Y) :
    ((pullbackAlong system f Y).obj roof).right =
      (system.baseChange f roof.left roof.cover).val.right ≫ roof.right := rfl

theorem pullbackAlong_map_left {before after : Cocycle (D := C) W X Y}
    (move : Cocycle.Refinement W before after) :
    ((pullbackAlong system f Y).map move).value ≫ (system.baseChange f after.left after.cover).val.left =
      (system.baseChange f before.left before.cover).val.left :=
  (refine_left system (Cocycle.Refinement.identity W (graph system f)) move).trans (C.then_id _)

theorem pullbackAlong_map_right {before after : Cocycle (D := C) W X Y}
    (move : Cocycle.Refinement W before after) :
    ((pullbackAlong system f Y).map move).value ≫ (system.baseChange f after.left after.cover).val.right =
      (system.baseChange f before.left before.cover).val.right ≫ move.value :=
  refine_right system (Cocycle.Refinement.identity W (graph system f)) move

variable (M : Marking C) (marked : ∀ {A B} (g : C.Hom A B), W g → M.weak g)
  (refinementMarked : ∀ {A B} {first next : Cocycle (D := C) W A B},
    (move : Cocycle.Refinement W first next) → M.weak move.value)

/-- Preconcatenation in the literal reduced hammock by the
    one-forward-column point of the original arrow. -/
noncomputable def preForward : Simplicial.Map (mappingSpace M X Y) (mappingSpace M S Y) where
  apply h := (composition M S X Y).apply ((forward M f).apply PUnit.unit, h)
  natural shape h := by
    let p := forward M f
    have reads : (p.apply PUnit.unit, (mappingSpace M X Y).restrict shape h) =
        ((mappingSpace M S X).restrict shape (p.apply PUnit.unit), (mappingSpace M X Y).restrict shape h) :=
      Prod.ext (p.natural shape PUnit.unit) rfl
    exact (congrArg (composition M S X Y).apply reads).trans ((composition M S X Y).natural shape (p.apply PUnit.unit, h))

/-- At all degrees the graph entrance deletes the actual backward
    identity and yields the original forward point. -/
theorem graphEntrance :
    (Simplicial.vertex (graph system f)).thenMap (roofMap M marked refinementMarked S X) = forward M f := by
  apply Simplicial.Map.ext
  intro n _
  let initial := Column.constant M n S
  let tail := forwardWord M n f
  change Word.reduce (.cons .backward (Edge.identity (Column.marking M n) .backward initial) tail) = Word.reduce tail
  exact Word.reduce_eq_of_steps (.single (.drop .backward tail))

/-- Specialize the actual binary composition homotopy to the constant
    graph in the first variable. The endpoints are chosen roof
    pullback followed by entrance, and literal forward preconcatenation. -/
noncomputable def homotopy :
    Simplicial.Homotopy
      ((Simplicial.nerveMap (pullbackAlong system f Y)).thenMap (roofMap M marked refinementMarked S Y))
      ((roofMap M marked refinementMarked X Y).thenMap (preForward f Y M)) := by
  let Graph := Simplicial.vertex (D := Cocycle.category W S X) (graph system f)
  let Q := Simplicial.nerve (Cocycle.category W X Y)
  let together : Simplicial.Map Q (simplicialProduct (Simplicial.nerve (Cocycle.category W S X)) Q) :=
    ⟨fun roof => (Graph.apply PUnit.unit, roof), fun shape _ => Prod.ext (Graph.natural shape PUnit.unit) rfl⟩
  let binary := compositionHomotopy (X := S) (Y := X) (Z := Y) M system marked refinementMarked
  let roofSend := roofMap M marked refinementMarked X Y
  have graphReads : ∀ n, (roofMap M marked refinementMarked S X).apply (Graph.apply (n := n) PUnit.unit) =
      (forward M f).apply (n := n) PUnit.unit :=
    fun n => congrArg (fun map => map.apply (n := n) PUnit.unit) (graphEntrance system f M marked refinementMarked)
  refine
    { value := fun roof time => binary.value (together.apply roof) time
      zero := fun roof => binary.zero (together.apply roof)
      one := ?_
      natural := ?_ }
  · intro n roof
    exact (binary.one (together.apply roof)).trans
      (congrArg (fun first => (composition M S X Y).apply (first, roofSend.apply roof)) (graphReads n))
  · intro m n shape roof time
    exact (congrArg (fun pair => binary.value pair (shape.comp time)) (together.natural shape roof)).trans
      (binary.natural shape (together.apply roof) time)

end SyntacticCwF.Hammock.RoofComposition.SourceChange

namespace SyntacticCwF.HoTTComprehension.Judgmental.HammockRoofWords

open SyntacticCwF.Hammock.RoofComposition
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)

variable {S X : TelescopeContext} (f : Arrow S X) (Y : TelescopeContext)

/-- In the actual judgmental category, use the fixed hypercover
    system's original chosen pullback along any source substitution. -/
noncomputable def contextualSourceChange :=
  SourceChange.pullbackAlong sectionHypercoverSystem f Y

/-- The actual acyclic roof entrance intertwines source pullback and
    forward preconcatenation by this all-degree simplicial homotopy. -/
noncomputable def contextualSourceChangeHomotopy :
    Simplicial.Homotopy
      ((Simplicial.nerveMap (contextualSourceChange f Y)).thenMap (acyclicToHammock S Y))
      ((acyclicToHammock X Y).thenMap (SourceChange.preForward f Y contextualMarking)) :=
  SourceChange.homotopy sectionHypercoverSystem f Y contextualMarking
    (fun _ marked => WeakUnderPullback.weak marked.2) acyclicRefinement_marked

variable {B : TelescopeContext} {S₀ X₀ : FibrantSlice.Object B}
  (g : FibrantSlice.Arrow S₀ X₀) (Y₀ : FibrantSlice.Object B)

noncomputable def sliceSourceChange :=
  SourceChange.pullbackAlong (FibrantSlice.hypercovers B) g Y₀

/-- The actual slice lift obeys the same source-change homotopy,
    retaining the prescribed displayed base throughout. -/
noncomputable def sliceSourceChangeHomotopy :
    Simplicial.Homotopy
      ((Simplicial.nerveMap (sliceSourceChange g Y₀)).thenMap (sliceAcyclicToHammock S₀ Y₀))
      ((sliceAcyclicToHammock X₀ Y₀).thenMap (SourceChange.preForward g Y₀ (sliceMarking B))) :=
  SourceChange.homotopy (FibrantSlice.hypercovers B) g Y₀ (sliceMarking B)
    (fun _ marked => marked.2) sliceAcyclicRefinement_marked

end SyntacticCwF.HoTTComprehension.Judgmental.HammockRoofWords
