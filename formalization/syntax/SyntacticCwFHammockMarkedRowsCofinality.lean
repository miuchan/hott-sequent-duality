import SyntacticCwFHammockMovingRoofs
import CubicalSignatureMarkedDiagramRows
import CubicalSignatureMarkedSubcategoryCofinality
import CubicalSignatureQuillenRealizedEquivalence

namespace SyntacticCwF.Hammock.MarkedRowsCofinality

open NatCubical.Glue.Sections
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation Inverse)
open GuardedCarrierReflection
open Localization (MarkedFactor)
open RoofNerves
open SignatureCocycleNerveInitiality (Contraction)
open SignatureSimplicialRealization (Simplicial Bisimplicial)
open SignatureSimplicialFibrantReduction (nativeRealization)
open SignatureMarkedDiagramRows (Move category)
open MovingRoofs (Replacement)

universe j u
noncomputable section

variable {C : SortCategory.{u,u}}

/-- Only changes of comparison target are needed in the strict comma
    of the row inclusion. Its original source is held at the actual identity. -/
abbrev ActionAlongTarget (V M : Marking C) (data : Replacement V M) :=
  ∀ {a b : (MovingRoofs.arrows M).Obj} (s : (MovingRoofs.arrows M).Hom a b),
    a.source = b.source → HEq s.source (C.id a.source) → V.weak s.target → V.weak (data.selected.map s)

private theorem markedIdentityHEq (V : Marking C) {A B : C.Obj} (f : C.Hom A B)
    (same : A = B) (reads : HEq f (C.id A)) : V.weak f := by
  cases same
  exact (eq_of_heq reads).symm ▸ V.identity A

theorem ActionAlongTarget.ofSides (V M : Marking C) (data : Replacement V M)
    (both : ∀ {a b : (MovingRoofs.arrows M).Obj} (s : (MovingRoofs.arrows M).Hom a b),
      V.weak s.source → V.weak s.target → V.weak (data.selected.map s)) : ActionAlongTarget V M data :=
  fun s same reads right => both s (markedIdentityHEq V s.source same reads) right

variable (V M : Marking C)
  (keeps : ∀ {A B} (f : C.Hom A B), V.weak f → M.weak f)
  (data : Replacement V M)
  (graphMark : ∀ f, M.weak (data.graph.component f))
  (actionMark : ActionAlongTarget V M data)

variable (J : SortCategory.{j,j})

abbrev rowMark {F G : Functor J C} (f : (category J M).Hom F G) := ∀ i, V.weak (f.component i)

private theorem rowIdentity (F : Functor J C) : rowMark V M J ((category J M).id F) :=
  fun i => V.identity (F.obj i)

private theorem rowCompose {F G H : Functor J C} {f : (category J M).Hom F G} {g : (category J M).Hom G H}
    (left : rowMark V M J f) (right : rowMark V M J g) : rowMark V M J ((category J M).thenDo f g) :=
  fun i => V.compose (left i) (right i)

private theorem rowExt {F G : Functor J C} {f g : (category J M).Hom F G}
    (same : ∀ i, f.component i = g.component i) : f = g := by
  cases f with
  | mk f fm =>
    cases g with
    | mk g gm =>
      cases f with
      | mk f fn =>
        cases g with
        | mk g gn =>
          cases funext same
          rfl

private abbrev Wide := SignatureMarkedSubcategoryCofinality.category (rowMark V M J)
  (rowIdentity V M J) (rowCompose V M J)

variable (seed : Functor J C)

private abbrev Routes := SignatureMarkedSubcategoryCofinality.Comma (rowMark V M J)
  (rowIdentity V M J) (rowCompose V M J) seed

/-- A strict diagram route names its entire family of moving marked arrows.
    The horizontal naturality squares are deliberately unrestricted. -/
private def arrows (route : (Routes V M J seed).Obj) : Functor J (MovingRoofs.arrows M) where
  obj i := ⟨seed.obj i, route.model.obj i, route.route.component i, route.route.marked i⟩
  map f := ⟨seed.map f, route.model.map f, (route.route.natural f).symm⟩
  map_id i := UnrestrictedArrowSquares.Square.ext M (seed.map_id i) (route.model.map_id i)
  map_comp f g := UnrestrictedArrowSquares.Square.ext M (seed.map_comp f g) (route.model.map_comp f g)

private def stage (route : (Routes V M J seed).Obj) : Functor J C := (arrows V M J seed route).comp data.selected

private def factor (route : (Routes V M J seed).Obj) :
    MarkedFactor (C := category J M) (rowMark V M J) route.route where
  apex := stage V M data J seed route
  graph := ⟨⟨fun i => data.graph.component ((arrows V M J seed route).obj i),
    fun f => data.graph.natural ((arrows V M J seed route).map f)⟩,
    fun i => graphMark ((arrows V M J seed route).obj i)⟩
  left := ⟨⟨fun i => data.exit.component ((arrows V M J seed route).obj i),
    fun f => data.exit.natural ((arrows V M J seed route).map f)⟩,
    fun i => keeps _ (data.exitMarked ((arrows V M J seed route).obj i))⟩
  right := ⟨⟨fun i => data.cover.component ((arrows V M J seed route).obj i),
    fun f => data.cover.natural ((arrows V M J seed route).map f)⟩,
    fun i => keeps _ (data.coverMarked ((arrows V M J seed route).obj i))⟩
  graph_left := rowExt M J fun i => data.graph_exit ((arrows V M J seed route).obj i)
  graph_right := rowExt M J fun i => data.graph_cover ((arrows V M J seed route).obj i)
  left_marked i := data.exitMarked ((arrows V M J seed route).obj i)
  right_marked i := data.coverMarked ((arrows V M J seed route).obj i)

section Moving

variable {first next : (Routes V M J seed).Obj} (r : (Routes V M J seed).Hom first next)

private def atSquare (i : J.Obj) : (MovingRoofs.arrows M).Hom
    ((arrows V M J seed first).obj i) ((arrows V M J seed next).obj i) where
  source := C.id (seed.obj i)
  target := r.val.val.component i
  commutes := (congrArg (fun m : (category J M).Hom seed next.model => m.component i) r.property).trans
    (C.id_then _).symm

private theorem pastes {i j : J.Obj} (f : J.Hom i j) :
    (MovingRoofs.arrows M).thenDo ((arrows V M J seed first).map f) (atSquare V M J seed r j) =
      (MovingRoofs.arrows M).thenDo (atSquare V M J seed r i) ((arrows V M J seed next).map f) :=
  UnrestrictedArrowSquares.Square.ext M ((C.then_id _).trans (C.id_then _).symm) (r.val.val.natural f)

private def stageMove : (category J M).Hom (stage V M data J seed first) (stage V M data J seed next) :=
  ⟨⟨fun i => data.selected.map (atSquare V M J seed r i),
    fun f => (data.selected.map_comp _ _).symm.trans
      ((congrArg data.selected.map (pastes V M J seed r f)).trans (data.selected.map_comp _ _))⟩,
    fun i => keeps _ (actionMark (atSquare V M J seed r i) rfl HEq.rfl (r.val.property i))⟩

end Moving

/-- Moving marked factors in the actual strict comma under an entire
    original horizontal diagram, with all original diagram components. -/
def factors : SignatureMarkedSubcategoryCofinality.Factors (C := category J M)
    (rowMark V M J) (rowIdentity V M J) (rowCompose V M J) seed where
  factor := factor V M keeps data graphMark J seed
  map := stageMove V M keeps data actionMark J seed
  marked r i := actionMark (atSquare V M J seed r i) rfl HEq.rfl (r.val.property i)
  graph r := rowExt M J fun i =>
    (data.graph.natural (atSquare V M J seed r i)).symm.trans (C.id_then _)
  left r := rowExt M J fun i => (data.exit.natural (atSquare V M J seed r i)).trans (C.then_id _)
  right r := rowExt M J fun i => data.cover.natural (atSquare V M J seed r i)
  identity diagram := rowExt M J fun i => data.selected.map_id ((arrows V M J seed diagram).obj i)
  compose f g := rowExt M J fun i => by
    have same : atSquare V M J seed ((Routes V M J seed).thenDo f g) i =
        (MovingRoofs.arrows M).thenDo (atSquare V M J seed f i) (atSquare V M J seed g i) :=
      UnrestrictedArrowSquares.Square.ext M (C.id_then _).symm rfl
    exact (congrArg data.selected.map same).trans
      (data.selected.map_comp (atSquare V M J seed f i) (atSquare V M J seed g i))

/-- Each strict comma at the original marked-row inclusion contracts. -/
def commaContraction : Contraction (Routes V M J seed) :=
  SignatureMarkedSubcategoryCofinality.contraction (factors V M keeps data graphMark actionMark J seed)

private def intoWide : Functor (category J V) (Wide V M J) where
  obj := id
  map f := ⟨⟨f.toTransformation, fun i => keeps _ (f.marked i)⟩, f.marked⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private def fromWide : Functor (Wide V M J) (category J V) where
  obj := id
  map f := ⟨f.val.toTransformation, f.property⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private abbrev includeRows := SignatureMarkedSubcategoryCofinality.include_ (rowMark V M J) (rowIdentity V M J) (rowCompose V M J)

private theorem into_from : (intoWide V M keeps J).comp (fromWide V M J) = Nerve.identity _ := rfl
private theorem from_into : (fromWide V M J).comp (intoWide V M keeps J) = Nerve.identity _ := rfl

private theorem inclusionReads : (intoWide V M keeps J).comp (includeRows V M J) =
    SignatureMarkedDiagramRows.map J V M (Nerve.identity C) keeps := rfl

/-- Widening the vertical marks is an equivalence on the realized
    category of actual diagrams of any fixed horizontal shape. -/
def realizedInverse : Inverse (nativeRealization.nerveFunctor.map
    (SignatureMarkedDiagramRows.map J V M (Nerve.identity C) keeps)) := by
  let eval := nativeRealization.nerveFunctor
  have first : Inverse (eval.map (intoWide V M keeps J)) :=
    nativeRealization.strictInverse (Simplicial.nerveMap (intoWide V M keeps J)) (Simplicial.nerveMap (fromWide V M J))
      (congrArg Simplicial.nerveMap (into_from V M keeps J)) (congrArg Simplicial.nerveMap (from_into V M keeps J))
  have second : Inverse (eval.map (includeRows V M J)) :=
    SignatureQuillenDoubleNerve.realizedInverse (includeRows V M J) nativeRealization
      (commaContraction V M keeps data graphMark actionMark J)
  have merged : Inverse (eval.map ((intoWide V M keeps J).comp (includeRows V M J))) :=
    (eval.map_comp (intoWide V M keeps J) (includeRows V M J)).symm ▸ composeInverse first second
  exact inclusionReads V M keeps J ▸ merged

end
end SyntacticCwF.Hammock.MarkedRowsCofinality
