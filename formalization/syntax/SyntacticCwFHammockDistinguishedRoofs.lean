import SyntacticCwFHammockDistinguishedColumn
import SyntacticCwFHoTTJudgmentalHammockComparison

namespace SyntacticCwF.Hammock.DistinguishedColumn

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers
  (Cocycle)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor Inverse Transformation)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial Realization)

universe u v w

variable {C : SortCategory.{u,u}} (M : Marking C) (X Y : C.Obj)
variable (marked : ∀ {a b : Cocycle (D := C) M.weak X Y}, (move : Cocycle.Refinement M.weak a b) → M.weak move.value)

local infixr:70 " ≫ " => C.thenDo

private structure ExpandedRoof where
  pivot : C.Obj
  apex : C.Obj
  initial : C.Hom pivot X
  middle : C.Hom apex pivot
  final : C.Hom apex Y
  initialMarked : M.weak initial
  middleMarked : M.weak middle

private structure ExpandedMove (a b : ExpandedRoof M X Y) where
  pivot : C.Hom a.pivot b.pivot
  apex : C.Hom a.apex b.apex
  pivotMarked : M.weak pivot
  apexMarked : M.weak apex
  initial : pivot ≫ b.initial = a.initial
  middle : apex ≫ b.middle = a.middle ≫ pivot
  final : apex ≫ b.final = a.final

private theorem ExpandedMove.ext {a b : ExpandedRoof M X Y} {f g : ExpandedMove M X Y a b}
    (front : f.pivot = g.pivot) (back : f.apex = g.apex) : f = g := by
  cases f
  cases g
  cases front
  cases back
  rfl

private def expanded : SortCategory.{u,u} where
  Obj := ExpandedRoof M X Y
  Hom := ExpandedMove M X Y
  id a := ⟨C.id a.pivot, C.id a.apex, M.identity _, M.identity _,
    C.id_then a.initial, (C.id_then a.middle).trans (C.then_id a.middle).symm, C.id_then a.final⟩
  thenDo {a b c} f g := ⟨f.pivot ≫ g.pivot, f.apex ≫ g.apex, M.compose f.pivotMarked g.pivotMarked,
    M.compose f.apexMarked g.apexMarked,
    (C.assoc f.pivot g.pivot c.initial).trans ((congrArg (C.thenDo f.pivot) g.initial).trans f.initial),
    (C.assoc f.apex g.apex c.middle).trans ((congrArg (C.thenDo f.apex) g.middle).trans
      ((C.assoc f.apex b.middle g.pivot).symm.trans
        ((congrArg (fun arrow => arrow ≫ g.pivot) f.middle).trans (C.assoc a.middle f.pivot g.pivot)))),
    (C.assoc f.apex g.apex c.final).trans ((congrArg (C.thenDo f.apex) g.final).trans f.final)⟩
  id_then f := ExpandedMove.ext M X Y (C.id_then f.pivot) (C.id_then f.apex)
  then_id f := ExpandedMove.ext M X Y (C.then_id f.pivot) (C.then_id f.apex)
  assoc f g h := ExpandedMove.ext M X Y (C.assoc f.pivot g.pivot h.pivot) (C.assoc f.apex g.apex h.apex)

private def pivotFunctor : Functor (expanded M X Y) C :=
  ⟨ExpandedRoof.pivot, ExpandedMove.pivot, fun _ => rfl, fun _ _ => rfl⟩

private def apexFunctor : Functor (expanded M X Y) C :=
  ⟨ExpandedRoof.apex, ExpandedMove.apex, fun _ => rfl, fun _ _ => rfl⟩

private def expandedWord {n : Nat} (s : Nerve.Simplex (expanded M X Y) n) : Raw M X Y n := by
  let pivot : Column M n := ⟨s.comp (pivotFunctor M X Y), fun step => (s.map step).pivotMarked⟩
  let apex : Column M n := ⟨s.comp (apexFunctor M X Y), fun step => (s.map step).apexMarked⟩
  let initial : Column.Hom pivot (Column.constant M n X) :=
    ⟨fun i => (s.obj i).initial, fun {i _} step =>
      (s.map step).initial.trans (C.then_id (s.obj i).initial).symm⟩
  let middle : Column.Hom apex pivot :=
    ⟨fun i => (s.obj i).middle, fun step => (s.map step).middle⟩
  let final : Column.Hom apex (Column.constant M n Y) :=
    ⟨fun i => (s.obj i).final, fun {i _} step =>
      (s.map step).final.trans (C.then_id (s.obj i).final).symm⟩
  exact ⟨⟨pivot, ⟨initial, fun i => (s.obj i).initialMarked⟩⟩,
    .cons .backward ⟨middle, fun i => (s.obj i).middleMarked⟩
      (.cons .forward final (Word.nil (M := Column.marking M n) (Column.constant M n Y)))⟩

private noncomputable def expandedEntrance :
    Simplicial.Map (Simplicial.nerve (expanded M X Y)) (space M X Y) :=
  (⟨expandedWord M X Y, fun _ _ => by rfl⟩ : Simplicial.Map _ (rawSpace M X Y)).thenMap (normalize M X Y)

private def atHead : Functor (Cocycle.category M.weak X Y) (expanded M X Y) where
  obj a := ⟨a.apex, a.apex, a.left, C.id _, a.right, a.cover, M.identity _⟩
  map f := ⟨f.value, f.value, marked f, marked f, f.left,
    (C.then_id _).trans (C.id_then _).symm, f.right⟩
  map_id _ := ExpandedMove.ext M X Y rfl rfl
  map_comp _ _ := ExpandedMove.ext M X Y rfl rfl

private def inTail : Functor (Cocycle.category M.weak X Y) (expanded M X Y) where
  obj a := ⟨X, a.apex, C.id X, a.left, a.right, M.identity X, a.cover⟩
  map f := ⟨C.id X, f.value, M.identity X, marked f, C.id_then _,
    f.left.trans (C.then_id _).symm, f.right⟩
  map_id _ := ExpandedMove.ext M X Y rfl rfl
  map_comp _ _ := ExpandedMove.ext M X Y (C.id_then _).symm rfl

private def slide : Transformation (atHead M X Y marked) (inTail M X Y marked) where
  component a := ⟨a.left, C.id a.apex, a.cover, M.identity _, C.then_id _,
    rfl, C.id_then _⟩
  natural f := ExpandedMove.ext M X Y (f.left.trans (C.then_id _).symm)
    ((C.then_id _).trans (C.id_then _).symm)

/-- The actual weak-roof entrance with the original denominator in the
    distinguished position. The auxiliary padded tail is normalized. -/
noncomputable def roofEntrance : Simplicial.Map
    (Simplicial.nerve (Cocycle.category M.weak X Y)) (space M X Y) :=
  (Simplicial.nerveMap (atHead M X Y marked)).thenMap (expandedEntrance M X Y)

theorem roofEntrance_reads {n : Nat} (simplex : Nerve.Simplex (Cocycle.category M.weak X Y) n) :
    let head : Head M X n := ⟨RoofWords.apexColumn M M.weak marked simplex,
      ⟨RoofWords.leftLeg M M.weak marked simplex, fun i => (simplex.obj i).cover⟩⟩
    (roofEntrance M X Y marked).apply simplex = normalForm M X Y
      ⟨head, .cons .forward (RoofWords.rightLeg M M.weak marked simplex) (Word.nil (M := Column.marking M n) (Column.constant M n Y))⟩ := by
  intro head
  exact congrArg (Sigma.mk head) (Word.reduce_eq_of_steps (.single (.drop .backward _)))

theorem roofEntrance_forget :
    (roofEntrance M X Y marked).thenMap (forget M X Y) =
      RoofWords.toHammock M M.weak marked (fun _ cover => cover) := by
  apply Simplicial.Map.ext
  intro n simplex
  exact (congrArg (forget M X Y).apply (roofEntrance_reads M X Y marked simplex)).trans
    (reduce_tail M X Y _ _)

private theorem inTail_reads :
    (Simplicial.nerveMap (inTail M X Y marked)).thenMap (expandedEntrance M X Y) =
      (RoofWords.toHammock M M.weak marked (fun _ cover => cover)).thenMap (prependIdentity M X Y) := rfl

/-- Sliding the original denominator from the distinguished position to
    the tail is an actual homotopy before the distinguished slot is
    forgotten. Its only moving vertical component is the denominator. -/
noncomputable def roofSlide :
    Simplicial.Homotopy (roofEntrance M X Y marked)
      ((RoofWords.toHammock M M.weak marked (fun _ cover => cover)).thenMap (prependIdentity M X Y)) := by
  rw [← inTail_reads M X Y marked]
  let hom := Simplicial.nerveHomotopy (Nerve.transformationHomotopy (slide M X Y marked))
  let route := expandedEntrance M X Y
  exact ⟨fun s time => route.apply (hom.value s time),
    fun s => congrArg route.apply (hom.zero s),
    fun s => congrArg route.apply (hom.one s),
    fun shape s time => (congrArg route.apply (hom.natural shape s time)).trans (route.natural shape _)⟩

/-- If the comparison into the distinguished-column colimit is realized
    as an equivalence, the original roof-to-hammock comparison is as well. -/
noncomputable def roofInverseOfEntrance {T : SortCategory.{v,w}} (eval : Realization.{u,v,w} T)
    (entered : Inverse (eval.functor.map (roofEntrance M X Y marked))) :
    Inverse (eval.functor.map (RoofWords.toHammock M M.weak marked (fun _ cover => cover))) := by
  let e := eval.functor.map (roofEntrance M X Y marked)
  let forgetMap := eval.functor.map (forget M X Y)
  let includeMap := eval.functor.map (prependIdentity M X Y)
  let comparison := eval.functor.map (RoofWords.toHammock M M.weak marked (fun _ cover => cover))
  have reads : T.thenDo e forgetMap = comparison :=
    (eval.functor.map_comp _ _).symm.trans (congrArg eval.functor.map (roofEntrance_forget M X Y marked))
  have split : T.thenDo includeMap forgetMap = T.id _ :=
    (eval.functor.map_comp _ _).symm.trans ((congrArg eval.functor.map (prepend_forget M X Y)).trans
      (eval.functor.map_id _))
  have slideReads : e = T.thenDo comparison includeMap :=
    (eval.homotopy (roofSlide M X Y marked)).trans (eval.functor.map_comp _ _)
  have other : T.thenDo forgetMap includeMap = T.id _ := by
    apply Inverse.cancel_left entered
    exact (T.assoc e forgetMap includeMap).symm.trans
      ((congrArg (T.thenDo · includeMap) reads).trans (slideReads.symm.trans (T.then_id e).symm))
  have forgetInv : Inverse forgetMap := ⟨includeMap, other, split⟩
  exact (congrArg eval.functor.map (roofEntrance_forget M X Y marked)) ▸ eval.composed entered forgetInv

end SyntacticCwF.Hammock.DistinguishedColumn
