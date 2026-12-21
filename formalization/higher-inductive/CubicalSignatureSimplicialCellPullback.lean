import CubicalSignatureSimplicialFibreFromBaseVertex
import CubicalSignatureSimplicialPushoutRealization

namespace NatCubical.Glue.Sections.SignatureSimplicialCellPullback

open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Inverse)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialBoundaryProduct (Subobject)
open SignatureSimplicialDependentSections (pullback pullMap)
open SignatureSimplicialCellAttachment (Family)
open SignatureSimplicialFibrantReduction (nativeRealization)
open SignatureSimplicialFiltrationLifting (Pushout)
open SignatureSimplicialDoubleMappingCylinder (Span SpanMap Cocone)
open SignatureSimplicialPushoutRealization (preservesPushout)

universe u
noncomputable section

variable {X Y A : Simplicial.{u}} {I : Type u}
  (q : Simplicial.Map X Y) (cells : Family A I) (old : Simplicial.Map A Y)
  (new : Simplicial.Map cells.cells Y) (agrees : cells.attachingMap.thenMap old = cells.boundaryInclusion.thenMap new)

private def coveringCell (i : I) : Simplicial.Map (cells.cell i) Y where
  apply x := new.apply ⟨i, x⟩
  natural a x := new.natural a ⟨i, x⟩

private def pulledBoundary (i : I) : Subobject (pullback q (coveringCell cells new i)) where
  holds p := (cells.boundary i).holds p.val.2
  restrict a p within := (cells.boundary i).restrict a p.val.2 within

include agrees in
private theorem boundaryCover {i : I} {d : Nat} (p : (cells.boundary i).domain.grade d) :
    old.apply ((cells.attach i).apply p) = (coveringCell cells new i).apply p.val :=
  congrArg (fun map : Simplicial.Map cells.boundaries Y => map.apply ⟨i, p⟩) agrees

/-- Attach all actual pullback cells along their actual pulled
    boundary and original attaching map. -/
def pulledFamily : Family (pullback q old) I where
  cell i := pullback q (coveringCell cells new i)
  boundary i := pulledBoundary q cells new i
  attach i :=
    ⟨fun x => ⟨(x.val.val.1, (cells.attach i).apply ⟨x.val.val.2, x.property⟩),
      x.val.property.trans (boundaryCover cells old new agrees ⟨x.val.val.2, x.property⟩).symm⟩,
      fun a x => Subtype.ext (Prod.ext rfl ((cells.attach i).natural a ⟨x.val.val.2, x.property⟩))⟩

private abbrev target := pullback q (cells.glue old new agrees)

private def oldName : Simplicial.Map (pullback q old) (target q cells old new agrees) :=
  pullMap q cells.oldInclusion rfl

private def cellName : Simplicial.Map (pulledFamily q cells old new agrees).cells (target q cells old new agrees) where
  apply point := ⟨(point.2.val.1, cells.put point.1 point.2.val.2),
    point.2.property.trans (cells.read_put old new agrees point.1 point.2.val.2).symm⟩
  natural a x := Subtype.ext (Prod.ext rfl ((cells.put_restrict a x.1 x.2.val.2).symm))

private theorem boundaryNames :
    (pulledFamily q cells old new agrees).attachingMap.thenMap (oldName q cells old new agrees) =
      (pulledFamily q cells old new agrees).boundaryInclusion.thenMap (cellName q cells old new agrees) :=
  Simplicial.Map.ext fun x => Subtype.ext (Prod.ext rfl (cells.put_inside x.1 x.2.val.val.2 x.2.property).symm)

/-- The canonical comparison from the actual pulled attachment into
    the strict pullback of the original pushout. -/
def comparison : Simplicial.Map (pulledFamily q cells old new agrees).attachment (target q cells old new agrees) :=
  (pulledFamily q cells old new agrees).glue (oldName q cells old new agrees) (cellName q cells old new agrees)
    (boundaryNames q cells old new agrees)

private def cellCoordinates {d : Nat} (x : (target q cells old new agrees).grade d)
    (fresh : cells.NewSimplex d) (same : x.val.2 = .inr fresh) :
    (pullback q (coveringCell cells new fresh.index)).grade d :=
  ⟨(x.val.1, fresh.value), x.property.trans (congrArg (cells.glue old new agrees).apply same)⟩

private def recover {d : Nat} (x : (target q cells old new agrees).grade d) :
    (pulledFamily q cells old new agrees).attachment.grade d :=
  match same : x.val.2 with
  | .inl a => .inl ⟨(x.val.1, a), x.property.trans (congrArg (cells.glue old new agrees).apply same)⟩
  | .inr fresh => .inr ⟨fresh.index, cellCoordinates q cells old new agrees x fresh same, fresh.outside⟩

private theorem compare_recover {d : Nat} (x : (target q cells old new agrees).grade d) :
    (comparison q cells old new agrees).apply (recover q cells old new agrees x) = x := by
  unfold recover
  split
  · next a same => exact Subtype.ext (Prod.ext rfl same.symm)
  · next fresh same =>
    apply Subtype.ext
    refine Prod.ext rfl ?_
    exact (cells.put_outside fresh.index fresh.value fresh.outside).trans same.symm

private theorem newSimplexExt {d : Nat}
    {p r : (pulledFamily q cells old new agrees).NewSimplex d}
    (index : p.index = r.index) (same : HEq p.value r.value) : p = r := by
  cases p
  cases r
  cases index
  cases eq_of_heq same
  rfl

private theorem recover_compare {d : Nat} (x : (pulledFamily q cells old new agrees).attachment.grade d) :
    recover q cells old new agrees ((comparison q cells old new agrees).apply x) = x := by
  cases x with
  | inl old => rfl
  | inr newCell =>
    let mapped := (comparison q cells old new agrees).apply (.inr newCell)
    have named : mapped.val.2 = .inr ⟨newCell.index, newCell.value.val.2, newCell.outside⟩ :=
      cells.put_outside newCell.index newCell.value.val.2 newCell.outside
    change recover q cells old new agrees mapped = _
    unfold recover
    split
    · next a contrary => cases named.symm.trans contrary
    · next fresh same =>
      have data := Sum.inr.inj (same.symm.trans named)
      cases data
      exact congrArg Sum.inr (newSimplexExt q cells old new agrees rfl
        (heq_of_eq (Subtype.ext (Prod.ext rfl rfl))))

/-- Strict pullback preserves this actual arbitrary indexed cell
    attachment, including a noninjective original attaching map. -/
def comparisonInverse : Inverse (E := Simplicial.category) (comparison q cells old new agrees) := by
  let cmp := comparison q cells old new agrees
  have injective (d : Nat) : Function.Injective (cmp.apply (n := d)) := by
    intro a b same
    exact (recover_compare q cells old new agrees a).symm.trans
      ((congrArg (recover q cells old new agrees) same).trans (recover_compare q cells old new agrees b))
  let back : Simplicial.Map (target q cells old new agrees) (pulledFamily q cells old new agrees).attachment :=
    ⟨recover q cells old new agrees, fun shape x => injective _
      ((compare_recover q cells old new agrees _).trans
        (((cmp.natural shape (recover q cells old new agrees x)).trans
          (congrArg _ (compare_recover q cells old new agrees x))).symm))⟩
  exact ⟨back, Simplicial.Map.ext (recover_compare q cells old new agrees), Simplicial.Map.ext (compare_recover q cells old new agrees)⟩

private def inverseImageMap (i : I) : Simplicial.Map
    (pullback q ((cells.boundary i).include_.thenMap (coveringCell cells new i)))
    (pullback q (coveringCell cells new i)) :=
  pullMap q (cells.boundary i).include_ rfl

private def boundaryChart (i : I) : Simplicial.Map
    (pullback q ((cells.boundary i).include_.thenMap (coveringCell cells new i))) (pulledBoundary q cells new i).domain :=
  ⟨fun x => ⟨⟨(x.val.1, x.val.2.val), x.property⟩, x.val.2.property⟩, fun _ _ => rfl⟩

private def boundaryChartBack (i : I) : Simplicial.Map (pulledBoundary q cells new i).domain
    (pullback q ((cells.boundary i).include_.thenMap (coveringCell cells new i))) :=
  ⟨fun x => ⟨(x.val.val.1, ⟨x.val.val.2, x.property⟩), x.val.property⟩, fun _ _ => rfl⟩

private def boundaryInverted
    (cellInv : ∀ i, Inverse (nativeRealization.functor.map (inverseImageMap q cells new i))) (i : I) :
    Inverse (nativeRealization.functor.map ((pulledBoundary q cells new i).include_)) := by
  have reads : (boundaryChartBack q cells new i).thenMap (inverseImageMap q cells new i) =
      (pulledBoundary q cells new i).include_ := rfl
  exact reads ▸ nativeRealization.composed
    (nativeRealization.strictInverse _ (boundaryChart q cells new i) rfl rfl) (cellInv i)

set_option maxHeartbeats 1200000 in
/-- An attachment is inverted when the actual pulled boundary
    inclusions of all its cells are inverted. -/
def realizedOldInclusion (family : Family A I)
    (inverted : ∀ i, Inverse (nativeRealization.functor.map ((family.boundary i).include_))) :
    Inverse (nativeRealization.functor.map family.oldInclusion) := by
  let eval := nativeRealization
  let first : Span := ⟨family.boundaries, family.boundaries, A, Simplicial.Map.identity _, family.attachingMap⟩
  let next : Span := ⟨family.boundaries, family.cells, A, family.boundaryInclusion, family.attachingMap⟩
  let firstOut : Cocone first A := ⟨family.attachingMap, Simplicial.Map.identity _, rfl⟩
  let nextOut : Cocone next family.attachment := ⟨family.cellInclusion, family.oldInclusion, family.pushout.square.symm⟩
  let map : SpanMap first next := ⟨Simplicial.Map.identity _, family.boundaryInclusion, Simplicial.Map.identity _, rfl, rfl⟩
  have trivial : Pushout first.toLeft first.toRight firstOut.left firstOut.right :=
    ⟨rfl, fun _ g _ => g, fun _ _ same => same.symm, fun _ _ _ => rfl, fun _ _ _ right => right⟩
  have actual : Pushout next.toLeft next.toRight nextOut.left nextOut.right :=
    { square := family.pushout.square.symm
      glue := fun f g same => family.pushout.glue g f same.symm
      readsLeft := fun f g same => family.pushout.readsRight g f same.symm
      readsRight := fun f g same => family.pushout.readsLeft g f same.symm
      unique := fun f g left right => family.pushout.unique f g right left }
  have mono : ∀ d, Function.Injective (family.boundaryInclusion.apply (n := d)) := by
    intro d x y same
    obtain ⟨i, x⟩ := x
    obtain ⟨j, y⟩ := y
    have equal : i = j := congrArg Sigma.fst same
    subst j
    exact congrArg (Sigma.mk i) (Subtype.ext (eq_of_heq (Sigma.mk.inj same).2))
  have identity (K : Simplicial.{u}) :
      Inverse (eval.functor.map (Simplicial.Map.identity K)) :=
    eval.strictInverse _ (Simplicial.Map.identity K) rfl rfl
  have cells : Inverse (eval.functor.map family.boundaryInclusion) :=
    eval.sums (fun i => (family.boundary i).include_) inverted
  have firstRead : firstOut.left.thenMap family.oldInclusion = map.left.thenMap nextOut.left := family.pushout.square
  have nextRead : firstOut.right.thenMap family.oldInclusion = map.right.thenMap nextOut.right := rfl
  exact preservesPushout eval map firstOut nextOut trivial actual (fun _ _ _ x => x) mono
    (identity family.boundaries) cells (identity A) family.oldInclusion firstRead nextRead

/-- If every boundary inclusion in the actual cells remains inverted
    under pullback, the entire original attachment step does too. -/
def realizedPullStep
    (cellInv : ∀ i, Inverse (nativeRealization.functor.map (inverseImageMap q cells new i))) :
    Inverse (nativeRealization.functor.map (pullMap q cells.oldInclusion (g := old) (h := cells.glue old new agrees) rfl)) := by
  let family := pulledFamily q cells old new agrees
  let chart := comparisonInverse q cells old new agrees
  have cellsInv : ∀ i, Inverse (nativeRealization.functor.map ((family.boundary i).include_)) :=
    boundaryInverted q cells new cellInv
  have same : family.oldInclusion.thenMap (comparison q cells old new agrees) = pullMap q cells.oldInclusion (h := cells.glue old new agrees) rfl := rfl
  exact same ▸ nativeRealization.composed (realizedOldInclusion family cellsInv)
    (nativeRealization.strictInverse _ chart.inv chart.forward_inv chart.inv_forward)

end
end NatCubical.Glue.Sections.SignatureSimplicialCellPullback
