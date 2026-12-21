import SyntacticCwFHammockDistinguishedCharts
import SyntacticCwFHammockDistinguishedFiltration
import SyntacticCwFHammockLengthCharts
import SyntacticCwFHammockIdentityBoundaryRealization
import CubicalSignatureSimplicialPushoutRealization
import CubicalSignatureSimplicialSequenceRealization

namespace SyntacticCwF.Hammock.DistinguishedColumn.TailFiltration

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Inverse)
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial Realization)
open NatCubical.Glue.Sections.SignatureSimplicialBoundaryProduct (Subobject)
open NatCubical.Glue.Sections.SignatureSimplicialFiltrationLifting (Filtration Pushout)
open NatCubical.Glue.Sections.SignatureSimplicialDoubleMappingCylinder (Span SpanMap Cocone)
open NatCubical.Glue.Sections.SignatureSimplicialPushoutRealization (preservesPushout)
open FixedShapes (wordSigns wordSigns_length)
open LengthFiltration (AlternatingSigns alternatingSigns_read)

universe u v w

variable {C : SortCategory.{u,u}} (M : Marking C) (X Y : C.Obj)

private theorem chartTail_alternating {signs : List Direction} {n : Nat}
    (alternating : AlternatingSigns signs) (point : (chart M X Y signs).grade n) : point.val.2.Alternating :=
  (alternatingSigns_read _).mp (point.property.symm ▸ alternating)

/-- The original fixed-sign chart boundary comprises exactly the words containing
a literal unit in the tail. The protected backward head never participates. -/
def fixedBoundary (signs : List Direction) : Subobject (chart M X Y signs) where
  holds word := word.val.2.HasUnit
  restrict shape word identity := by
    obtain ⟨position, inside⟩ := (IdentitySubsets.unitAt_ofHasUnit _).mp identity
    apply (IdentitySubsets.unitAt_ofHasUnit _).mpr
    have same := rawRestriction_length M X Y shape word.val
    exact ⟨position.cast same.symm, IdentitySubsets.unitAt_map (Column.marking M _)
      (Column.restrictFunctor M shape) (fun _ marked => Column.restrict_marked shape marked) word.val.2 inside⟩

abbrev fixedBoundaryInclusion (signs : List Direction) := (fixedBoundary M X Y signs).include_

def fixedStageIndex (length : Nat) := {signs : List Direction // signs.length = length ∧ AlternatingSigns signs}

abbrev fixedStageCells (k : Nat) : Simplicial.{u} :=
  Simplicial.sum (fun index : ULift.{u} (fixedStageIndex (k+1)) => chart M X Y index.down.val)

abbrev fixedStageBoundaries (k : Nat) : Simplicial.{u} :=
  Simplicial.sum (fun index : ULift.{u} (fixedStageIndex (k+1)) =>
    (fixedBoundary M X Y index.down.val).domain)

def fixedStageBoundaryInclusion (k : Nat) : Simplicial.Map (fixedStageBoundaries M X Y k) (fixedStageCells M X Y k) :=
  Simplicial.sumMap (fun index => fixedBoundaryInclusion M X Y index.down.val)

/-- Forget only the redundant signs when entering the actual successor cells. -/
def fixedCellsToStage (k : Nat) : Simplicial.Map (fixedStageCells M X Y k) (chartFamily M X Y k).cells where
  apply point := ⟨PUnit.unit, ⟨⟨point.2.val,
    (wordSigns_length _).symm.trans ((congrArg List.length point.2.property).trans point.1.down.property.1)⟩,
    chartTail_alternating M X Y point.1.down.property.2 point.2⟩⟩
  natural _ _ := rfl

def fixedBoundariesToStage (k : Nat) :
    Simplicial.Map (fixedStageBoundaries M X Y k) (chartFamily M X Y k).boundaries where
  apply point := ⟨PUnit.unit, ⟨(fixedCellsToStage M X Y k).apply ⟨point.1, point.2.val⟩ |>.2, point.2.property⟩⟩
  natural _ _ := rfl

theorem fixedBoundary_square (k : Nat) :
    (fixedBoundariesToStage M X Y k).thenMap (chartFamily M X Y k).boundaryInclusion =
    (fixedStageBoundaryInclusion M X Y k).thenMap (fixedCellsToStage M X Y k) := rfl

private theorem fixedCells_injective (k n : Nat) :
    Function.Injective ((fixedCellsToStage M X Y k).apply (n := n)) := by
  rintro ⟨⟨⟨first, _⟩⟩, a⟩ ⟨⟨⟨next, _⟩⟩, b⟩ same
  have reads : a.val = b.val := congrArg (fun cell : (chartFamily M X Y k).cells.grade n => cell.2.val.val) same
  have sameSign : first = next := a.property.symm.trans ((congrArg (fun word : Raw M X Y n => wordSigns word.2) reads).trans b.property)
  subst next
  exact congrArg (Sigma.mk _) (Subtype.ext reads)

private theorem fixedCells_surjective (k n : Nat) :
    Function.Surjective ((fixedCellsToStage M X Y k).apply (n := n)) := by
  rintro ⟨⟨⟩, point⟩
  let original : Raw M X Y n := point.val.val
  let index : ULift.{u} (fixedStageIndex (k+1)) :=
    ⟨⟨wordSigns original.2, (wordSigns_length _).trans point.val.property, (alternatingSigns_read _).mpr point.property⟩⟩
  exact ⟨⟨index, ⟨original, rfl⟩⟩, rfl⟩

private theorem fixedStageBoundary_injective (k n : Nat) :
    Function.Injective ((fixedStageBoundaryInclusion M X Y k).apply (n := n)) := by
  rintro ⟨first, a⟩ ⟨next, b⟩ same
  have sameIndex : first = next := (Sigma.mk.inj same).1
  subst next
  have read : a.val = b.val := eq_of_heq (Sigma.mk.inj same).2
  exact congrArg (Sigma.mk first) (Subtype.ext read)

private theorem fixedBoundaries_injective (k n : Nat) :
    Function.Injective ((fixedBoundariesToStage M X Y k).apply (n := n)) := by
  intro first next same
  apply fixedStageBoundary_injective M X Y k n
  apply fixedCells_injective M X Y k n
  exact congrArg ((chartFamily M X Y k).boundaryInclusion.apply) same

private theorem fixedBoundaries_surjective (k n : Nat) :
    Function.Surjective ((fixedBoundariesToStage M X Y k).apply (n := n)) := by
  rintro ⟨⟨⟩, point⟩
  let original : Raw M X Y n := point.val.val.val
  let index : ULift.{u} (fixedStageIndex (k+1)) :=
    ⟨⟨wordSigns original.2, (wordSigns_length _).trans point.val.val.property, (alternatingSigns_read _).mpr point.val.property⟩⟩
  exact ⟨⟨index, ⟨⟨original, rfl⟩, point.property⟩⟩, rfl⟩

private noncomputable def inverseOfDegreewiseBijection {A B : Simplicial.{u}} (compare : Simplicial.Map A B)
    (injective : ∀ n, Function.Injective (compare.apply (n := n)))
    (surjective : ∀ n, Function.Surjective (compare.apply (n := n))) : Inverse (E := Simplicial.category) compare := by
  let recover {n} (word : B.grade n) := Classical.choose (surjective n word)
  have reads {n} (word : B.grade n) : compare.apply (recover word) = word := Classical.choose_spec (surjective n word)
  let inverse : Simplicial.Map B A :=
    ⟨recover, fun shape word => injective _ ((reads _).trans
      ((compare.natural shape (recover word)).trans (congrArg _ (reads word))).symm)⟩
  exact ⟨inverse, Simplicial.Map.ext (fun point => injective _ (reads (compare.apply point))), Simplicial.Map.ext reads⟩

noncomputable def fixedCellsInverse (k : Nat) : Inverse (E := Simplicial.category) (fixedCellsToStage M X Y k) :=
  inverseOfDegreewiseBijection _ (fixedCells_injective M X Y k) (fixedCells_surjective M X Y k)

noncomputable def fixedBoundariesInverse (k : Nat) : Inverse (E := Simplicial.category) (fixedBoundariesToStage M X Y k) :=
  inverseOfDegreewiseBijection _ (fixedBoundaries_injective M X Y k) (fixedBoundaries_surjective M X Y k)

variable {T : SortCategory.{v,w}} (eval : Realization.{u,v,w} T)

noncomputable def realizedStageBoundaryInclusion (k : Nat)
    (each : ∀ index : fixedStageIndex (k+1), Inverse (eval.functor.map (fixedBoundaryInclusion M X Y index.val))) :
    Inverse (eval.functor.map (chartFamily M X Y k).boundaryInclusion) := by
  let boundaries := fixedBoundariesInverse M X Y k
  let cells := fixedCellsInverse M X Y k
  have summed : Inverse (eval.functor.map (fixedStageBoundaryInclusion M X Y k)) :=
    eval.sums _ (fun i => each i.down)
  have read : boundaries.inv.thenMap ((fixedStageBoundaryInclusion M X Y k).thenMap (fixedCellsToStage M X Y k)) =
      (chartFamily M X Y k).boundaryInclusion :=
    (congrArg boundaries.inv.thenMap (fixedBoundary_square M X Y k).symm).trans
      (congrArg (·.thenMap (chartFamily M X Y k).boundaryInclusion) boundaries.inv_forward)
  exact (congrArg eval.functor.map read) ▸ eval.composed
    (eval.strictInverse boundaries.inv _ boundaries.inv_forward boundaries.forward_inv)
    (eval.composed summed (eval.strictInverse _ cells.inv cells.forward_inv cells.inv_forward))

private theorem boundaryInclusion_injective (k n : Nat) :
    Function.Injective ((chartFamily M X Y k).boundaryInclusion.apply (n := n)) := by
  rintro ⟨⟨⟩, a⟩ ⟨⟨⟩, b⟩ same
  exact congrArg (Sigma.mk PUnit.unit) (Subtype.ext (congrArg Sigma.snd same))

/-- Push out the inverted inclusion across the possibly noninjective
attachment map, using monicity only for the literal boundary inclusion. -/
noncomputable def realizedSuccessorInclusion (k : Nat)
    (boundary : Inverse (eval.functor.map (chartFamily M X Y k).boundaryInclusion)) :
    Inverse (eval.functor.map ((lengths M X Y).step k)) := by
  let family := chartFamily M X Y k
  let source : Span.{u} := ⟨family.boundaries, family.boundaries, bounded M X Y k,
    Simplicial.Map.identity _, family.attachingMap⟩
  let target : Span.{u} := ⟨family.boundaries, family.cells, bounded M X Y k,
    family.boundaryInclusion, family.attachingMap⟩
  let compare : SpanMap source target := ⟨Simplicial.Map.identity _, family.boundaryInclusion,
    Simplicial.Map.identity _, rfl, rfl⟩
  let first : Cocone source (bounded M X Y k) := ⟨family.attachingMap, Simplicial.Map.identity _, rfl⟩
  let actual := successorPushout M X Y k
  let next : Cocone target (bounded M X Y (k+1)) :=
    ⟨reduceChart M X Y k, (lengths M X Y).step k, actual.square.symm⟩
  have start : Pushout source.toLeft source.toRight first.left first.right :=
    ⟨rfl, fun _ g _ => g, fun _ _ agrees => agrees.symm, fun _ _ _ => rfl, fun _ _ _ same => same⟩
  have finish : Pushout target.toLeft target.toRight next.left next.right :=
    ⟨actual.square.symm, fun f g agrees => actual.glue g f agrees.symm,
      fun f g agrees => actual.readsRight g f agrees.symm, fun f g agrees => actual.readsLeft g f agrees.symm,
      fun f g left right => actual.unique f g right left⟩
  exact preservesPushout eval compare first next start finish
    (fun _ _ _ same => same) (boundaryInclusion_injective M X Y k)
    (eval.strictInverse (Simplicial.Map.identity _) (Simplicial.Map.identity _) rfl rfl) boundary
    (eval.strictInverse (Simplicial.Map.identity _) (Simplicial.Map.identity _) rfl rfl)
    ((lengths M X Y).step k) actual.square rfl

private theorem alternating_hasBackward {signs : List Direction} (enough : 2 ≤ signs.length)
    (alternating : AlternatingSigns signs) : .backward ∈ signs := by
  cases signs with
  | nil => contradiction
  | cons first tail =>
    cases tail with
    | nil => contradiction
    | cons next rest =>
      cases first with
      | backward => exact List.mem_cons_self
      | forward =>
        cases next with
        | backward => exact List.mem_cons_of_mem _ List.mem_cons_self
        | forward => exact (alternating.1 rfl).elim

/-- Start the exhaustive tail-length sequence at length one, after the only
nonempty alternating stage that need not contain a backward tail arrow. -/
noncomputable def fromBoundedOne : Filtration (space M X Y) where
  contains k {_} point := (lengths M X Y).contains (k+1) point
  restrict _ _ bound := (lengths M X Y).restrict _ _ bound
  grows le := (lengths M X Y).grows (Nat.succ_le_succ le)
  covers point := by
    obtain ⟨k, inside⟩ := (lengths M X Y).covers point
    exact ⟨k, (lengths M X Y).grows (Nat.le_succ k) point inside⟩

private def constantBoundedOne : Filtration (bounded M X Y 1) where
  contains _ {_} _ := True
  restrict _ _ _ := trivial
  grows _ _ _ := trivial
  covers _ := ⟨0, trivial⟩

private noncomputable def includeBoundedOne (k : Nat) : Simplicial.Map (bounded M X Y 1) (bounded M X Y (k+1)) :=
  (lengths M X Y).includeStage (Nat.succ_le_succ (Nat.zero_le k))

private noncomputable def realizedBoundedOneStages
    (each : ∀ signs, AlternatingSigns signs → .backward ∈ signs →
      Inverse (eval.functor.map (fixedBoundaryInclusion M X Y signs))) :
    ∀ k, Inverse (eval.functor.map (includeBoundedOne M X Y k))
  | 0 => eval.strictInverse (includeBoundedOne M X Y 0) (Simplicial.Map.identity _) rfl rfl
  | k+1 => eval.composed (realizedBoundedOneStages each k)
      (realizedSuccessorInclusion M X Y eval (k+1) (realizedStageBoundaryInclusion M X Y eval (k+1) (fun index =>
        each index.val index.property.2 (alternating_hasBackward (index.property.1.symm ▸ Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k)))
          index.property.2))))

/-- Inverting the literal boundaries for the alternating charts containing
a backward tail arrow inverts the actual bounded-one inclusion into B. -/
noncomputable def realizedBoundedOneInclusion
    (each : ∀ signs, AlternatingSigns signs → .backward ∈ signs →
      Inverse (eval.functor.map (fixedBoundaryInclusion M X Y signs))) :
    Inverse (eval.functor.map ((lengths M X Y).toOriginal 1)) := by
  let source := constantBoundedOne M X Y
  let target := fromBoundedOne M X Y
  let whole := (lengths M X Y).toOriginal 1
  have filtered (k : Nat) {n : Nat} (point : (bounded M X Y 1).grade n) (_ : source.contains k point) :
      target.contains k (whole.apply point) := Nat.le_trans point.property (Nat.succ_le_succ (Nat.zero_le k))
  apply source.realizedFilteredInverse target whole filtered eval
  intro k
  let enlarge : Simplicial.Map (bounded M X Y 1) (source.stage k) := ⟨fun point => ⟨point, trivial⟩, fun _ _ => rfl⟩
  exact eval.composed (eval.strictInverse (source.toOriginal k) enlarge rfl rfl)
    (realizedBoundedOneStages M X Y eval each k)

end SyntacticCwF.Hammock.DistinguishedColumn.TailFiltration
