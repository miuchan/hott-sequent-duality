import CubicalSignatureSimplicialMonoProduct
import CubicalSignatureSimplicialHornProductReduction

namespace NatCubical.Glue.Sections.SignatureSimplicialRelativeFibreCylinder

open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves.Nerve
  (OrdinalMap constantTime)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialFiltrationLifting (Lifts)
open SignatureSimplicialHornProductReduction (KanTests boundaryProduct)
open SignatureSimplicialReedyComparison (Against)
open SignatureSimplicialMonoProduct (image imageName imageRead imageName_read imageRead_name)
open SignatureSimplicialBoundaryProduct
  (Subobject box boundaryPart innerPart boxPushout intersectionToBoundary intersectionToInner takeBoundary takeInner)
open SignatureBisimplicialSkeletalAttachment (boundary)

universe u
noncomputable section

private def ends := (boundary 1 : Simplicial.{u})

private theorem vertex_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  have bound := i.isLt
  by_cases read : i.val = 0
  · exact .inl (Fin.ext read)
  · exact .inr (Fin.ext (by omega))

private theorem timeSide {n : Nat} (clock : ends.grade n) : ∃ b, clock.val.down = constantTime n b := by
  obtain ⟨missing, absent⟩ := Classical.not_forall.mp clock.property
  rcases vertex_cases missing with zero | one
  · refine ⟨true, SignatureSimplicialOrdinals.ext fun j => ?_⟩
    rcases vertex_cases (clock.val.down.value j) with zero' | one'
    · exact (absent ⟨j, zero'.trans zero.symm⟩).elim
    · exact one'
  · refine ⟨false, SignatureSimplicialOrdinals.ext fun j => ?_⟩
    rcases vertex_cases (clock.val.down.value j) with zero' | one'
    · exact zero'
    · exact (absent ⟨j, one'.trans one.symm⟩).elim

private def side {n : Nat} (clock : ends.grade n) : Bool := Classical.choose (timeSide clock)

private theorem side_read {n : Nat} (clock : ends.grade n) : clock.val.down = constantTime n (side clock) :=
  Classical.choose_spec (timeSide clock)

private theorem side_eq {n : Nat} (clock : ends.grade n) {b : Bool}
    (reads : clock.val.down = constantTime n b) : side clock = b := by
  have equal := congrArg (fun t : OrdinalMap n 1 => (t.value 0).val) ((side_read clock).symm.trans reads)
  cases original : side clock <;> cases b <;> simp [original, constantTime] at equal ⊢

private def endTime {n : Nat} (b : Bool) : ends.grade n :=
  ⟨⟨constantTime n b⟩, by
    intro onto
    obtain ⟨i, impossible⟩ := onto (if b then 0 else 1)
    have read := congrArg Fin.val impossible
    cases b <;> contradiction⟩

variable {X Y E B : Simplicial.{u}} (i : Simplicial.Map X Y)
  (injective : ∀ n, Function.Injective (i.apply (n := n))) (p : Simplicial.Map E B)
  (first next : Simplicial.Map Y E) (base : Simplicial.Homotopy (first.thenMap p) (next.thenMap p))
  (overI : Simplicial.Homotopy (i.thenMap first) (i.thenMap next))
  (reads : ∀ {n} (x : X.grade n) (t : OrdinalMap n 1), p.apply (overI.value x t) = base.value (i.apply x) t)

private def cap : Bool → Simplicial.Map Y E
  | false => first
  | true => next

private def caps : Simplicial.Map (boundaryPart (X := Y) 1) E where
  apply x := (cap first next (side x.1)).apply x.2
  natural a x := by
    change (cap first next (side (ends.restrict a x.1))).apply (Y.restrict a x.2) = _
    rw [side_eq (ends.restrict a x.1) (congrArg a.comp (side_read x.1))]
    exact (cap first next (side x.1)).natural a x.2

private def interior : Simplicial.Map (innerPart 1 (image i)) E where
  apply x := overI.value ((imageRead i injective).apply x.2) x.1.down
  natural a x :=
    (congrArg (fun x' => overI.value x' (a.comp x.1.down)) ((imageRead i injective).natural a x.2)).trans
      (overI.natural a ((imageRead i injective).apply x.2) x.1.down)

private theorem fits :
    (intersectionToBoundary 1 (image i)).thenMap (caps first next) =
      (intersectionToInner 1 (image i)).thenMap (interior i injective first next overI) := by
  apply Simplicial.Map.ext
  intro n x
  let point := (imageRead i injective).apply x.2
  have pointRead : i.apply point = x.2.val := Classical.choose_spec x.2.property
  change (cap first next (side x.1)).apply x.2.val = overI.value point x.1.val.down
  rw [side_read x.1, ← pointRead]
  cases side x.1
  · exact (overI.zero point).symm
  · exact (overI.one point).symm

private def downstairs : Simplicial.Map (SignatureSimplicialBoundaryProduct.total (X := Y) 1) B :=
  ⟨fun x => base.value x.2 x.1.down, fun a x => base.natural a x.2 x.1.down⟩

private def shell := (boxPushout 1 (image i)).glue (caps first next) (interior i injective first next overI)
  (fits i injective first next overI)

include reads in
private theorem shell_over :
    (shell i injective first next overI).thenMap p = (box 1 (image i)).include_.thenMap (downstairs p first next base) := by
  let pushout := boxPushout 1 (image i)
  let inside := interior i injective first next overI
  apply pushout.unique
  · apply Simplicial.Map.ext
    intro n x
    have boundaryRead :=
      congrArg (fun f => p.apply (f.apply x)) (pushout.readsLeft (caps first next) inside (fits i injective first next overI))
    refine boundaryRead.trans ?_
    change p.apply ((cap first next (side x.1)).apply x.2) = base.value x.2 x.1.val.down
    rw [side_read x.1]
    cases side x.1
    · exact (base.zero x.2).symm
    · exact (base.one x.2).symm
  · apply Simplicial.Map.ext
    intro n x
    have interiorRead :=
      congrArg (fun f => p.apply (f.apply x)) (pushout.readsRight (caps first next) inside (fits i injective first next overI))
    let point := (imageRead i injective).apply x.2
    have pointRead : i.apply point = x.2.val := Classical.choose_spec x.2.property
    exact interiorRead.trans ((reads point x.1.down).trans (congrArg (fun y => base.value y x.1.down) pointRead))

/-- An extension of the original homotopy over the whole given
    base cylinder, with both original endpoints held fixed. -/
structure Extension where
  motion : Simplicial.Homotopy first next
  over : ∀ {n} (y : Y.grade n) (t : OrdinalMap n 1), p.apply (motion.value y t) = base.value y t

/-- Lift the original boundary-by-inclusion box against any Kan map
    with the whole base prescribed. -/
def extend (lifting : Against KanTests i) (kan : SignatureSimplicialHorn.Kan p) :
    Extension p first next base := by
  let pushout := boxPushout 1 (image i)
  have imageLifts : Against KanTests (image i).include_ := by
    intro D C test good
    have imageReads : (imageRead i injective).thenMap i = (image i).include_ :=
      Simplicial.Map.ext fun x => Classical.choose_spec x.property
    rw [← imageReads]
    exact Lifts.compose (Lifts.alongInverse (imageRead i injective) (imageName i)
      (imageRead_name i injective) (imageName_read i injective)) (lifting test good)
  let chosen := boundaryProduct SignatureSimplicialHornGridAttachment.basicProducts 1 (image i) imageLifts p ⟨kan⟩
    ⟨shell i injective first next overI, downstairs p first next base, shell_over i injective p first next base overI reads⟩
  have capsRead := (congrArg (takeBoundary 1 (image i)).thenMap chosen.readsTop).trans
    (pushout.readsLeft (caps first next) (interior i injective first next overI) (fits i injective first next overI))
  have onSide {n : Nat} (y : Y.grade n) (s : Bool) :
      chosen.map.apply (⟨constantTime n s⟩, y) = (cap first next s).apply y := by
    have read := congrArg (fun f : Simplicial.Map (boundaryPart (X := Y) 1) E => f.apply (endTime s, y)) capsRead
    exact read.trans (congrArg (fun s' => (cap first next s').apply y) (side_eq (endTime s) rfl))
  exact ⟨⟨fun y t => chosen.map.apply (⟨t⟩, y), fun y => onSide y false, fun y => onSide y true,
    fun a y t => chosen.map.natural a (⟨t⟩, y)⟩,
    fun y t => congrArg (fun f => f.apply (⟨t⟩, y)) chosen.readsBottom⟩

end
end NatCubical.Glue.Sections.SignatureSimplicialRelativeFibreCylinder
