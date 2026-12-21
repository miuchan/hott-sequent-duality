import CubicalSignatureSimplicialCellFibrationExtension
import CubicalSignatureSimplicialHornSequence

namespace NatCubical.Glue.Sections.SignatureSimplicialSequentialFibrationExtension

open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Inverse)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves.Nerve (OrdinalMap)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialFiltrationLifting (Square)
open SignatureSimplicialDependentSections (pullback left right baseChangeKan)
open SignatureSimplicialTrivialExtension (Extension Monic)
open SignatureSimplicialSequence (Chain)
open SignatureSimplicialHornSequence (hornMap_stageAny)
open SignatureSimplicialMappingObject (sample)
open SignatureSimplicialSingleHornExtension (extendAcrossHorn)
open SignatureSimplicialCellFibrationExtension (extendThroughCells)

universe u
noncomputable section

private structure FibrationOver (X : Simplicial.{u}) where
  total : Simplicial.{u}
  projection : Simplicial.Map total X
  kan : SignatureSimplicialHorn.Kan projection

variable (base : Chain.{u})

abbrev ExtendSteps := ∀ k, ∀ {X : Simplicial.{u}} (p : Simplicial.Map X (base.stage k)),
  SignatureSimplicialHorn.Kan p → Extension (base.step k) p

variable (extend : ExtendSteps base) {E : Simplicial.{u}} (p : Simplicial.Map E (base.stage 0))
  (kan : SignatureSimplicialHorn.Kan p)

private def stages : (k : Nat) → FibrationOver (base.stage k)
  | 0 => ⟨E, p, kan⟩
  | k+1 =>
    let old := stages k
    let new := extend k old.projection old.kan
    ⟨new.total, new.projection, new.kan⟩

private def transition (k : Nat) : Extension (base.step k) (stages base extend p kan k).projection :=
  extend k (stages base extend p kan k).projection (stages base extend p kan k).kan

private def totals : Chain.{u} where
  stage k := (stages base extend p kan k).total
  step k := (transition base extend p kan k).into.thenMap (right (base.step k) (stages base extend p kan (k+1)).projection)

private theorem stepReads (k : Nat) :
    ((totals base extend p kan).step k).thenMap (stages base extend p kan (k+1)).projection =
      (stages base extend p kan k).projection.thenMap (base.step k) := by
  let data := transition base extend p kan k
  exact Simplicial.Map.ext fun point => (data.into.apply point).property.symm.trans
    (congrArg (base.step k).apply (congrArg (fun map => map.apply point) data.reads))

private theorem totalsMonic (baseMonic : ∀ k, Monic (base.step k)) (k : Nat) : Monic ((totals base extend p kan).step k) := by
  intro d x y same
  let data := transition base extend p kan k
  have first : (data.into.apply x).val.1 = (data.into.apply y).val.1 := baseMonic k d
    ((data.into.apply x).property.trans ((congrArg data.projection.apply same).trans (data.into.apply y).property.symm))
  have eq := congrArg data.onto.inv.apply (Subtype.ext (Prod.ext first same))
  have read (x : ((totals base extend p kan).stage k).grade d) : data.onto.inv.apply (data.into.apply x) = x :=
    congrArg (fun f => f.apply x) data.onto.forward_inv
  exact (read x).symm.trans (eq.trans (read y))

private def totalCone : (totals base extend p kan).Cocone base.colimit where
  stage k := (stages base extend p kan k).projection.thenMap (base.inclusion k)
  step k := (congrArg (·.thenMap (base.inclusion (k+1))) (stepReads base extend p kan k)).trans
    (congrArg (stages base extend p kan k).projection.thenMap (base.inclusion_step k))

private def overLimit : Simplicial.Map (totals base extend p kan).colimit base.colimit :=
  (totalCone base extend p kan).glue

private theorem representedSimplex (f : Simplicial.Map (SignatureBisimplicialSkeletalAttachment.representable.{u} n) base.colimit) :
    ∃ k, ∃ old : Simplicial.Map (SignatureBisimplicialSkeletalAttachment.representable.{u} n) (base.stage k),
      old.thenMap (base.inclusion k) = f := by
  obtain ⟨k, x, reads⟩ := base.represented (f.apply ⟨OrdinalMap.identity n⟩)
  exact ⟨k, sample x, Simplicial.Map.ext fun a => ((base.inclusion k).natural a.down x).trans
    ((congrArg (base.colimit.restrict a.down) reads).trans (f.natural a.down ⟨OrdinalMap.identity n⟩).symm)⟩

private def limitKan (baseMonic : ∀ k, Monic (base.step k)) : SignatureSimplicialHorn.Kan (overLimit base extend p kan) :=
  fun horn square => by
    let total := totals base extend p kan
    let over := totalCone base extend p kan
    let topExists := hornMap_stageAny total horn square.top
    let bottomExists := representedSimplex base square.bottom
    let a := Classical.choose topExists
    let oldTop := Classical.choose (Classical.choose_spec topExists)
    have oldTopReads := Classical.choose_spec (Classical.choose_spec topExists)
    let b := Classical.choose bottomExists
    let oldBottom := Classical.choose (Classical.choose_spec bottomExists)
    have oldBottomReads := Classical.choose_spec (Classical.choose_spec bottomExists)
    let k := max a b
    let top := oldTop.thenMap (total.advance (Nat.le_max_left a b))
    let bottom := oldBottom.thenMap (base.advance (Nat.le_max_right a b))
    have topReads : top.thenMap (total.inclusion k) = square.top :=
      (congrArg oldTop.thenMap (total.inclusion_advance (Nat.le_max_left a b))).trans oldTopReads
    have bottomReads : bottom.thenMap (base.inclusion k) = square.bottom :=
      (congrArg oldBottom.thenMap (base.inclusion_advance (Nat.le_max_right a b))).trans oldBottomReads
    let pK := (stages base extend p kan k).projection
    have compared : (top.thenMap pK).thenMap (base.inclusion k) =
        ((SignatureSimplicialHorn.inclusion horn).thenMap bottom).thenMap (base.inclusion k) :=
      (congrArg top.thenMap (over.glue_reads k).symm).trans
        ((congrArg (·.thenMap over.glue) topReads).trans
          (square.commutes.trans (congrArg (SignatureSimplicialHorn.inclusion horn).thenMap bottomReads.symm)))
    have same : top.thenMap pK = (SignatureSimplicialHorn.inclusion horn).thenMap bottom :=
      Simplicial.Map.ext fun value => base.inclusion_injective baseMonic k _ (congrArg (fun map => map.apply value) compared)
    let fill := (stages base extend p kan k).kan horn ⟨top, bottom, same⟩
    exact ⟨fill.map.thenMap (total.inclusion k), (congrArg (·.thenMap (total.inclusion k)) fill.readsTop).trans topReads,
      (congrArg fill.map.thenMap (over.glue_reads k)).trans ((congrArg (·.thenMap (base.inclusion k)) fill.readsBottom).trans bottomReads)⟩

private def originalComparison : Simplicial.Map E (pullback (base.inclusion 0) (overLimit base extend p kan)) where
  apply x := ⟨(p.apply x, ((totals base extend p kan).inclusion 0).apply x),
    (congrArg (fun map => map.apply x) ((totalCone base extend p kan).glue_reads 0)).symm⟩
  natural a x := Subtype.ext (Prod.ext (p.natural a x) (((totals base extend p kan).inclusion 0).natural a x))

private theorem finiteRecover {d : Nat} (a : (base.stage 0).grade d) (k : Nat)
    (point : ((totals base extend p kan).stage k).grade d)
    (reads : (base.advance (Nat.zero_le k)).apply a = (stages base extend p kan k).projection.apply point) :
    ∃ original : E.grade d, p.apply original = a ∧ ((totals base extend p kan).advance (Nat.zero_le k)).apply original = point := by
  induction k with
  | zero =>
    have zero := base.advance_refl 0
    rw [zero] at reads
    exact ⟨point, reads.symm, congrArg (fun map => map.apply point) ((totals base extend p kan).advance_refl 0)⟩
  | succ k prior =>
    let total := totals base extend p kan
    let data := transition base extend p kan k
    have compatible : (base.step k).apply ((base.advance (Nat.zero_le k)).apply a) = data.projection.apply point :=
      (congrArg (fun map => map.apply a) (base.advance_step (Nat.zero_le k))).symm.trans reads
    let paired : (pullback (base.step k) data.projection).grade d := ⟨((base.advance (Nat.zero_le k)).apply a, point), compatible⟩
    let earlier := data.onto.inv.apply paired
    have equal : data.into.apply earlier = paired := congrArg (fun map => map.apply paired) data.onto.inv_forward
    have before : (base.advance (Nat.zero_le k)).apply a = (stages base extend p kan k).projection.apply earlier :=
      (congrArg (fun z => z.val.1) equal).symm.trans (congrArg (fun map => map.apply earlier) data.reads)
    obtain ⟨original, fits, names⟩ := prior earlier before
    exact ⟨original, fits,
      (congrArg (fun map => map.apply original) (total.advance_step (Nat.zero_le k))).trans
        ((congrArg (total.step k).apply names).trans (congrArg (fun z => z.val.2) equal))⟩

private theorem original_surjective (baseMonic : ∀ k, Monic (base.step k)) (d : Nat) :
    Function.Surjective ((originalComparison base extend p kan).apply (n := d)) := by
  intro point
  let total := totals base extend p kan
  let over := totalCone base extend p kan
  obtain ⟨k, atStage, shows⟩ := total.represented point.val.2
  have compatible : (base.advance (Nat.zero_le k)).apply point.val.1 = (stages base extend p kan k).projection.apply atStage := by
    apply base.inclusion_injective baseMonic k d
    exact (congrArg (fun map => map.apply point.val.1) (base.inclusion_advance (Nat.zero_le k))).trans
      (point.property.trans ((congrArg (overLimit base extend p kan).apply shows.symm).trans
        (congrArg (fun map => map.apply atStage) (over.glue_reads k))))
  obtain ⟨original, reads, earlier⟩ := finiteRecover base extend p kan point.val.1 k atStage compatible
  refine ⟨original, Subtype.ext (Prod.ext reads ?_)⟩
  exact (congrArg (fun map => map.apply original) (total.inclusion_advance (Nat.zero_le k))).symm.trans
    ((congrArg (total.inclusion k).apply earlier).trans shows)

/-- Strict fibration extension along the initial inclusion into the actual
    sequential colimit of monic stages, given extension across each stage. -/
def extendSequence (baseMonic : ∀ k, Monic (base.step k)) : Extension (base.inclusion 0) p := by
  let f := originalComparison base extend p kan
  let actual := totals base extend p kan
  have injective (d : Nat) : Function.Injective (f.apply (n := d)) := fun _ _ equal =>
    actual.inclusion_injective (totalsMonic base extend p kan baseMonic) 0 d (congrArg (fun y => y.val.2) equal)
  let pick {n} (x : (pullback (base.inclusion 0) (overLimit base extend p kan)).grade n) :=
    Classical.choose (original_surjective base extend p kan baseMonic n x)
  have reads {n} (x : (pullback (base.inclusion 0) (overLimit base extend p kan)).grade n) : f.apply (pick x) = x :=
    Classical.choose_spec (original_surjective base extend p kan baseMonic n x)
  let back : Simplicial.Map (pullback (base.inclusion 0) (overLimit base extend p kan)) E :=
    ⟨pick, fun a x => injective _ ((reads _).trans (((f.natural a (pick x)).trans (congrArg _ (reads x))).symm))⟩
  exact ⟨actual.colimit, overLimit base extend p kan, limitKan base extend p kan baseMonic, f,
    ⟨back, Simplicial.Map.ext fun x => injective _ (reads (f.apply x)), Simplicial.Map.ext reads⟩, rfl⟩

/-- The actual free horn completion of the original base admits a strict
    extension of every original Kan fibration over that base. -/
def extendToHornCompletion (original : Simplicial.Map A B) (p : Simplicial.Map E A) (kan : SignatureSimplicialHorn.Kan p) :
    Extension (SignatureSimplicialHornCompletion.left original) p := by
  let chain := SignatureSimplicialHornCompletion.chain original
  let stage := SignatureSimplicialHornCompletion.stages original
  let liftStage : ExtendSteps chain := fun k {_} transported lifts =>
    extendThroughCells (stage k).hornCells transported (fun ticket =>
      extendAcrossHorn ticket.1.down (right transported ticket.2.top) (baseChangeKan transported ticket.2.top lifts)) lifts
  exact extendSequence chain liftStage p kan (fun k n => (stage k).step_injective n)

end
end NatCubical.Glue.Sections.SignatureSimplicialSequentialFibrationExtension
