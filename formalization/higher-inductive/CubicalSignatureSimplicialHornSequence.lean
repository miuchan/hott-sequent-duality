import CubicalSignatureSimplicialHornCompletion

namespace NatCubical.Glue.Sections.SignatureSimplicialHornSequence

open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves.Nerve (OrdinalMap)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialHorn (Shape domain inclusion omitVertex omit_hits omit_avoids delete delete_omit faceGenerator)
open SignatureSimplicialSequence (Chain)
open SignatureSimplicialFiltrationLifting (Square)

universe u
noncomputable section

private theorem omitInjective {n : Nat} (face : Fin (n+2)) : Function.Injective (omitVertex face).value := by
  intro i j equal
  have raw := congrArg Fin.val equal
  change (if i.val < face.val then i.val else i.val+1) = (if j.val < face.val then j.val else j.val+1) at raw
  exact Fin.ext (by split at raw <;> split at raw <;> omega)

private theorem cancelOmit {m n : Nat} {a b : OrdinalMap m n} (face : Fin (n+2))
    (same : a.comp (omitVertex face) = b.comp (omitVertex face)) : a = b :=
  SignatureSimplicialOrdinals.ext fun j => omitInjective face (congrArg (fun map => map.value j) same)

private theorem nameFace (horn : Shape) {d : Nat} (x : (domain.{u} horn).grade d)
    (face : Fin (horn.size+2)) (available : face ≠ horn.missing) (avoids : ∀ i, x.val.down.value i ≠ face) :
    (domain horn).restrict (delete x.val.down face avoids) (faceGenerator horn face available) = x :=
  Subtype.ext (congrArg ULift.up (delete_omit x.val.down face avoids))

private structure DoubleFace (horn : Shape) (first next : Fin (horn.size+2)) where
  size : Nat
  left : OrdinalMap size horn.size
  right : OrdinalMap size horn.size
  agrees : left.comp (omitVertex first) = right.comp (omitVertex next)
  factors : ∀ {d : Nat} (a : OrdinalMap d horn.dim) (avoidsFirst : ∀ i, a.value i ≠ first) (avoidsNext : ∀ i, a.value i ≠ next),
    ∃ move : OrdinalMap d size, move.comp left = delete a first avoidsFirst ∧ move.comp right = delete a next avoidsNext

/-- The overlap of two distinct available faces is named once, and every
    simplex common to the faces restricts from that one name. -/
private def pairFace (horn : Shape) {first next : Fin (horn.size+2)}
    (firstHere : first ≠ horn.missing) (nextHere : next ≠ horn.missing) (different : first ≠ next) : DoubleFace horn first next := by
  rcases horn with ⟨size, missing⟩
  cases size with
  | zero =>
    change first ≠ missing at firstHere
    change next ≠ missing at nextHere
    have firstBound : first.val < 2 := first.isLt
    have nextBound : next.val < 2 := next.isLt
    have lower : first.val ≠ missing.val := fun same => firstHere (Fin.ext same)
    have upper : next.val ≠ missing.val := fun same => nextHere (Fin.ext same)
    exact (different (Fin.ext (by omega))).elim
  | succ m =>
    let chosen := omit_hits (n := m+1) different.symm
    let cut := Classical.choose chosen
    have atCut := Classical.choose_spec chosen
    let left := omitVertex (n := m) cut
    let full := left.comp (omitVertex first)
    have avoids {i : Fin (m+1)} : full.value i ≠ next := by
      intro same
      exact omit_avoids cut i (omitInjective first (same.trans atCut.symm))
    let right := delete full next (fun i => avoids (i := i))
    have fullRead : right.comp (omitVertex next) = full := delete_omit full next _
    refine ⟨m, left, right, fullRead.symm, fun a firstAvoid nextAvoid => ?_⟩
    let firstRead := delete a first firstAvoid
    have firstEq := delete_omit a first firstAvoid
    have firstMiss (i : Fin _) : firstRead.value i ≠ cut := by
      intro same
      have reads := congrArg (fun route => route.value i) firstEq
      exact nextAvoid i (reads.symm.trans ((congrArg (omitVertex first).value same).trans atCut))
    let move := delete firstRead cut firstMiss
    have leftReads : move.comp left = firstRead := delete_omit firstRead cut firstMiss
    refine ⟨move, leftReads, cancelOmit next ?_⟩
    change move.comp (right.comp (omitVertex next)) = (delete a next nextAvoid).comp (omitVertex next)
    rw [fullRead, delete_omit]
    change (move.comp left).comp (omitVertex first) = a
    rw [leftReads]
    exact firstEq

private def slots (horn : Shape) := Fin (horn.size+1)

private def actualFace (horn : Shape) (slot : slots horn) := (omitVertex horn.missing).value slot

private theorem present (horn : Shape) (slot : slots horn) : actualFace horn slot ≠ horn.missing :=
  omit_avoids horn.missing slot

private def generator (horn : Shape) (slot : slots horn) : (domain.{u} horn).grade horn.size :=
  faceGenerator horn (actualFace horn slot) (present horn slot)

private def overlap (horn : Shape) {first next : slots horn} (different : first ≠ next) :
    DoubleFace horn (actualFace horn first) (actualFace horn next) :=
  pairFace horn (present horn first) (present horn next) (fun equal => different (omitInjective horn.missing equal))

private theorem overlap_agrees (horn : Shape) {first next : slots horn} (different : first ≠ next) :
    (domain.{u} horn).restrict (overlap horn different).left (generator horn first) =
      (domain horn).restrict (overlap horn different).right (generator horn next) :=
  Subtype.ext (congrArg ULift.up (overlap horn different).agrees)

private theorem commonBound {I : Type} (indices : List I) (P : I → Nat → Prop) (minimum : Nat)
    (grows : ∀ {a b}, a ≤ b → ∀ i, P i a → P i b)
    (each : ∀ i ∈ indices, ∃ k, minimum ≤ k ∧ P i k) :
    ∃ k, minimum ≤ k ∧ ∀ i ∈ indices, P i k := by
  induction indices with
  | nil => exact ⟨minimum, Nat.le_refl _, fun _ impossible => (List.not_mem_nil impossible).elim⟩
  | cons head rest prior =>
    obtain ⟨k, minimumK, atHead⟩ := each head List.mem_cons_self
    obtain ⟨l, _, atRest⟩ := prior (fun i belongs => each i (List.mem_cons_of_mem head belongs))
    refine ⟨max k l, Nat.le_trans minimumK (Nat.le_max_left _ _), ?_⟩
    intro i found
    rcases List.mem_cons.mp found with rfl | inRest
    · exact grows (Nat.le_max_left _ _) _ atHead
    · exact grows (Nat.le_max_right _ _) i (atRest i inRest)

private def allPairs (n : Nat) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap (fun i => (List.finRange n).map (fun j => (i, j)))

private theorem allPairs_mem {n : Nat} (pair : Fin n × Fin n) : pair ∈ allPairs n :=
  List.mem_flatMap.mpr ⟨pair.1, List.mem_finRange _, List.mem_map.mpr ⟨pair.2, List.mem_finRange _, rfl⟩⟩

private theorem avoidsSome (horn : Shape) {d : Nat} (x : (domain.{u} horn).grade d) :
    ∃ slot : slots horn, ∀ i, x.val.down.value i ≠ actualFace horn slot := by
  obtain ⟨face, other, avoids⟩ := x.property
  obtain ⟨slot, named⟩ := omit_hits other
  exact ⟨slot, fun i same => avoids i (same.trans named)⟩

/-- Every horn map into an arbitrary sequential colimit factors at a finite
    stage. Eventual agreement only needs to be imposed on the finitely many
    pairwise face intersections; the transition maps need not be monic. -/
theorem hornMap_stageAny (C : Chain.{u}) (horn : Shape) (incoming : Simplicial.Map (domain horn) C.colimit) :
    ∃ k, ∃ original : Simplicial.Map (domain horn) (C.stage k), original.thenMap (C.inclusion k) = incoming := by
  obtain ⟨k, names, initial⟩ := C.representedFinite (fun _ : slots horn => horn.size)
    (fun slot => incoming.apply (generator horn slot))
  let agreement (pair : slots horn × slots horn) (j : Nat) := ∀ (later : k ≤ j) (different : pair.1 ≠ pair.2),
    let common := overlap horn different
    (C.stage j).restrict common.left ((C.advance later).apply (names pair.1)) =
      (C.stage j).restrict common.right ((C.advance later).apply (names pair.2))
  have growsFrom {j l : Nat} (step : j ≤ l) (pair : slots horn × slots horn)
      (old : k ≤ j ∧ agreement pair j) : k ≤ l ∧ agreement pair l := by
    obtain ⟨given, earlier⟩ := old
    refine ⟨Nat.le_trans given step, ?_⟩
    intro later different common
    have readAdvance : (C.advance given).thenMap (C.advance step) = C.advance later := C.advance_compose given step
    let d := C.advance step
    exact (congrArg (fun f => (C.stage l).restrict common.left (f.apply (names pair.1))) readAdvance).symm.trans
      ((d.natural common.left ((C.advance given).apply (names pair.1))).symm.trans
        ((congrArg d.apply (earlier given different)).trans
          ((d.natural common.right ((C.advance given).apply (names pair.2))).trans
            (congrArg (fun f => (C.stage l).restrict common.right (f.apply (names pair.2))) readAdvance))))
  have each (pair : slots horn × slots horn) : ∃ j, k ≤ j ∧ agreement pair j := by
    by_cases same : pair.1 = pair.2
    · exact ⟨k, Nat.le_refl k, fun _ different => (different same).elim⟩
    · let common := overlap horn same
      let left := (C.stage k).restrict common.left (names pair.1)
      let right := (C.stage k).restrict common.right (names pair.2)
      have nameFace (slot : slots horn) {d} (a : OrdinalMap d horn.size) :
          (C.inclusion k).apply ((C.stage k).restrict a (names slot)) = incoming.apply ((domain horn).restrict a (generator horn slot)) :=
        ((C.inclusion k).natural a (names slot)).trans
          ((congrArg (C.colimit.restrict a) (initial slot)).trans (incoming.natural a (generator horn slot)).symm)
      have equal : (C.inclusion k).apply left = (C.inclusion k).apply right :=
        (nameFace pair.1 common.left).trans ((congrArg incoming.apply (overlap_agrees horn same)).trans
          (nameFace pair.2 common.right).symm)
      obtain ⟨j, upgrade, _, transported⟩ := (C.same_inclusion left right).mp equal
      exact ⟨j, upgrade, fun _ _ => ((C.advance upgrade).natural common.left (names pair.1)).symm.trans
        (transported.trans ((C.advance upgrade).natural common.right (names pair.2)))⟩
  obtain ⟨j, floor, ends⟩ := commonBound (allPairs (horn.size+1)) (fun pair j => k ≤ j ∧ agreement pair j) k
    growsFrom (fun pair _ => let ⟨j, le, reads⟩ := each pair; ⟨j, le, le, reads⟩)
  let advanced := fun slot => (C.advance floor).apply (names slot)
  have advancedRead (slot : slots horn) : (C.inclusion j).apply (advanced slot) = incoming.apply (generator horn slot) :=
    (congrArg (fun map : Simplicial.Map (C.stage k) C.colimit => map.apply (names slot)) (C.inclusion_advance floor)).trans (initial slot)
  let chosen {d : Nat} (x : (domain horn).grade d) := Classical.choose (avoidsSome horn x)
  let avoids {d : Nat} (x : (domain horn).grade d) := Classical.choose_spec (avoidsSome horn x)
  let readAt {d : Nat} (x : (domain horn).grade d) (slot : slots horn) (can : ∀ i, x.val.down.value i ≠ actualFace horn slot) :=
    (C.stage j).restrict (delete x.val.down (actualFace horn slot) can) (advanced slot)
  have independent {d : Nat} (x : (domain horn).grade d) (slot : slots horn) (can : ∀ i, x.val.down.value i ≠ actualFace horn slot) :
      readAt x (chosen x) (avoids x) = readAt x slot can := by
    by_cases same : chosen x = slot
    · have reads : (⟨chosen x, avoids x⟩ : {index : slots horn // ∀ i, x.val.down.value i ≠ actualFace horn index}) =
          ⟨slot, can⟩ := Subtype.ext same
      exact congrArg (fun index => readAt x index.val index.property) reads
    · let common := overlap horn same
      obtain ⟨move, first, next⟩ := common.factors x.val.down (avoids x) can
      have equal := (ends (chosen x, slot) (allPairs_mem _)).2 floor same
      exact (congrArg (fun a => (C.stage j).restrict a (advanced (chosen x))) first.symm).trans
        (((C.stage j).comp move common.left (advanced (chosen x))).symm.trans
          ((congrArg ((C.stage j).restrict move) equal).trans (((C.stage j).comp move common.right (advanced slot)).trans
            (congrArg (fun a => (C.stage j).restrict a (advanced slot)) next))))
  let actual : Simplicial.Map (domain horn) (C.stage j) :=
    ⟨fun x => readAt x (chosen x) (avoids x), fun a x => by
      let before := delete x.val.down (actualFace horn (chosen x)) (avoids x)
      have can (i : _) : ((domain horn).restrict a x).val.down.value i ≠ actualFace horn (chosen x) :=
        avoids x (a.value i)
      have factors : delete ((domain horn).restrict a x).val.down (actualFace horn (chosen x)) can = a.comp before := by
        apply cancelOmit (actualFace horn (chosen x))
        rw [delete_omit]
        change a.comp x.val.down = a.comp (before.comp (omitVertex (actualFace horn (chosen x))))
        rw [delete_omit]
      exact (independent ((domain horn).restrict a x) (chosen x) can).trans
        ((congrArg (fun route => (C.stage j).restrict route (advanced (chosen x))) factors).trans
          ((C.stage j).comp a before (advanced (chosen x))).symm)⟩
  refine ⟨j, actual, Simplicial.Map.ext fun x => ?_⟩
  let dropped := delete x.val.down (actualFace horn (chosen x)) (avoids x)
  exact ((C.inclusion j).natural dropped (advanced (chosen x))).trans
    ((congrArg (C.colimit.restrict dropped) (advancedRead (chosen x))).trans
      ((incoming.natural dropped (generator horn (chosen x))).symm.trans
        (congrArg incoming.apply (nameFace horn x _ (present horn _) (avoids x)))))

/-- An arbitrary sequential colimit of actual Kan fibrations over a fixed
    base is Kan. No injectivity of the transition maps is required. -/
def colimitKan (C : Chain.{u}) {B : Simplicial.{u}} (over : C.Cocone B)
    (structured : ∀ k, SignatureSimplicialHorn.Kan (over.stage k)) : SignatureSimplicialHorn.Kan over.glue := fun horn square => by
  let existsStage := hornMap_stageAny C horn square.top
  let k := Classical.choose existsStage
  let top := Classical.choose (Classical.choose_spec existsStage)
  have reads := Classical.choose_spec (Classical.choose_spec existsStage)
  have compatible : top.thenMap (over.stage k) = (inclusion horn).thenMap square.bottom :=
    (congrArg top.thenMap (over.glue_reads k).symm).trans
      ((congrArg (fun map => map.thenMap over.glue) reads).trans square.commutes)
  let inside := structured k horn ⟨top, square.bottom, compatible⟩
  exact ⟨inside.map.thenMap (C.inclusion k),
    (congrArg (·.thenMap (C.inclusion k)) inside.readsTop).trans reads,
    (congrArg inside.map.thenMap (over.glue_reads k)).trans inside.readsBottom⟩

end
end NatCubical.Glue.Sections.SignatureSimplicialHornSequence
