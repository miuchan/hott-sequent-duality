import SyntacticCwFHammockDistinguishedForward
import SyntacticCwFHammockDistinguishedBoundary
import SyntacticCwFHammockDistinguishedFiltration
import CubicalSignatureSimplicialPushoutRealization

namespace SyntacticCwF.Hammock.DistinguishedColumn

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Inverse)
open OperationalHypercovers (Cocycle)
open GuardedCarrierReflection (mapInverse)
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial Realization)
open NatCubical.Glue.Sections.SignatureSimplicialFiltrationLifting (Pushout)
open NatCubical.Glue.Sections.SignatureSimplicialDoubleMappingCylinder (Span SpanMap Cocone)
open NatCubical.Glue.Sections.SignatureSimplicialPushoutRealization (preservesPushout)
open FixedShapes (wordSigns wordSigns_length)
open IdentitySubsets (Fits fits_iff Padding)
open TailFiltration (bounded lengths)

universe u v w

noncomputable section

section Word
variable {D : SortCategory.{u,u}} {K : Marking D} {A B : D.Obj}

private theorem emptyForward (word : Word K A B) (signs : wordSigns word = []) : ForwardOnly word := by
  cases word with
  | nil => trivial
  | cons => contradiction

private theorem backwardShape (word : Word K A B) (signs : wordSigns word = [.backward]) :
    ¬ ForwardOnly word ∧ word.Alternating := by
  cases word with
  | nil => contradiction
  | cons direction arrow tail =>
    change direction :: wordSigns tail = [.backward] at signs
    obtain ⟨rfl, rest⟩ := List.cons.inj signs
    cases tail with
    | nil => exact ⟨fun falseProof => falseProof, trivial, trivial⟩
    | cons => contradiction

private theorem nonforwardSigns (word : Word K A B) (length : word.length ≤ 1) (hasBackward : ¬ ForwardOnly word) :
    wordSigns word = [.backward] := by
  cases word with
  | nil => exact (hasBackward trivial).elim
  | cons direction arrow tail =>
    cases tail with
    | nil =>
      cases direction with
      | forward => exact (hasBackward trivial).elim
      | backward => rfl
    | cons d f rest =>
      change rest.length + 1 + 1 ≤ 1 at length
      omega

private theorem backwardUnitPadding (word : Word K A B) (signs : wordSigns word = [.backward]) (identity : word.HasUnit) :
    ∃ small, Padding [(.backward, true)] small word := by
  apply fits_iff.mp
  cases word with
  | nil => contradiction
  | cons direction arrow tail =>
    change direction :: wordSigns tail = [.backward] at signs
    obtain ⟨rfl, rest⟩ := List.cons.inj signs
    cases tail with
    | nil => exact ⟨rfl, fun _ => identity.resolve_right id, trivial⟩
    | cons => contradiction

private theorem paddedBackwardUnit {small whole : Word K A B} (p : Padding [(.backward, true)] small whole) :
    whole.HasUnit := by
  cases p with
  | unit => exact Or.inl ⟨rfl, HEq.rfl⟩

end Word

variable {C : SortCategory.{u,u}} (M : Marking C) (X Y : C.Obj)

private abbrev backwardChart := chart M X Y [.backward]
private abbrev backwardBoundary := unitBoundary M X Y [.backward]

/-- The forward-only subspace enters the actual length-one stage. -/
def forwardToOne : Simplicial.Map (forwardSpace M X Y).domain (bounded M X Y 1) :=
  ⟨fun point => ⟨point.val, forwardLengthLeOne M X Y point⟩, fun _ _ => rfl⟩

/-- The original one-backward chart enters the same stage by actual tail reduction. -/
def backwardToOne : Simplicial.Map (backwardChart M X Y) (bounded M X Y 1) where
  apply point := ⟨normalForm M X Y point.val, Nat.le_trans (Word.length_reduce_le _)
    (Nat.le_of_eq ((wordSigns_length _).symm.trans (congrArg List.length point.property)))⟩
  natural shape point := Subtype.ext ((normalize M X Y).natural shape point.val)

private theorem backwardBoundaryForward {n : Nat} (point : (backwardBoundary M X Y).domain.grade n) :
    (forwardSpace M X Y).holds ((backwardToOne M X Y).apply point.val).val := by
  obtain ⟨small, p⟩ := backwardUnitPadding point.val.val.2 point.val.property point.property
  change ForwardOnly (Word.reduce point.val.val.2).val
  rw [p.normalization_reads]
  exact forward_reduce small (emptyForward small p.retained_signs)

/-- The literal identity face attaches by deleting that unit while keeping the head. -/
def attachBackwardToForward : Simplicial.Map (backwardBoundary M X Y).domain (forwardSpace M X Y).domain :=
  ⟨fun point => ⟨((backwardToOne M X Y).apply point.val).val, backwardBoundaryForward M X Y point⟩,
    fun shape point => Subtype.ext (congrArg (fun simplex : (bounded M X Y 1).grade _ => simplex.val)
      ((backwardToOne M X Y).natural shape point.val))⟩

/-- Padding the empty tail gives exactly the identity face of the single backward chart. -/
def headPad : Simplicial.Map (chart M X Y []) (backwardBoundary M X Y).domain :=
  ⟨fun point => ⟨(fillBackward M X Y [.backward]).apply point,
    paddedBackwardUnit (fillBackward_reads M X Y [.backward] point)⟩,
    fun shape point => Subtype.ext ((fillBackward M X Y [.backward]).natural shape point)⟩

private theorem headPad_injective (n : Nat) : Function.Injective ((headPad M X Y).apply (n := n)) := by
  rintro ⟨⟨first, left⟩, leftSigns⟩ ⟨⟨next, right⟩, rightSigns⟩ equality
  have heads := congrArg (fun x : (backwardBoundary M X Y).domain.grade n => x.val.val.1) equality
  change first = next at heads
  cases heads
  let a : (chart M X Y []).grade n := ⟨⟨first, left⟩, leftSigns⟩
  let b : (chart M X Y []).grade n := ⟨⟨first, right⟩, rightSigns⟩
  have tails := eq_of_heq (Sigma.mk.inj (congrArg (fun x => x.val.val) equality)).2
  have read := fillBackward_reads M X Y [.backward] b
  change ((fillBackward M X Y [.backward]).apply a).val.2 = ((fillBackward M X Y [.backward]).apply b).val.2 at tails
  exact Subtype.ext (congrArg (Sigma.mk first) ((fillBackward_reads M X Y [.backward] a).unique_small (tails.symm ▸ read)))

private theorem headPad_surjective (n : Nat) : Function.Surjective ((headPad M X Y).apply (n := n)) := by
  intro point
  obtain ⟨small, padding⟩ := backwardUnitPadding point.val.val.2 point.val.property point.property
  let before : (chart M X Y []).grade n := ⟨⟨point.val.val.1, small⟩, padding.retained_signs⟩
  exact ⟨before, Subtype.ext (Subtype.ext (congrArg (Sigma.mk point.val.val.1)
    ((fillBackward_reads M X Y [.backward] before).unique_whole padding)))⟩

/-- The attaching identity face is strictly the original head-only chart. -/
def headPadInverse : Inverse (E := Simplicial.category) (headPad M X Y) := by
  let f := headPad M X Y
  let recover {n} (point : (backwardBoundary M X Y).domain.grade n) := Classical.choose (headPad_surjective M X Y n point)
  have reads {n} (point : (backwardBoundary M X Y).domain.grade n) : f.apply (recover point) = point :=
    Classical.choose_spec (headPad_surjective M X Y n point)
  let back : Simplicial.Map (backwardBoundary M X Y).domain (chart M X Y []) :=
    ⟨recover, fun shape point => headPad_injective M X Y _
      ((reads _).trans (((f.natural shape (recover point)).trans (congrArg _ (reads point))).symm))⟩
  exact ⟨back, Simplicial.Map.ext fun point => headPad_injective M X Y _ (reads (f.apply point)), Simplicial.Map.ext reads⟩

/-- Attaching the padded head literally normalizes its original empty tail. -/
theorem headPad_attaches : (headPad M X Y).thenMap (attachBackwardToForward M X Y) =
    (⟨fun point => ⟨normalForm M X Y point.val, forward_reduce point.val.2 (emptyForward point.val.2 point.property)⟩,
      fun shape point => Subtype.ext ((normalize M X Y).natural shape point.val)⟩ :
      Simplicial.Map (chart M X Y []) (forwardSpace M X Y).domain) :=
  Simplicial.Map.ext fun point => Subtype.ext (congrArg (Sigma.mk point.val.1)
    (fillBackward_reads M X Y [.backward] point).normalization_reads)

section Glue

variable {Z : Simplicial.{u}} (forward : Simplicial.Map (forwardSpace M X Y).domain Z) (backward : Simplicial.Map (backwardChart M X Y) Z)
  (agrees : (attachBackwardToForward M X Y).thenMap forward = (backwardBoundary M X Y).include_.thenMap backward)

private def readBackward {n : Nat} (point : (bounded M X Y 1).grade n)
    (nonforward : ¬ (forwardSpace M X Y).holds point.val) : (backwardChart M X Y).grade n :=
  ⟨toRaw M X Y point.val, nonforwardSigns point.val.2.val point.property nonforward⟩

private theorem backward_read {n : Nat} (point : (bounded M X Y 1).grade n)
    (nonforward : ¬ (forwardSpace M X Y).holds point.val) : (backwardToOne M X Y).apply (readBackward M X Y point nonforward) = point :=
  Subtype.ext (congrArg (Sigma.mk point.val.1) (Word.reduce_reduced point.val.2))

private theorem reducedBackward_raw {n : Nat} (point : (backwardChart M X Y).grade n) (outside : ¬ point.val.2.HasUnit) :
    toRaw M X Y ((backwardToOne M X Y).apply point).val = point.val :=
  congrArg (Sigma.mk point.val.1) (congrArg Subtype.val
    (Word.reduce_reduced ⟨point.val.2, (Word.isReduced_iff _).mpr ⟨(backwardShape point.val.2 point.property).2, outside⟩⟩))

private def firstRead {n : Nat} (point : (bounded M X Y 1).grade n) : Z.grade n := by
  classical
  exact if onForward : (forwardSpace M X Y).holds point.val then forward.apply ⟨point.val, onForward⟩
    else backward.apply (readBackward M X Y point onForward)

private theorem firstRead_forward {n : Nat} (point : (forwardSpace M X Y).domain.grade n) :
    firstRead M X Y forward backward ((forwardToOne M X Y).apply point) = forward.apply point := by
  have inside : (forwardSpace M X Y).holds ((forwardToOne M X Y).apply point).val := point.property
  simp only [firstRead, dite_eq_left inside]
  rfl

include agrees in
private theorem firstRead_backward {n : Nat} (point : (backwardChart M X Y).grade n) :
    firstRead M X Y forward backward ((backwardToOne M X Y).apply point) = backward.apply point := by
  by_cases unit : point.val.2.HasUnit
  · let boundary : (backwardBoundary M X Y).domain.grade n := ⟨point, unit⟩
    have reads : (backwardToOne M X Y).apply point =
        (forwardToOne M X Y).apply ((attachBackwardToForward M X Y).apply boundary) := rfl
    rw [reads, firstRead_forward]
    exact congrArg (fun map : Simplicial.Map (backwardBoundary M X Y).domain Z => map.apply boundary) agrees
  · have raw := reducedBackward_raw M X Y point unit
    have outside : ¬ (forwardSpace M X Y).holds ((backwardToOne M X Y).apply point).val := by
      intro has
      let proves (word : Raw M X Y n) := ForwardOnly word.2
      exact (backwardShape point.val.2 point.property).1 ((congrArg proves raw).mp has)
    simp only [firstRead, dite_eq_right outside]
    exact congrArg backward.apply (Subtype.ext raw)

private def firstGlue : Simplicial.Map (bounded M X Y 1) Z where
  apply := firstRead M X Y forward backward
  natural shape point := by
    by_cases onForward : (forwardSpace M X Y).holds point.val
    · let old : (forwardSpace M X Y).domain.grade _ := ⟨point.val, onForward⟩
      change firstRead M X Y forward backward ((forwardToOne M X Y).apply ((forwardSpace M X Y).domain.restrict shape old)) =
        Z.restrict shape (firstRead M X Y forward backward ((forwardToOne M X Y).apply old))
      rw [firstRead_forward, firstRead_forward]
      exact forward.natural shape old
    · let old := readBackward M X Y point onForward
      rw [← backward_read M X Y point onForward, ← (backwardToOne M X Y).natural shape old]
      rw [firstRead_backward M X Y forward backward agrees, firstRead_backward M X Y forward backward agrees]
      exact backward.natural shape old

end Glue

/-- The actual first stage is the forward-only space with the single
    backward chart attached along its literal identity face. -/
def firstStagePushout : Pushout (attachBackwardToForward M X Y) (backwardBoundary M X Y).include_
    (forwardToOne M X Y) (backwardToOne M X Y) where
  square := rfl
  glue := firstGlue M X Y
  readsLeft f g _ := Simplicial.Map.ext (firstRead_forward M X Y f g)
  readsRight f g agreed := Simplicial.Map.ext (firstRead_backward M X Y f g agreed)
  unique first next forward backward := by
    apply Simplicial.Map.ext
    intro n point
    by_cases onForward : (forwardSpace M X Y).holds point.val
    · exact congrArg (fun map : Simplicial.Map (forwardSpace M X Y).domain _ => map.apply (n := n) ⟨point.val, onForward⟩) forward
    · rw [← backward_read M X Y point onForward]
      exact congrArg (fun map : Simplicial.Map (backwardChart M X Y) _ => map.apply (readBackward M X Y point onForward)) backward

theorem forwardToOne_includes :
    (forwardToOne M X Y).thenMap ((lengths M X Y).toOriginal 1) = (forwardSpace M X Y).include_ := rfl

variable {E : SortCategory.{v,w}} (eval : Realization.{u,v,w} E)

/-- Inverting the original backward identity-face inclusion inverts the
    forward-only inclusion into the actual length-one stage. -/
def forwardToOneInverse (boundary : Inverse (eval.functor.map (backwardBoundary M X Y).include_)) :
    Inverse (eval.functor.map (forwardToOne M X Y)) := by
  let attach := attachBackwardToForward M X Y
  let inclusion := (backwardBoundary M X Y).include_
  let A := (backwardBoundary M X Y).domain
  let B := (forwardSpace M X Y).domain
  let first : Span := ⟨A, A, B, Simplicial.Map.identity A, attach⟩
  let next : Span := ⟨A, backwardChart M X Y, B, inclusion, attach⟩
  let fromOld : Cocone first B := ⟨attach, Simplicial.Map.identity B, rfl⟩
  let intoStage : Cocone next (bounded M X Y 1) := ⟨backwardToOne M X Y, forwardToOne M X Y, rfl⟩
  let firstPushout : Pushout first.toLeft first.toRight fromOld.left fromOld.right :=
    ⟨rfl, fun _ g _ => g, fun _ _ reads => reads.symm, fun _ _ _ => rfl, fun _ _ _ reads => reads⟩
  let actual := firstStagePushout M X Y
  let swapped : Pushout next.toLeft next.toRight intoStage.left intoStage.right :=
    ⟨actual.square.symm, fun f g reads => actual.glue g f reads.symm,
      fun f g reads => actual.readsRight g f reads.symm, fun f g reads => actual.readsLeft g f reads.symm,
      fun f g left right => actual.unique f g right left⟩
  let mapOfSpans : SpanMap first next := ⟨Simplicial.Map.identity A, inclusion, Simplicial.Map.identity B, rfl, rfl⟩
  exact preservesPushout eval mapOfSpans fromOld intoStage firstPushout swapped (fun _ _ _ same => same)
    (fun _ _ _ same => Subtype.ext same) (eval.strictInverse (Simplicial.Map.identity A) (Simplicial.Map.identity A) rfl rfl)
    boundary (eval.strictInverse (Simplicial.Map.identity B) (Simplicial.Map.identity B) rfl rfl) (forwardToOne M X Y) rfl rfl

variable (marked : ∀ {a b : Cocycle (D := C) M.weak X Y}, (move : Cocycle.Refinement M.weak a b) → M.weak move.value)

/-- The strict roof entrance factors through this first stage. After the
    remaining stage inclusions are inverted, the original entrance is inverted. -/
def roofEntranceInverseOfFirstStage (boundary : Inverse (eval.functor.map (backwardBoundary M X Y).include_))
    (later : Inverse (eval.functor.map ((lengths M X Y).toOriginal 1))) :
    Inverse (eval.functor.map (roofEntrance M X Y marked)) :=
  (congrArg eval.functor.map (roofIntoForward_includes M X Y marked)) ▸
    eval.composed (mapInverse eval.functor (roofIntoForwardInverse M X Y marked))
      (eval.composed (forwardToOneInverse M X Y eval boundary) later)

end
end SyntacticCwF.Hammock.DistinguishedColumn
