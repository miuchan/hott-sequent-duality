import SyntacticCwFHammockDistinguishedRoofs
import CubicalSignatureSimplicialBoundaryProduct

namespace SyntacticCwF.Hammock.DistinguishedColumn

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers (Cocycle)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor Inverse)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)
open NatCubical.Glue.Sections.SignatureSimplicialBoundaryProduct (Subobject)

universe u

noncomputable section

section Tail

variable {C : SortCategory.{u,u}} {M : Marking C}

/-- A tail with no backward columns, allowing the empty tail. -/
def ForwardOnly : {A B : C.Obj} → Word M A B → Prop
  | _, _, .nil _ => True
  | _, _, .cons .forward _ tail => ForwardOnly tail
  | _, _, .cons .backward _ _ => False

private theorem forward_map {D : SortCategory.{u,u}} (N : Marking D) (F : Functor C D)
    (keeps : ∀ {A B} (arrow : C.Hom A B), M.weak arrow → N.weak (F.map arrow))
    {A B : C.Obj} {word : Word M A B} (forward : ForwardOnly word) : ForwardOnly (word.map N F keeps) := by
  induction word with
  | nil => trivial
  | cons direction arrow tail prior =>
    cases direction with
    | forward => exact prior forward
    | backward => exact forward

private theorem forward_step {A B : C.Obj} {first next : Word M A B} (step : Word.Step first next)
    (forward : ForwardOnly first) : ForwardOnly next := by
  induction step with
  | drop direction tail =>
    cases direction with
    | forward => exact forward
    | backward => exact False.elim forward
  | @fuse _ _ _ _ direction _ _ _ => cases direction <;> exact forward
  | @inside _ _ _ direction _ _ _ _ prior =>
    cases direction with
    | forward => exact prior forward
    | backward => exact forward

private theorem forward_steps {A B : C.Obj} {first next : Word M A B} (steps : Word.Steps first next)
    (forward : ForwardOnly first) : ForwardOnly next := by
  induction steps with
  | refl _ => exact forward
  | more step _ prior => exact prior (forward_step step forward)

/-- Identity deletion and forward composition leave a forward-only tail forward-only. -/
theorem forward_reduce {A B : C.Obj} (word : Word M A B) (forward : ForwardOnly word) :
    ForwardOnly (Word.reduce word).val := forward_steps (Word.toReduced word) forward

/-- Read the strict composite of a forward tail, using the identity for an empty tail. -/
def forwardComposite : {A B : C.Obj} → (tail : Word M A B) → ForwardOnly tail → C.Hom A B
  | _, _, .nil A, _ => C.id A
  | _, _, .cons .forward first next, forward => C.thenDo first (forwardComposite next forward)
  | _, _, .cons .backward _ _, forward => False.elim forward

/-- Expand a single forward arrow as an original word. -/
def singleForward {A B : C.Obj} (arrow : C.Hom A B) : Word M A B := .cons .forward arrow (.nil B)

private theorem composite_step {A B : C.Obj} {first next : Word M A B} (step : Word.Step first next)
    (forward : ForwardOnly first) (after : ForwardOnly next) :
    forwardComposite first forward = forwardComposite next after := by
  induction step with
  | drop direction tail =>
    cases direction with
    | forward => exact C.id_then (forwardComposite tail after)
    | backward => exact False.elim forward
  | @fuse _ _ _ _ direction first next tail =>
    cases direction with
    | forward => exact (C.assoc first next (forwardComposite tail after)).symm
    | backward => exact False.elim forward
  | @inside _ _ _ direction edge _ _ _ prior =>
    cases direction with
    | forward => exact congrArg (C.thenDo edge) (prior forward after)
    | backward => exact False.elim forward

private theorem composite_steps {A B : C.Obj} {first next : Word M A B} (steps : Word.Steps first next)
    (forward : ForwardOnly first) (after : ForwardOnly next) :
    forwardComposite first forward = forwardComposite next after := by
  induction steps with
  | refl _ => rfl
  | more step _ prior =>
    let middle := forward_step step forward
    exact (composite_step step forward middle).trans (prior middle after)

/-- The right leg read from the normalized tail is the original composite. -/
theorem composite_reduce {A B : C.Obj} (word : Word M A B) (forward : ForwardOnly word) :
    forwardComposite (Word.reduce word).val (forward_reduce word forward) = forwardComposite word forward :=
  (composite_steps (Word.toReduced word) forward (forward_reduce word forward)).symm

private theorem composite_single {A B : C.Obj} (arrow : C.Hom A B) :
    forwardComposite (singleForward (M := M) arrow) True.intro = arrow := C.then_id arrow

/-- A normalized forward-only tail is recovered by putting its single
    composite in the original tail and reducing, even for an empty tail. -/
theorem reinsert_forward {A B : C.Obj} (tail : Word.Reduced (M := M) A B) (forward : ForwardOnly tail.val) :
    Word.reduce (singleForward (forwardComposite tail.val forward)) = tail := by
  obtain ⟨word, normal⟩ := tail
  cases word with
  | nil =>
    exact (Word.reduce_eq_of_steps (.single (.drop .forward _))).trans (Word.reduce_reduced ⟨_, normal⟩)
  | cons direction arrow tail =>
    cases direction with
    | backward => exact False.elim forward
    | forward =>
      cases tail with
      | nil =>
        exact (congrArg (fun leg => Word.reduce (singleForward leg)) (C.then_id arrow)).trans
          (Word.reduce_reduced ⟨_, normal⟩)
      | cons direction next rest =>
        cases direction with
        | forward => exact (normal _ (.fuse arrow next rest)).elim
        | backward => exact False.elim forward

end Tail

variable {C : SortCategory.{u,u}} (M : Marking C) (X Y : C.Obj)

/-- The actual `BA` subobject of the distinguished-column model consists
    of the preserved backward head followed by a reduced forward-only tail. -/
def forwardSpace : Subobject (space M X Y) where
  holds word := ForwardOnly word.2.val
  restrict shape word forward := forward_reduce (keepHead M shape word.2.val)
    (forward_map (Column.marking M _) (Column.restrictFunctor M shape) (fun _ good => Column.restrict_marked shape good) forward)

/-- Forward-only normalized tails already lie in the length-one stage. -/
theorem forwardLengthLeOne {n : Nat} (point : (forwardSpace M X Y).domain.grade n) : point.val.2.val.length ≤ 1 := by
  have reads := reinsert_forward point.val.2 point.property
  exact (congrArg (fun tail => tail.val.length) reads) ▸ Word.length_reduce_le _

/-- Read the original head and the single forward composite as a weak roof. -/
def readForwardRoof {n : Nat} (point : (forwardSpace M X Y).domain.grade n) :
    Nerve.Simplex (Cocycle.category M.weak X Y) n :=
  RoofWords.read M M.weak point.val.1.apex point.val.1.leg.val
    (forwardComposite point.val.2.val point.property) point.val.1.leg.property

variable (marked : ∀ {a b : Cocycle (D := C) M.weak X Y}, (move : Cocycle.Refinement M.weak a b) → M.weak move.value)

private theorem readsForward {n : Nat} (s : Nerve.Simplex (Cocycle.category M.weak X Y) n) :
    (forwardSpace M X Y).holds ((roofEntrance M X Y marked).apply s) := by
  rw [roofEntrance_reads M X Y marked s]
  exact forward_reduce (singleForward (M := Column.marking M n) (RoofWords.rightLeg M M.weak marked s)) True.intro

/-- The existing actual roof entrance factors through the forward-tail subobject. -/
def roofIntoForward : Simplicial.Map (Simplicial.nerve (Cocycle.category M.weak X Y)) (forwardSpace M X Y).domain :=
  ⟨fun s => ⟨(roofEntrance M X Y marked).apply s, readsForward M X Y marked s⟩,
    fun a s => Subtype.ext ((roofEntrance M X Y marked).natural a s)⟩

theorem roofIntoForward_includes :
    (roofIntoForward M X Y marked).thenMap (forwardSpace M X Y).include_ = roofEntrance M X Y marked := rfl

/-- Reading the forward-tail factor returns the entire original weak roof simplex. -/
theorem readForward_entrance {n : Nat} (s : Nerve.Simplex (Cocycle.category M.weak X Y) n) :
    readForwardRoof M X Y ((roofIntoForward M X Y marked).apply s) = s := by
  let head : Head M X n := ⟨RoofWords.apexColumn M M.weak marked s,
    ⟨RoofWords.leftLeg M M.weak marked s, fun i => (s.obj i).cover⟩⟩
  let leg := RoofWords.rightLeg M M.weak marked s
  let word : (forwardSpace M X Y).domain.grade n :=
    ⟨normalForm M X Y ⟨head, singleForward (M := Column.marking M n) leg⟩, forward_reduce (singleForward (M := Column.marking M n) leg) True.intro⟩
  have reads : (roofIntoForward M X Y marked).apply s = word := Subtype.ext (roofEntrance_reads M X Y marked s)
  rw [reads]
  exact (congrArg (fun right => RoofWords.read M M.weak head.apex head.leg.val right head.leg.property)
    ((composite_reduce (singleForward (M := Column.marking M n) leg) True.intro).trans (composite_single (M := Column.marking M n) leg))).trans (RoofWords.read_word M M.weak marked s)

/-- Inserting the single read leg recovers the actual normalized tail and head. -/
theorem entrance_readForward {n : Nat} (point : (forwardSpace M X Y).domain.grade n) :
    (roofIntoForward M X Y marked).apply (readForwardRoof M X Y point) = point := by
  apply Subtype.ext
  refine (roofEntrance_reads M X Y marked (readForwardRoof M X Y point)).trans ?_
  exact congrArg (Sigma.mk point.val.1) (reinsert_forward point.val.2 point.property)

/-- The original roof nerve is strictly isomorphic to the literal forward-tail
    subobject, so no ordinary or realized quotient of the roof category is needed. -/
def roofIntoForwardInverse : Inverse (E := Simplicial.category) (roofIntoForward M X Y marked) := by
  let entered := roofIntoForward M X Y marked
  have mono {n : Nat} : Function.Injective (entered.apply (n := n)) := by
    intro first next same
    exact (readForward_entrance M X Y marked first).symm.trans
      ((congrArg (readForwardRoof M X Y) same).trans (readForward_entrance M X Y marked next))
  let reader : Simplicial.Map (forwardSpace M X Y).domain (Simplicial.nerve (Cocycle.category M.weak X Y)) :=
    ⟨readForwardRoof M X Y, fun a point => mono ((entrance_readForward M X Y marked _).trans
      (((entered.natural a (readForwardRoof M X Y point)).trans
        (congrArg ((forwardSpace M X Y).domain.restrict a) (entrance_readForward M X Y marked point))).symm))⟩
  exact ⟨reader, Simplicial.Map.ext (readForward_entrance M X Y marked), Simplicial.Map.ext (entrance_readForward M X Y marked)⟩

end
end SyntacticCwF.Hammock.DistinguishedColumn
