import CubicalSignatureLocalizedRoofRefinements
import CubicalSignatureGraphRoofPostcomparison
import CubicalSignatureLocalizedFullImage
import CubicalSignatureInverseFlagFunctors

namespace NatCubical.Glue.Sections.SignatureNativeRoofDiagramLifting

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)
open RoofLocalization (Functor)
open SignatureLocalizedRoofRefinements (StrictLift)
open SignatureGraphRoofPostcomparison (render)
open GuardedCarrierReflection

universe u v w x y z m n

section Reflection

variable {S : SortCategory.{u,v}} {C : SortCategory.{w,x}} (view : Functor S C) (strict : StrictLift view)

include strict in
private theorem map_injective {A B : S.Obj} {first next : S.Hom A B} (same : view.map first = view.map next) : first = next :=
  (strict.recovers first).symm.trans ((congrArg strict.lift same).trans (strict.recovers next))

include strict in
private theorem map_reflects {A A' B B' : S.Obj} (left : A = A') (right : B = B')
    {first : S.Hom A B} {next : S.Hom A' B'} (same : HEq (view.map first) (view.map next)) : HEq first next := by
  cases left
  cases right
  exact heq_of_eq (map_injective view strict (eq_of_heq same))

theorem diagram_ext {J : SortCategory.{y,z}} {first next : Functor J S}
    (onObjects : ∀ i, first.obj i = next.obj i)
    (onArrows : ∀ {i j} (f : J.Hom i j), HEq (first.map f) (next.map f)) : first = next := by
  cases first with
  | mk firstObj firstMap firstId firstComp =>
    cases next with
    | mk nextObj nextMap nextId nextComp =>
      have objects : firstObj = nextObj := funext onObjects
      cases objects
      have arrows : @firstMap = @nextMap := by
        funext i j f
        exact eq_of_heq (onArrows f)
      cases arrows
      rfl

private theorem diagrams_map_heq {J : SortCategory.{y,z}} {first next : Functor J C} (reads : first = next)
    {i j : J.Obj} (arrow : J.Hom i j) : HEq (first.map arrow) (next.map arrow) := by
  cases reads
  rfl

include strict in
/-- Full faithfulness reflects a whole strict diagram once its original
    vertex labels are fixed, including all of its identity maps. -/
theorem reflects_diagram {J : SortCategory.{y,z}} {first next : Functor J S}
    (objects : ∀ i, first.obj i = next.obj i) (reads : first.comp view = next.comp view) : first = next := by
  apply diagram_ext objects
  intro i j arrow
  apply map_reflects view strict (objects i) (objects j)
  exact diagrams_map_heq reads arrow

include strict in
/-- An injective presentation also reflects exact equality of the
    labels, so it reflects equality of entire original diagrams. -/
theorem reflects_diagram_of_injective {J : SortCategory.{y,z}} (injective : Function.Injective view.obj)
    {first next : Functor J S} (reads : first.comp view = next.comp view) : first = next :=
  reflects_diagram view strict (fun i => injective (congrArg (fun diagram => diagram.obj i) reads)) reads

end Reflection

section Roofs

variable {S : SortCategory.{u,v}} {C : SortCategory.{w,x}} (view : Functor S C) (strict : StrictLift view)
  (marked : ∀ {A B : S.Obj}, S.Hom A B → Prop) (weak : ∀ {A B : C.Obj}, C.Hom A B → Prop)
  (preserves : ∀ {A B : S.Obj} (f : S.Hom A B), marked f → weak (view.map f)) (X Y : S.Obj)

private def recoverRefinement {A B : Cocycle marked X Y}
    (step : Cocycle.Refinement weak ((render view marked weak (@preserves) X Y).obj A)
      ((render view marked weak (@preserves) X Y).obj B)) : Cocycle.Refinement marked A B where
  value := strict.lift step.value
  left := map_injective view strict ((view.map_comp _ _).trans
    ((congrArg (fun f => C.thenDo f (view.map B.left)) (strict.reads step.value)).trans step.left))
  right := map_injective view strict ((view.map_comp _ _).trans
    ((congrArg (fun f => C.thenDo f (view.map B.right)) (strict.reads step.value)).trans step.right))

/-- The inverse hom map for selected vertices also inverts the strict
    roof-refinement map, including both original triangles. -/
def roofStrictLift : StrictLift (render view marked weak (@preserves) X Y) where
  lift := recoverRefinement view strict marked weak (@preserves) X Y
  reads step := Cocycle.Refinement.ext weak (strict.reads step.value)
  recovers step := Cocycle.Refinement.ext marked (strict.recovers step.value)

end Roofs

section Lift

variable {J : SortCategory.{y,z}} {S : SortCategory.{u,v}} {C : SortCategory.{w,x}}
  (view : Functor S C) (strict : StrictLift view) (input : Functor J C)
  (labels : J.Obj → S.Obj) (reads : ∀ i, view.obj (labels i) = input.obj i)

private abbrev retag {i j : J.Obj} (arrow : J.Hom i j) :=
  MarkedComma.castArrow (A := C) (reads i).symm (reads j).symm (input.map arrow)

private theorem cast_compose {A B D A' B' D' : C.Obj} (first : A = A') (middle : B = B') (last : D = D')
    (p : C.Hom A B) (q : C.Hom B D) :
    MarkedComma.castArrow first last (C.thenDo p q) =
      C.thenDo (MarkedComma.castArrow first middle p) (MarkedComma.castArrow middle last q) := by
  cases first
  cases middle
  cases last
  rfl

private theorem cast_identity {A B : C.Obj} (same : A = B) : MarkedComma.castArrow same same (C.id A) = C.id B := by
  cases same
  rfl

private theorem cast_reads {A B A' B' : C.Obj} (source : A = A') (target : B = B') (arrow : C.Hom A B) :
    HEq (MarkedComma.castArrow source target arrow) arrow := by
  cases source
  cases target
  rfl

/-- Any strict diagram with chosen labels for its vertices has an exact
    lift through the full faithfulness data. Edges are recovered from the
    original diagram, so no new composition choices are needed. -/
def lift : Functor J S where
  obj := labels
  map arrow := strict.lift (retag view input labels reads arrow)
  map_id i := map_injective view strict ((strict.reads _).trans
    ((congrArg (MarkedComma.castArrow (reads i).symm (reads i).symm) (input.map_id i)).trans
      ((cast_identity (reads i).symm).trans (view.map_id (labels i)).symm)))
  map_comp {i j k} first next := map_injective view strict ((strict.reads _).trans
    ((congrArg (MarkedComma.castArrow (reads i).symm (reads k).symm) (input.map_comp first next)).trans
      ((cast_compose (reads i).symm (reads j).symm (reads k).symm (input.map first) (input.map next)).trans
        ((congrArg (fun map => C.thenDo map (retag view input labels reads next))
          (strict.reads (retag view input labels reads first)).symm).trans
          ((congrArg (C.thenDo (view.map (strict.lift (retag view input labels reads first))))
            (strict.reads (retag view input labels reads next)).symm).trans (view.map_comp _ _).symm)))))

/-- Rendering the lift gives literally the given strict diagram. -/
theorem lift_reads : (lift view strict input labels reads).comp view = input := by
  apply diagram_ext reads
  intro i j arrow
  exact (heq_of_eq (strict.reads (retag view input labels reads arrow))).trans
    (cast_reads (reads i).symm (reads j).symm (input.map arrow))

variable {I : SortCategory.{m,n}} (boundary : Functor I J) (original : Functor I S)

/-- On a prescribed boundary the lifted diagram returns its literal
    original recorded restriction, once its rendered restriction agrees. -/
theorem boundary_reads (given : boundary.comp input = original.comp view)
    (same : ∀ i, labels (boundary.obj i) = original.obj i) :
    boundary.comp (lift view strict input labels reads) = original := by
  apply reflects_diagram view strict same
  exact (congrArg (boundary.comp) (lift_reads view strict input labels reads)).trans given

end Lift
section Fixed

open LocalizedEquivalence (fullImage includeFullImage)

variable {J : SortCategory.{u,v}} (fixed : J.Obj → Prop)

/-- Use the full subcategory on the prescribed boundary labels. -/
abbrev fixedCategory := fullImage (C := J) (fun i : Subtype fixed => i.val)

abbrev includeFixed := includeFullImage (C := J) (fun i : Subtype fixed => i.val)

variable {S : SortCategory.{w,x}} {C : SortCategory.{y,z}} (view : Functor S C) (strict : StrictLift view)
  (input : Functor J C) (boundary : Functor (fixedCategory fixed) S)
  (sameBoundary : (includeFixed fixed).comp input = boundary.comp view)
  (candidate : J.Obj → S.Obj)
  (keeps : ∀ i, ¬ fixed i → view.obj (candidate i) = input.obj i)

/-- Prescribe the exact original labels on the boundary and use the
    new selections only away from it. -/
noncomputable def fixedLabels (i : J.Obj) : S.Obj := by
  classical
  exact if yes : fixed i then boundary.obj ⟨i, yes⟩ else candidate i

theorem fixedLabels_on (i : Subtype fixed) : fixedLabels fixed boundary candidate i.val = boundary.obj i := by
  classical
  unfold fixedLabels
  exact dite_eq_left i.property

include sameBoundary keeps in
private theorem fixedLabels_reads (i : J.Obj) : view.obj (fixedLabels fixed boundary candidate i) = input.obj i := by
  classical
  unfold fixedLabels
  by_cases here : fixed i
  · rw [dite_eq_left here]
    exact (congrArg (fun diagram => diagram.obj ⟨i, here⟩) sameBoundary).symm
  · rw [dite_eq_right here]
    exact keeps i here

/-- A strict geometric diagram with selected labels lifts while keeping
    the whole original boundary diagram exactly. -/
noncomputable abbrev liftFixed := lift view strict input (fixedLabels fixed boundary candidate)
  (fixedLabels_reads fixed view input boundary sameBoundary candidate keeps)

abbrev liftFixed_reads := lift_reads view strict input (fixedLabels fixed boundary candidate)
  (fixedLabels_reads fixed view input boundary sameBoundary candidate keeps)

/-- Both the vertex choices and the original strict boundary arrows agree. -/
theorem liftFixed_boundary : (includeFixed fixed).comp (liftFixed fixed view strict input boundary sameBoundary candidate keeps) = boundary :=
  boundary_reads view strict input (fixedLabels fixed boundary candidate)
    (fixedLabels_reads fixed view input boundary sameBoundary candidate keeps) (includeFixed fixed) boundary sameBoundary
    (fixedLabels_on fixed boundary candidate)

end Fixed

section FlagBoundary

open SignatureSubdivisionBoundaryAnchor (Flag inverseShape)
open SignatureInverseFlagFunctors (Data functor map_proper)

set_option allowUnsafeReducibility true in
attribute [local reducible] SignatureSubdivisionBoundaryAnchor.category inverseShape

variable {V : Type u} (precedes : V → V → Prop) (fixed : Flag precedes → Prop)
  {C : SortCategory.{w,x}} (original : Functor (SignatureSubdivisionBoundaryAnchor.category precedes) C)
  (next : SignatureInverseFlagFunctors.Data precedes C)
  (objects : ∀ i, fixed i → next.obj i = original.obj i)
  (proper : ∀ {i j} (edge : (inverseShape precedes).Edge i j), fixed i → fixed j →
    HEq (next.properMap edge) (original.map ((inverseShape precedes).arrow edge)))

private theorem flag_equality {i j : Flag precedes} (same : i.vertices = j.vertices) : i = j := by
  cases i
  cases j
  cases same
  rfl

include objects proper in
/-- Equality on the retained proper refinements of an inverse flag
    diagram extends to the strict boundary functors with all identities. -/
theorem flag_boundary_reads : (includeFixed fixed).comp (functor next) = (includeFixed fixed).comp original := by
  apply diagram_ext (J := @fixedCategory (SignatureSubdivisionBoundaryAnchor.category precedes) fixed)
    (fun (i : Subtype fixed) => objects i.val i.property)
  rintro ⟨i, present⟩ ⟨j, nextPresent⟩ arrow
  change HEq ((functor next).map arrow) (original.map arrow)
  by_cases descends : j.vertices.length < i.vertices.length
  · let step : (inverseShape precedes).Edge i j := ⟨⟨arrow.down.down, descends⟩⟩
    exact (heq_of_eq (map_proper next step)).trans (proper step present nextPresent)
  · have same : i = j := flag_equality precedes
      (arrow.down.down.eq_of_length (Nat.le_antisymm arrow.down.down.length_le (Nat.le_of_not_gt descends))).symm
    cases same
    change (SignatureSubdivisionBoundaryAnchor.category precedes).Hom i i at arrow
    have arrowId : arrow = (SignatureSubdivisionBoundaryAnchor.category precedes).id i := Subsingleton.elim _ _
    rw [arrowId, (functor next).map_id, original.map_id]
    exact identity_heq (objects i present)
where
  identity_heq {A B : C.Obj} (same : A = B) : HEq (C.id A) (C.id B) := by
    cases same
    rfl

end FlagBoundary

end NatCubical.Glue.Sections.SignatureNativeRoofDiagramLifting
