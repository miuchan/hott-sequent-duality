import CubicalSignatureNativeLaterGuardedComposition
import CubicalSignatureNativeIndexedCotensor

namespace NatCubical.Glue.Sections.SignatureNativeIndexedLaterGuardedCoherence

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Object Move Signature Algebra)
open SignatureNativeIndexedGuardedOperations (signature inputName guardName)
open SignatureNativeIndexedAlgebraMapSpaces (component)
open SignatureNativeLaterGuardedCompletion (Extension completed completionUnit)
open SignatureNativeLaterGuardedCoherence
  (Choices projection read name restriction unionObject assignment read_guard read_old sourceChoice extensionAtZero)
open SignatureNativePrefixRelativeMapSpaces (Space restrict)
open SignatureNativeRecursiveAlgebraMapSpaces (constantCube)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u

noncomputable section

section Fixed

variable {A : Context.{u}} {theory : Signature A}
  (old : Algebra theory) {Y Z : Object A} (unit : Move old.carrier Y) (forward : Move Y Z)

/-- Two exact reads determine the prescribed value on the actual
    attaching union, including every generalized parameter cube. -/
def nameByReads {rank : Nat} (cube : (Space (theory.input.obj Y).project Z.project).At rank)
    (guard : ∀ {d} (p : (theory.guard.obj Y).total.At d) (clock : (representable rank).At d),
      cube.val.apply ((theory.includeGuard Y).val.apply p, clock) =
        forward.val.apply ((theory.boundary Y).val.apply p))
    (inputs : ∀ {d} (p : (theory.input.obj old.carrier).total.At d) (clock : (representable rank).At d),
      cube.val.apply ((theory.input.map unit).val.apply p, clock) =
        forward.val.apply (unit.val.apply (old.operation.val.apply p))) :
    (Choices old unit forward).At rank := by
  refine name old unit forward cube (Subtype.ext ?_)
  apply Map.equal_of_apply_eq
  rintro d ⟨site, clock⟩
  induction site using Quot.ind with
  | mk site =>
    cases site with
    | inl p => exact guard p clock
    | inr p => exact inputs p clock

end Fixed

variable {I : Type (u+1)} {A : Context.{u}} (operations : I → Signature A)
  (old : Algebra (signature operations)) {Y Z : Object A} (unit : Move old.carrier Y) (forward : Move Y Z)

abbrev namedChoices (i : I) := Choices (component operations old i) unit forward

/-- Each indexed cube has one common exterior rank and a whole choice
    at every original label. No finiteness of the label type is needed. -/
def FamilyChoices : Context.{u} where
  At rank := ∀ i, (namedChoices operations old unit forward i).At rank
  restrict choices sub i := (namedChoices operations old unit forward i).restrict (choices i) sub
  identity choices := funext fun i => (namedChoices operations old unit forward i).identity (choices i)
  compose choices first next := funext fun i => (namedChoices operations old unit forward i).compose (choices i) first next
  congruent {_ _} choices {_ _} same := funext fun i => (namedChoices operations old unit forward i).congruent (choices i) same

def readLabel (i : I) : Map (Choices old unit forward) (namedChoices operations old unit forward i) where
  apply choice := nameByReads (component operations old i) unit forward
    ((restrict ((operations i).input.obj Y).project Z.project ((signature operations).input.obj Y).project
      (inputName operations Y i).val (inputName operations Y i).property).apply (read old unit forward choice))
    (fun point clock => read_guard old unit forward choice ⟨i, point⟩ clock)
    (fun point clock => read_old old unit forward choice ⟨i, point⟩ clock)
  natural _ _ := Subtype.ext rfl

def split : Map (Choices old unit forward) (FamilyChoices operations old unit forward) where
  apply choice i := (readLabel operations old unit forward i).apply choice
  natural choice sub := funext fun i => (readLabel operations old unit forward i).natural choice sub

private def collectCube {rank : Nat} (choices : (FamilyChoices operations old unit forward).At rank) :
    (Space ((signature operations).input.obj Y).project Z.project).At rank where
  val := ⟨fun point => (read (component operations old point.1.1) unit forward (choices point.1.1)).val.apply
      (point.1.2, point.2),
    fun point sub => (read (component operations old point.1.1) unit forward (choices point.1.1)).val.natural
      (point.1.2, point.2) sub⟩
  property := Map.equal_of_apply_eq fun point => congrArg (fun map => map.apply (point.1.2, point.2))
    (read (component operations old point.1.1) unit forward (choices point.1.1)).property

def combine : Map (FamilyChoices operations old unit forward) (Choices old unit forward) where
  apply choices := nameByReads old unit forward (collectCube operations old unit forward choices)
    (fun point clock => read_guard (component operations old point.1) unit forward (choices point.1) point.2 clock)
    (fun point clock => read_old (component operations old point.1) unit forward (choices point.1) point.2 clock)
  natural _ _ := Subtype.ext rfl

/-- The joint attaching union has exactly the separate named choices,
    with the same carrier map and actual exterior clocks. -/
def choicesIso : Iso (Choices old unit forward) (FamilyChoices operations old unit forward) where
  forward := split operations old unit forward
  backward := combine operations old unit forward
  backward_forward point := Subtype.ext (Prod.ext (by cases point.val.1; rfl)
    (Subtype.ext (Map.equal_of_apply_eq fun ⟨⟨_, _⟩, _⟩ => rfl)))
  forward_backward choices := funext fun i => Subtype.ext (Prod.ext (by cases (choices i).val.1; rfl)
    (Subtype.ext (Map.equal_of_apply_eq fun _ => rfl)))

theorem reads_label {rank d : Nat} (choice : (Choices old unit forward).At rank)
    (i : I) (point : ((operations i).input.obj Y).total.At d) (clock : (representable rank).At d) :
    (read (component operations old i) unit forward ((readLabel operations old unit forward i).apply choice)).val.apply (point, clock) =
      (read old unit forward choice).val.apply (⟨i, point⟩, clock) := rfl


section Retained

variable {J : Type (u+1)} (retain : J → I)

abbrev selectedSignature := fun i => operations (retain i)

/-- Keep the original operation at each retained constructor label. -/
def selectedAlgebra : Algebra (signature (selectedSignature operations retain)) :=
  let labels : SignatureNativeIndexedGuardedOperations.FamilyAlgebra (selectedSignature operations retain) :=
    ⟨old.carrier, fun i => (component operations old (retain i)).operation,
      fun i => (component operations old (retain i)).agrees⟩
  labels.name (selectedSignature operations retain)

def selectedFamily : Map (FamilyChoices operations old unit forward)
    (FamilyChoices (selectedSignature operations retain) (selectedAlgebra operations old retain) unit forward) where
  apply values i := values (retain i)
  natural _ _ := rfl

/-- Restrict an actual joint extension cube to any family of retained
    labels, including the earlier constructors of an appended family. -/
def select : Map (Choices old unit forward) (Choices (selectedAlgebra operations old retain) unit forward) :=
  ((split operations old unit forward).thenMap (selectedFamily operations old unit forward retain)).thenMap
    (combine (selectedSignature operations retain) (selectedAlgebra operations old retain) unit forward)

theorem select_label {rank : Nat} (choice : (Choices old unit forward).At rank) (i : J) :
    (readLabel (selectedSignature operations retain) (selectedAlgebra operations old retain)
      unit forward i).apply ((select operations old unit forward retain).apply choice) =
      (readLabel operations old unit forward (retain i)).apply choice :=
  congrFun ((choicesIso (selectedSignature operations retain) (selectedAlgebra operations old retain)
    unit forward).forward_backward ((selectedFamily operations old unit forward retain).apply
      ((split operations old unit forward).apply choice))) i

theorem select_reads {rank d : Nat} (choice : (Choices old unit forward).At rank) (i : J)
    (point : ((operations (retain i)).input.obj Y).total.At d) (clock : (representable rank).At d) :
    (read (selectedAlgebra operations old retain) unit forward
      ((select operations old unit forward retain).apply choice)).val.apply (⟨i, point⟩, clock) =
      (read old unit forward choice).val.apply (⟨retain i, point⟩, clock) := rfl

end Retained

section Extensions

variable (extension : Extension old unit)

def extensionAtLabel (i : I) : Extension (component operations old i) unit :=
  extensionAtZero (component operations old i) unit
    ((readLabel operations old unit (Move.id Y) i).apply (sourceChoice old unit (Move.id Y) extension 0))

variable (extensions : ∀ i, Extension (component operations old i) unit)

/-- Assemble independently given extensions on a common carrier. -/
def extensionOfFamily : Extension old unit :=
  extensionAtZero old unit
    ((combine operations old unit (Move.id Y)).apply fun i =>
      sourceChoice (component operations old i) unit (Move.id Y) (extensions i) 0)

theorem extensionOfFamily_read :
    extensionOfFamily operations old unit (extensionAtLabel operations old unit extension) = extension := by
  let chart := choicesIso operations old unit (Move.id Y)
  let vertex := sourceChoice old unit (Move.id Y) extension 0
  have named : (fun i => sourceChoice (component operations old i) unit (Move.id Y)
      (extensionAtLabel operations old unit extension i) 0) = chart.forward.apply vertex :=
    funext fun i => SignatureNativeLaterGuardedCoherence.sourceChoice_extensionAtZero
      (component operations old i) unit ((readLabel operations old unit (Move.id Y) i).apply vertex)
  exact (congrArg (fun values => extensionAtZero old unit (chart.backward.apply values)) named).trans
    ((congrArg (extensionAtZero old unit) (chart.backward_forward vertex)).trans
      (SignatureNativeLaterGuardedCoherence.extensionAtZero_sourceChoice old unit extension))

theorem extensionAtLabel_name (i : I) :
    extensionAtLabel operations old unit (extensionOfFamily operations old unit extensions) i = extensions i := by
  let chart := choicesIso operations old unit (Move.id Y)
  let vertices := fun i => sourceChoice (component operations old i) unit (Move.id Y) (extensions i) 0
  let choice := chart.backward.apply vertices
  have named : sourceChoice old unit (Move.id Y) (extensionOfFamily operations old unit extensions) 0 = choice :=
    SignatureNativeLaterGuardedCoherence.sourceChoice_extensionAtZero old unit choice
  have reads := (congrArg (readLabel operations old unit (Move.id Y) i).apply named).trans
    (congrFun (chart.forward_backward vertices) i)
  exact (congrArg (extensionAtZero (component operations old i) unit) reads).trans
    (SignatureNativeLaterGuardedCoherence.extensionAtZero_sourceChoice (component operations old i) unit (extensions i))


theorem extension_reads (i : I) :
    (extensionAtLabel operations old unit extension i).operation =
      (inputName operations Y i).thenDo extension.operation := rfl

end Extensions

section Native

open SignatureNativeGuardedCellCorners (onePoint)
open SignatureNativeGuardRelativeAlgebraMaps (GuardedAction)
open SignatureNativeIndexedCotensor (joinedGuardedAction)
open SignatureNativePrefixLoopPairLifting (LiftsMonos)
open SignatureNativePrefixSliceTestHomotopies (Laws)
open SignatureNativePrefixTestArities (Tests)
open SignatureNativePrefixTestEndpointCorner (TestLifting)
open SignatureNativePrefixAttachmentTestMaps (CartesianUnion)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeLaterGuardedCoherence (completed_choices_lift choices_uniform)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators
  (UniformFillers ContractedFibres)

variable (base : Small.{u} A) (size : Small.{u} old.carrier.total)
  (forward : Move (completed old base size) Z) {test : Tests.{u}}
  (homotopies : Laws test) (attachments : SignatureNativePrefixRecursiveCellAcyclic.Laws test.weak)
  (lifting : TestLifting test) (cartesian : CartesianUnion test)
  (actions : ∀ i, GuardedAction (operations i))
  (chosen : Kan Cofibrations.original old.carrier.project) (fibrant : test.relative Z.project)

abbrev completedJoint := projection old (completionUnit old base size) forward

include homotopies attachments lifting cartesian actions chosen fibrant in
/-- The simultaneous native completion supports every original
    parameter mono, using the actual tagged cubical arity action. -/
theorem completed_lift :
    LiftsMonos (completedJoint operations old base size forward) :=
  fun edge mono fixed goal agrees =>
    completed_choices_lift old base size homotopies attachments lifting cartesian
      (joinedGuardedAction operations actions) chosen fibrant forward edge mono fixed goal agrees

def completed_uniform :
    UniformFillers (over := completedJoint operations old base size forward) Cofibrations.original :=
  choices_uniform old (completionUnit old base size) forward
    (completed_lift operations old base size forward homotopies attachments lifting cartesian actions chosen fibrant)

def completed_contract :
    ContractedFibres (completedJoint operations old base size forward) :=
  (completed_uniform operations old base size forward homotopies attachments lifting cartesian actions chosen fibrant).contractedFibres

end Native

section Successive

open SignatureNativePrefixRelativeMapSpaces (Product fst snd)
open SignatureNativeIndexedAlgebraExtension (joint labels)
open SignatureNativePrefixLoopPairLifting (LiftsMonos)
open SignatureNativeGuardedCellCorners (onePoint)
open SignatureNativePrefixAttachmentHomotopyPullback (toPoint)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators
  (UniformFillers ContractedFibres)

variable {J : Type (u+1)} (earlier : I → Signature A) (later : J → Signature A)
  (model : Algebra (joint earlier later)) (inclusion : Move model.carrier Y) (move : Move Y Z)

local notation "allLabels" => labels earlier later
local notation "leftAlgebra" => selectedAlgebra allLabels model Sum.inl
local notation "rightAlgebra" => selectedAlgebra allLabels model Sum.inr
local notation "jointChoices" => Choices model inclusion move
local notation "leftChoices" => Choices leftAlgebra inclusion move
local notation "rightChoices" => Choices rightAlgebra inclusion move
local notation "keepEarlier" => select allLabels model inclusion move Sum.inl
local notation "keepLater" => select allLabels model inclusion move Sum.inr

private abbrev namedPair := Product leftChoices rightChoices

private def unpairChoices : Map (namedPair earlier later model inclusion move)
    (FamilyChoices allLabels model inclusion move) where
  apply pair
    | .inl i => (readLabel earlier leftAlgebra inclusion move i).apply pair.1
    | .inr j => (readLabel later rightAlgebra inclusion move j).apply pair.2
  natural point sub := funext fun i =>
    match i with
    | .inl j => (readLabel earlier leftAlgebra inclusion move j).natural point.1 sub
    | .inr j => (readLabel later rightAlgebra inclusion move j).natural point.2 sub

/-- Appended operation choices and retained operation choices are a
    literal product when they act on the same evaluated display. -/
def appendIso : Iso jointChoices (namedPair earlier later model inclusion move) where
  forward := ⟨fun point => ((keepEarlier).apply point, (keepLater).apply point),
    fun point sub => Prod.ext ((keepEarlier).natural point sub) ((keepLater).natural point sub)⟩
  backward := (unpairChoices earlier later model inclusion move).thenMap (combine allLabels model inclusion move)
  backward_forward choice := by
    have names : (unpairChoices earlier later model inclusion move).apply ((keepEarlier).apply choice, (keepLater).apply choice) =
        (split allLabels model inclusion move).apply choice := by
      funext i
      cases i with
      | inl j => exact select_label allLabels model inclusion move Sum.inl choice j
      | inr j => exact select_label allLabels model inclusion move Sum.inr choice j
    exact (congrArg (combine allLabels model inclusion move).apply names).trans
      ((choicesIso allLabels model inclusion move).backward_forward choice)
  forward_backward pair := by
    let values := (unpairChoices earlier later model inclusion move).apply pair
    let merged := (combine allLabels model inclusion move).apply values
    have readBack := (choicesIso allLabels model inclusion move).forward_backward values
    apply Prod.ext
    · have names : (selectedFamily allLabels model inclusion move Sum.inl).apply
          ((split allLabels model inclusion move).apply merged) =
          (split earlier leftAlgebra inclusion move).apply pair.1 :=
        congrArg (selectedFamily allLabels model inclusion move Sum.inl).apply readBack
      exact (congrArg (combine earlier leftAlgebra inclusion move).apply names).trans
        ((choicesIso earlier leftAlgebra inclusion move).backward_forward pair.1)
    · have names : (selectedFamily allLabels model inclusion move Sum.inr).apply
          ((split allLabels model inclusion move).apply merged) =
          (split later rightAlgebra inclusion move).apply pair.2 :=
        congrArg (selectedFamily allLabels model inclusion move Sum.inr).apply readBack
      exact (congrArg (combine later rightAlgebra inclusion move).apply names).trans
        ((choicesIso later rightAlgebra inclusion move).backward_forward pair.2)

variable {P : Context.{u}}
  (fixed : Map P (Choices (selectedAlgebra (labels earlier later) model Sum.inl) inclusion move))

/-- The actual joint extension space with the earlier operation
    values held at a named family of choices. -/
abbrev HeldEarlier := (keepEarlier).pullback fixed

abbrev heldProjection : Map (HeldEarlier earlier later model inclusion move fixed) P :=
  (keepEarlier).pullbackProjection fixed

/-- With every earlier operation held, the only variable part of a
    joint choice is its whole family of newly appended operations. -/
def heldIso : Iso (HeldEarlier earlier later model inclusion move fixed) (Product P rightChoices) where
  forward := ⟨fun point => (point.val.1, (keepLater).apply point.val.2),
    fun point sub => Prod.ext rfl ((keepLater).natural point.val.2 sub)⟩
  backward := ⟨fun point =>
    ⟨(point.1, (appendIso earlier later model inclusion move).backward.apply (fixed.apply point.1, point.2)),
      congrArg Prod.fst ((appendIso earlier later model inclusion move).forward_backward (fixed.apply point.1, point.2))⟩,
    fun point sub => Subtype.ext (Prod.ext rfl
      (((appendIso earlier later model inclusion move).backward.natural (fixed.apply point.1, point.2) sub).trans
        (congrArg (appendIso earlier later model inclusion move).backward.apply (Prod.ext (fixed.natural point.1 sub) rfl))))⟩
  backward_forward point := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    let append := appendIso earlier later model inclusion move
    change append.backward.apply (fixed.apply point.val.1, (keepLater).apply point.val.2) = point.val.2
    have named : (fixed.apply point.val.1, (keepLater).apply point.val.2) = append.forward.apply point.val.2 :=
      Prod.ext point.property.symm rfl
    exact (congrArg append.backward.apply named).trans (append.backward_forward point.val.2)
  forward_backward {rank} point := by
    refine Prod.ext rfl ?_
    let append := appendIso earlier later model inclusion move
    change (keepLater).apply (append.backward.apply (fixed.apply point.1, point.2)) = point.2
    exact congrArg (fun pair : (namedPair earlier later model inclusion move).At rank => pair.2)
      (append.forward_backward (fixed.apply point.1, point.2))

theorem held_reads {rank d : Nat} (point : (HeldEarlier earlier later model inclusion move fixed).At rank)
    (i : I) (input : ((earlier i).input.obj Y).total.At d) (clock : (representable rank).At d) :
    (read model inclusion move point.val.2).val.apply (⟨.inl i, input⟩, clock) =
      (read leftAlgebra inclusion move (fixed.apply point.val.1)).val.apply (⟨i, input⟩, clock) :=
  (select_reads allLabels model inclusion move Sum.inl point.val.2 i input clock).symm.trans
    (congrArg (fun choice => (read leftAlgebra inclusion move choice).val.apply (⟨i, input⟩, clock)) point.property)

theorem held_lifts (newLifts : LiftsMonos (projection rightAlgebra inclusion move)) :
    LiftsMonos (heldProjection earlier later model inclusion move fixed) := by
  intro K L edge mono known target agree
  let chart := heldIso earlier later model inclusion move fixed
  let onNew := (known.thenMap chart.forward).thenMap (snd P rightChoices)
  let goal : Map L onePoint.{u+1} := toPoint L
  have over : onNew.thenMap (projection rightAlgebra inclusion move) = edge.thenMap goal :=
    Map.equal_of_apply_eq fun p => by cases (onNew.apply p).val.1; rfl
  obtain ⟨complete, previous, _⟩ := newLifts edge mono onNew goal over
  let pairs : Map L (Product P rightChoices) :=
    ⟨fun point => (target.apply point, complete.apply point),
      fun point sub => Prod.ext (target.natural point sub) (complete.natural point sub)⟩
  refine ⟨pairs.thenMap chart.backward, ?_, Map.equal_of_apply_eq fun _ => rfl⟩
  apply Map.equal_of_apply_eq
  intro d point
  have kept : (target.apply (edge.apply point), complete.apply (edge.apply point)) =
      chart.forward.apply (known.apply point) :=
    Prod.ext (congrArg (fun map => map.apply point) agree).symm (congrArg (fun map => map.apply point) previous)
  exact (congrArg chart.backward.apply kept).trans (chart.backward_forward (known.apply point))

/-- Original-face completion can be made uniform without varying any
    earlier choice, even over a family of earlier choices. -/
def held_uniform (newLifts : LiftsMonos (projection rightAlgebra inclusion move)) :
    UniformFillers (over := heldProjection earlier later model inclusion move fixed) Cofibrations.original :=
  SignatureNativeUniformFaceLifting.uniform _ (fun face boundary goal agrees =>
    held_lifts earlier later model inclusion move fixed newLifts (SignatureNativeGuardedCellFilling.inclusion face)
      (fun _ _ _ same => Subtype.ext same) boundary goal agrees)


section NativeSuccessor

open SignatureNativeGuardRelativeAlgebraMaps (GuardedAction)
open SignatureNativePrefixSliceTestHomotopies (Laws)
open SignatureNativePrefixTestArities (Tests)
open SignatureNativePrefixTestEndpointCorner (TestLifting)
open SignatureNativePrefixAttachmentTestMaps (CartesianUnion)
open SignatureNativeRelativeKanSmallness (Small)

variable (base : Small.{u} A) (size : Small.{u} model.carrier.total)
  (forward : Move (completed model base size) Z)
  (earlierNames : Map P (Choices (selectedAlgebra (labels earlier later) model Sum.inl)
    (completionUnit model base size) forward))
  {test : Tests.{u}} (homotopies : Laws test) (attachments : SignatureNativePrefixRecursiveCellAcyclic.Laws test.weak)
  (lifting : TestLifting test) (cartesian : CartesianUnion test)
  (actions : ∀ j, GuardedAction (later j))
  (chosen : Kan Cofibrations.original model.carrier.project) (fibrant : test.relative Z.project)

/-- The actual native completion solves the newly appended rules while
    preserving any given family of earlier names on this same display. -/
def held_completed_uniform :
    UniformFillers (over := heldProjection earlier later model (completionUnit model base size) forward earlierNames)
      Cofibrations.original :=
  held_uniform earlier later model (completionUnit model base size) forward earlierNames
    (completed_lift later (selectedAlgebra (labels earlier later) model Sum.inr) base size forward
      homotopies attachments lifting cartesian actions chosen fibrant)

def held_completed_contract :
    ContractedFibres (heldProjection earlier later model (completionUnit model base size) forward earlierNames) :=
  (held_completed_uniform earlier later model base size forward earlierNames
    homotopies attachments lifting cartesian actions chosen fibrant).contractedFibres

end NativeSuccessor
end Successive
end
end NatCubical.Glue.Sections.SignatureNativeIndexedLaterGuardedCoherence
