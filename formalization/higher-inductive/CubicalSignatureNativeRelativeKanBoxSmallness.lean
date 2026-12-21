import CubicalSignatureNativeRelativeKanBoxSignature
import CubicalSignatureStructuralPathModels
import CubicalSignatureNativePointedRoofs
import CubicalSignatureNativeClockEndpoints
import CubicalSignatureNativeRelativeKanCompletion
import CubicalSignatureNativePrefixOrdinalRelativeFree

namespace NatCubical.Glue.Sections.SignatureNativeRelativeKanBoxSmallness

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeRelativeKanBoxSignature (BoxCylinder originalFace wallFace capFace firstStage)
open SignatureNativePrefixRecursiveCellTower (Object Move)
open SignatureNativePrefixCellAttachment (Identify)
open SignatureNativePrefixLoopPairLifting (Mono)
open SignatureNativePathInputRule (evaluateCube_endpoint)
open SignatureNativePrefixSignedClockSystems (single_holds)
open SignatureNativeClockEndpoints (readSign readSign_end)
open SignatureNativePointedRoofs (unitFamily)
open RelativeMapHomotopy (endPosition)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.StructuralPathModels.ProbeTables
  (space)

universe u

noncomputable section

variable {A : Context.{u}}

/-- The result fibre of a raw slice object at the actual base cube. -/
abbrev Fibre (X : Object A) {d : Nat} (base : A.At d) :=
  {point : X.total.At d // X.project.apply point = base}

section RawCell

variable (X : Object A)

/-- Outside the written guard the first pushout retains the literal
    box and its clock. This degreewise observation reads neither old
    seed cubes nor guarded cell representatives as new generators. -/
def newCell {d : Nat} (cube : (firstStage X).after.total.At d) : Option ((BoxCylinder X).At d) := by
  classical
  exact Quot.lift (fun site : X.total.At d ⊕ (BoxCylinder X).At d =>
    match site with
    | .inl _ => none
    | .inr point => if (originalFace X).Holds point then none else some point)
    (fun _ _ glued => by
      cases glued with
      | guard point =>
        exact (ite_eq_left point.property).symm) cube

theorem newCell_operation {d : Nat} (point : (BoxCylinder X).At d)
    (outside : ¬ (originalFace X).Holds point) :
    newCell X ((firstStage X).operation.val.apply point) = some point := by
  classical
  change (if (originalFace X).Holds point then none else some point) = _
  exact ite_eq_right outside

end RawCell

/-- The seed has one member in each fibre, with its actual small unit
    family and its chosen Kan operation. -/
def unitSeed (A : Context.{u}) : Object A :=
  ⟨(unitFamily A).family.total, (unitFamily A).family.projection⟩

theorem unitSeed_kan (A : Context.{u}) : Nonempty (Kan Cofibrations.original (unitSeed A).project) :=
  ⟨(unitFamily A).kan⟩

/-- Whole base lines ending at a specified upper vertex. -/
abbrev UpperLines (upper : A.At 0) :=
  {line : A.At 1 // A.restrict line (CubeSub.close true) = upper}

private def asCell (parameter : A.At 1) : (BoxCylinder (unitSeed A)).At 0 :=
  (⟨Box.emptyLine parameter ⟨A.restrict parameter (CubeSub.close false), PUnit.unit⟩ rfl, Extent.empty_allowed 0⟩,
    ⟨endPosition true⟩)

private theorem clockDifferent :
    (endPosition (e := 0) true : (representable 1).At 0) ≠ endPosition false := by
  intro same
  have impossible := (readSign_end (d := 0) true).symm.trans ((congrArg readSign same).trans (readSign_end false))
  exact Bool.noConfusion impossible

private theorem asCell_outside (line : A.At 1) : ¬ (originalFace (unitSeed A)).Holds (asCell line) := by
  rintro (wall | cap)
  · exact Extent.empty_elim wall
  · exact clockDifferent ((single_holds.{u} false (asCell line).2).mp cap)

/-- A parameter line injects an actual new free cell over its upper
    vertex. It has empty walls and is evaluated at the upper clock. -/
def upperCell (upper : A.At 0) (line : UpperLines upper) :
    Fibre (firstStage (unitSeed A)).after upper :=
  ⟨(firstStage (unitSeed A)).operation.val.apply (asCell line.val),
    (evaluateCube_endpoint A line.val true).trans line.property⟩

theorem upperCell_injective (upper : A.At 0) : Function.Injective (upperCell upper) := by
  intro one next agrees
  have same := congrArg (fun cube => newCell (unitSeed A) cube.val) agrees
  change newCell _ ((firstStage (unitSeed A)).operation.val.apply (asCell one.val)) =
    newCell _ ((firstStage (unitSeed A)).operation.val.apply (asCell next.val)) at same
  rw [newCell_operation _ _ (asCell_outside one.val), newCell_operation _ _ (asCell_outside next.val)] at same
  exact Subtype.ext (congrArg (fun cube => cube.1.val.parameter) (Option.some.inj same))

/-- Monically retaining the first stage retains the entire injection
    from its upper base lines, independent of any later fillers. -/
def liftUpperCell {Y : Object A} (unit : Move (firstStage (unitSeed A)).after Y) (upper : A.At 0) :
    UpperLines upper → Fibre Y upper :=
  fun line => ⟨unit.val.apply (upperCell upper line).val,
    (congrArg (fun map => map.apply (upperCell upper line).val) unit.property).trans (upperCell upper line).property⟩

theorem liftUpperCell_injective {Y : Object A} (unit : Move (firstStage (unitSeed A)).after Y)
    (monic : Mono unit.val) (upper : A.At 0) : Function.Injective (liftUpperCell unit upper) :=
  fun _ _ same => upperCell_injective upper (Subtype.ext (monic 0 (congrArg Subtype.val same)))

section LargeBase

private abbrev Labels := Σ S : Type u, S → Bool
private def defaultLabel : Labels.{u} := ⟨PUnit, fun _ => false⟩

/-- This is one fixed large base at each universe. The generic rank-one
    probe can carry an arbitrary small type and one of its predicates. -/
abbrev largeBase : Context.{u} := space 1 Labels.{u}

def vertex : largeBase.{u}.At 0 := fun _ => defaultLabel

private def markedLine (tag : Labels.{u}) : largeBase.{u}.At 1 := by
  classical
  exact fun probe => if probe = genericCube 1 then tag else defaultLabel

private theorem top_not_generic : (endPosition (e := 1) true : (representable 1).At 1) ≠ genericCube 1 := by
  intro same
  have wrong : true = false := (readSign_end (d := 1) true).symm.trans (congrArg readSign same)
  exact Bool.noConfusion wrong

private theorem markedLine_upper (tag : Labels.{u}) :
    largeBase.restrict (markedLine tag) (CubeSub.close true) = vertex := by
  funext probe
  induction probe using Quot.ind with
  | mk sub =>
    classical
    change (if Quot.mk (@CubeEquivalent 1 1) ((CubeSub.close true : CubeSub 1 0).thenDo sub) = genericCube 1
      then tag else defaultLabel) = defaultLabel
    have signed : Quot.mk (@CubeEquivalent 1 1) ((CubeSub.close true : CubeSub 1 0).thenDo sub) = endPosition true := by
      apply Quot.sound
      intro axis valuation
      have only : axis = 0 := Subsingleton.elim _ _
      subst axis
      rfl
    rw [signed]
    exact ite_eq_right top_not_generic

private def labelledUpper (tag : Labels.{u}) : UpperLines vertex.{u} :=
  ⟨markedLine tag, markedLine_upper tag⟩

private theorem labelledUpper_injective : Function.Injective (labelledUpper.{u}) := by
  intro first next same
  classical
  have labels := congrArg (fun line : UpperLines vertex.{u} => line.val (genericCube 1)) same
  change (if genericCube 1 = genericCube 1 then first else defaultLabel) =
    (if genericCube 1 = genericCube 1 then next else defaultLabel) at labels
  have here : genericCube 1 = genericCube 1 := rfl
  exact (ite_eq_left here).symm.trans (labels.trans (ite_eq_left here))

private theorem no_predicate_injection (S : Type u) (assign : (S → Bool) → S)
    (injective : Function.Injective assign) : False := by
  classical
  let unassign := fun point => if found : ∃ pred, assign pred = point then Classical.choose found else fun _ : S => false
  have right (pred : S → Bool) : unassign (assign pred) = pred := by
    have present : ∃ previous, assign previous = assign pred := ⟨pred, rfl⟩
    exact (dite_eq_left present).trans (injective (Classical.choose_spec present))
  let diagonal := fun point => !(unassign point point)
  let point := assign diagonal
  have equal : unassign point point = !(unassign point point) := congrFun (right diagonal) point
  cases test : unassign point point <;> simp [test] at equal

/-- The single fixed upper fibre already contains the predicate set
    of each proposed smaller representative. Cantor excludes any
    injection from the first stage fibre into that universe. -/
theorem no_small_first_fibre (S : Type u)
    (reduce : Fibre (firstStage (unitSeed largeBase.{u})).after vertex.{u} → S)
    (injective : Function.Injective reduce) : False := by
  apply no_predicate_injection S (fun pred => reduce (upperCell vertex (labelledUpper ⟨S, pred⟩)))
  intro one next agrees
  have tags : (⟨S, one⟩ : Labels.{u}) = ⟨S, next⟩ :=
    labelledUpper_injective (upperCell_injective vertex (injective agrees))
  exact eq_of_heq (Sigma.mk.inj tags).2

/-- Any completion retaining the actual first stage monically has
    the same obstruction at this fixed upper vertex. -/
theorem no_small_monic_fibre {Y : Object largeBase.{u}}
    (unit : Move (firstStage (unitSeed largeBase.{u})).after Y) (monic : Mono unit.val)
    (S : Type u) (reduce : Fibre Y vertex.{u} → S) (injective : Function.Injective reduce) : False := by
  apply no_predicate_injection S (fun pred => reduce (liftUpperCell unit vertex (labelledUpper ⟨S, pred⟩)))
  intro one next agrees
  have tags : (⟨S, one⟩ : Labels.{u}) = ⟨S, next⟩ :=
    labelledUpper_injective (liftUpperCell_injective unit monic vertex (injective agrees))
  exact eq_of_heq (Sigma.mk.inj tags).2

/-- A smaller displayed family cannot even monically receive this first
    stage over its original base. -/
theorem no_small_display (display : Fibrant.{u+1,u} largeBase.{u})
    (unit : Move (firstStage (unitSeed largeBase.{u})).after ⟨display.family.total, display.family.projection⟩)
    (monic : Mono unit.val) : False := by
  let payload (point : Fibre ⟨display.family.total, display.family.projection⟩ vertex.{u}) :
      display.family.fibre vertex.{u} :=
    cast (congrArg (fun base : largeBase.{u}.At 0 => display.family.fibre base) point.property) point.val.2
  have injective : Function.Injective payload := by
    rintro ⟨⟨first, a⟩, left⟩ ⟨⟨next, b⟩, right⟩ equal
    change first = vertex at left
    change next = vertex at right
    cases left
    cases right
    exact Subtype.ext (congrArg (Sigma.mk vertex) equal)
  exact no_small_monic_fibre unit monic (display.family.fibre vertex) payload injective

open SignatureNativeRelativeKanCompletion (completed free)
open SignatureNativeRelativeKanBoxContinuity (BoxSupport)
open SignatureNativePrefixRecursiveCellTower.Ordinal.FromStage.Relative (baseMap baseMap_monic)
open PrincipalMatching

/-- The genuine transfinite completion keeps the first attached
    carrier by its actual ordinal colimit leg. -/
def completionFirst (A : Context.{u}) :
    Move (firstStage (unitSeed A)).after (free (unitSeed A)).carrier :=
  (baseMap (SupportOrdinal.least (Support := BoxSupport.{u})) (completed (unitSeed A))).after

theorem completionFirst_mono (A : Context.{u}) : Mono (completionFirst A).val :=
  (baseMap_monic (SupportOrdinal.least (Support := BoxSupport.{u})) (completed (unitSeed A))).2

/-- The actual relative Kan completion of the small unit seed over
    this fixed large base has a fibre too large for the old universe. -/
theorem completed_not_small (S : Type u)
    (reduce : Fibre (free (unitSeed largeBase.{u})).carrier vertex.{u} → S)
    (injective : Function.Injective reduce) : False :=
  no_small_monic_fibre (completionFirst largeBase.{u}) (completionFirst_mono largeBase.{u}) S reduce injective

end LargeBase

end
end NatCubical.Glue.Sections.SignatureNativeRelativeKanBoxSmallness
