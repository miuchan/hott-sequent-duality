import CubicalSignatureNativePrefixTwoGuardPathCompatibility
import CubicalSignatureNativeCompatibilityWeakEquivalenceObstruction
import CubicalSignatureNativePrefixGeneratedUniformity
import CubicalSignatureNativePathInputExactness


namespace NatCubical.Glue.Sections.SignatureNativePrefixSignedGuardCompatibilityExample

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeCompatibilityWeakEquivalenceObstruction
  (declaration endpoint compatibility sourceModel targetModel collapse collapse_marked source_empty target_inhabited)
open SignatureNativePrefixExpressions (Shape Morphism external totals projection)
open SignatureNativePrefixArityLimits (product productProjection left)
open SignatureNativePrefixRuleCompilation (guardShape guardInclusion compile)
open SignatureNativePrefixPathCompatibility (parts request observe withPath withPathUniform)
open SignatureNativePrefixTwoGuardPathCompatibility (Both Strict includeBoth marked combinedIso)
open SignatureNativePrefixCompatibleUniformity (productUniform)
open SignatureNativePrefixGeneratedUniformity (Native)
open SignatureNativePrefixTestArities (Tests)
open SignatureNativePrefixPathCompatibilityTests (Laws)
open SignatureNativePathInputRule
  (ArgumentPart Clock evaluateCube evaluateCube_natural evaluateCube_map evaluateCube_motion evaluateCube_endpoint)
open SignatureNativePrefixSignedClockSystems (single single_holds)
open RelativeMapHomotopy (endPosition)
open SignatureNativePrefixRelativeMapSpaces (Product fst snd)
open SignatureNativeGuardedCellFilling (faceContext pullFace)
open SignatureNativePrefixSignedCornerCharts (meet)
open SignatureNativePrefixGuardUniformity (shapeUniform)
open SignatureNativeGuardedCellModels (Model Arrow)
open SignatureNativePathInputExactness (Vertical)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators
  (UniformFillers)

noncomputable section

private abbrev P : SignatureNativePrefixPaths.Paths declaration.next.carrier := fun f => declaration.next.paths f

private def fields : ArgumentPart.{0} → Shape P
  | .identity => totals P
  | .clock => external P Clock.{0}

/-- Each operand has its own actual native member and its own written clock. -/
abbrev operand := product fields

def profile : Morphism operand (external P Clock.{0}) := productProjection fields .clock

private def resultIndex : Morphism operand (SignatureNativePrefixExpressions.indices P) :=
  (productProjection fields .identity).thenMap (projection P)

/-- The endpoint term reads the actual earlier constructor at this
    operand's evaluated native index. -/
def value (side : Bool) : Morphism operand (totals P) := resultIndex.thenMap (endpoint side)

abbrev writtenOperand (side : Bool) := guardShape operand profile (single side)

abbrev literal := Strict (value false) (value true) profile profile (single false) (single true)

abbrev fullPath := withPath (value false) (value true)

abbrev guardedPath := Both (value false) (value true) profile profile (single false) (single true)

/-- The added lower and upper faces do not turn the incompatible
    earlier native constructor outputs into strictly equal values. -/
theorem literal_empty {d : Nat} (point : (literal.space sourceModel).At d) : False :=
  source_empty (show (compatibility.space sourceModel).At d from
    ⟨((resultIndex.map sourceModel).apply point.val.1.val, (resultIndex.map sourceModel).apply point.val.2.val), point.property⟩)

private def targetValue (d : Nat) : ((totals P).space targetModel).At d :=
  ((endpoint false).map targetModel).apply (target_inhabited d).val.1

private def targetOperand (d : Nat) (side : Bool) : (operand.space targetModel).At d
  | .identity => targetValue d
  | .clock => ⟨endPosition side⟩

private def targetGuarded (d : Nat) (side : Bool) : ((writtenOperand side).space targetModel).At d :=
  ⟨targetOperand d side, (single_holds.{0} side ⟨endPosition side⟩).mpr rfl⟩

/-- The marked collapse identifies the two outputs, with both distinct
    written clock faces still present at every degree. -/
def literalTarget (d : Nat) : (literal.space targetModel).At d :=
  ⟨(targetGuarded d false, targetGuarded d true), rfl⟩

private def totalUniform : UniformFillers (over := (totals P).change collapse) Cofibrations.original :=
  let base := Native.ofMarked collapse (declaration.next.coreMarked collapse_marked)
  base.relative.compose (base.index.pullback (declaration.next.carrier.obj targetModel).projection.value)

private def operandUniform : UniformFillers (over := operand.change collapse) Cofibrations.original :=
  productUniform fields collapse fun
    | .identity => totalUniform
    | .clock => UniformFillers.identity _ Cofibrations.original

/-- All original-face choices for the whole common path lift. -/
def fullUniform : UniformFillers (over := fullPath.change collapse) Cofibrations.original :=
  withPathUniform (value false) (value true) collapse operandUniform operandUniform totalUniform

/-- The repaired comparison also lifts both actual endpoint guards at once. -/
def guardedUniform : UniformFillers (over := guardedPath.change collapse) Cofibrations.original :=
  marked (value false) (value true) profile profile (single false) (single true) collapse
    operandUniform operandUniform totalUniform

private def targetPath (d : Nat) : (guardedPath.space targetModel).At d :=
  ((includeBoth (value false) (value true) profile profile (single false) (single true)).map targetModel).apply (literalTarget d)

private def noWall (d : Nat) : Partial (guardedPath.space sourceModel) (Extent.empty d) where
  value _ visible := (Extent.empty_elim visible).elim
  natural _ _ visible _ := (Extent.empty_elim visible).elim
  congruent _ visible _ := (Extent.empty_elim visible).elim

private def filled (d : Nat) := guardedUniform.lifts (Extent.empty d) (Extent.empty_allowed d)
  (targetPath d) (noWall d) (fun _ visible => (Extent.empty_elim visible).elim)

/-- A genuine source cube above the old strict target, at both original
    signed operand clocks and with a complete comparison witness. -/
def sourcePoint (d : Nat) : (guardedPath.space sourceModel).At d := (filled d).value

theorem sourcePoint_target (d : Nat) : (guardedPath.change collapse).apply (sourcePoint d) = targetPath d :=
  (filled d).over

theorem sourcePoint_left (d : Nat) : (((sourcePoint d).val.1 ⟨true⟩).val .clock).down = endPosition false :=
  (single_holds false _).mp ((sourcePoint d).val.1 ⟨true⟩).property

theorem sourcePoint_right (d : Nat) : (((sourcePoint d).val.1 ⟨false⟩).val .clock).down = endPosition true :=
  (single_holds true _).mp ((sourcePoint d).val.1 ⟨false⟩).property

/-- The new source's common witness is genuinely moving. A constant
    witness would give the original strict pair on the same two guards. -/
theorem sourcePoint_nonconstant (d : Nat) (value : ((totals P).space sourceModel).At d) :
    (sourcePoint d).val.2 ≠ ((totals P).space sourceModel).restrict value CubeSub.weaken := by
  intro same
  let chosen := sourcePoint d
  let common := (totals P).space sourceModel
  have named (side : Bool) : common.restrict chosen.val.2 (CubeSub.close side) = value :=
    (congrArg (fun line => common.restrict line (CubeSub.close side)) same).trans (restrict_weaken_close common value side)
  have lower := (congrFun chosen.property ⟨false⟩).symm.trans (named false)
  have upper := (congrFun chosen.property ⟨true⟩).symm.trans (named true)
  exact literal_empty ⟨(chosen.val.1 ⟨true⟩, chosen.val.1 ⟨false⟩), lower.trans upper.symm⟩


private theorem index_unique {d : Nat}
    (first next : ((SignatureNativePrefixExpressions.indices P).space sourceModel).At d) : first = next := by
  rcases first with ⟨⟨⟩, ⟨⟩⟩
  rcases next with ⟨⟨⟩, ⟨⟩⟩
  rfl

/-- In this example the whole chosen witness lies in the original
    fixed-index fibre. The stored native line is the nonconstant one. -/
def sourceVertical (d : Nat) : (Vertical ((projection P).map sourceModel)).At d :=
  let point := sourcePoint d
  ⟨((resultIndex.map sourceModel).apply (point.val.1 ⟨true⟩).val, point.val.2), index_unique _ _⟩

theorem sourceVertical_reads (d : Nat) : (sourceVertical d).val.2 = (sourcePoint d).val.2 := rfl

/-- The raw strict comparison misses its literal double-guarded target. -/
theorem strict_misses : ¬ ∃ point : (literal.space sourceModel).At 0,
    (literal.change collapse).apply point = literalTarget 0 := by
  rintro ⟨point, _⟩
  exact literal_empty point


section Compile

private abbrev pairRequest := request (value false) (value true)
private abbrev endReads := observe (totals P)
private abbrev pairInput := left pairRequest endReads
private abbrev leftInput := pairInput.thenMap (productProjection (parts operand operand) ⟨true⟩)
private abbrev rightInput := pairInput.thenMap (productProjection (parts operand operand) ⟨false⟩)

private abbrev lowClock := leftInput.thenMap profile
private abbrev highClock := rightInput.thenMap profile

/-- The two independent written signs are read from the actual two operands. -/
def clocks : Morphism fullPath (external P (Product Clock.{0} Clock.{0})) where
  map X := ⟨fun point => ((lowClock.map X).apply point, (highClock.map X).apply point),
    fun point sub => Prod.ext ((lowClock.map X).natural point sub) ((highClock.map X).natural point sub)⟩
  natural _ := Map.equal_of_apply_eq fun _ => rfl
  preserves _ := Map.equal_of_apply_eq fun _ => rfl

private abbrev bothSigns := meet (pullFace (single false) (fst Clock.{0} Clock.{0}))
  (pullFace (single true) (snd Clock.{0} Clock.{0}))

/-- Interpret the actual moving comparison at the clock supplied by the
    left operand. This is a natural section on the full arity, before
    imposing either of the two signed predicates. -/
def evaluatePath : Morphism fullPath (totals P) where
  map X := ⟨fun point => evaluateCube ((totals P).space X) point.val.2 ((lowClock.map X).apply point).down,
    fun point sub => evaluateCube_natural ((totals P).space X) point.val.2 ((lowClock.map X).apply point).down sub⟩
  natural f := Map.equal_of_apply_eq fun point =>
    evaluateCube_map ((totals P).change f) point.val.2 ((lowClock.map _).apply point).down
  preserves f := Map.equal_of_apply_eq fun point =>
    (evaluateCube_motion ((totals P).motion f) point.val.2 ((lowClock.map _).apply point).down).symm

private abbrev guardInput := guardInclusion fullPath clocks bothSigns
private abbrev writtenBoundary := guardInput.thenMap (rightInput.thenMap (value true))
private abbrev writtenIndex := evaluatePath.thenMap (projection P)

/-- At the actual signed corner, evaluation reads the right operand's
    declared endpoint, with the original common path unchanged. -/
theorem evaluate_guard (X : declaration.next.models.Obj) :
    (guardInput.map X).thenMap (evaluatePath.map X) = writtenBoundary.map X := by
  apply Map.equal_of_apply_eq
  intro d point
  have lowerClock : ((lowClock.map X).apply point.val).down = endPosition false :=
    (single_holds false _).mp point.property.1
  have read := (evaluateCube_endpoint ((totals P).space X) point.val.val.2 false).trans
    (congrFun point.val.property ⟨false⟩)
  exact (congrArg (evaluateCube ((totals P).space X) point.val.val.2) lowerClock).trans read

/-- The repaired arity and double signed guard form a literal native
    guarded declaration, with actual original chosen boundary at its index. -/
def rule := compile fullPath clocks bothSigns writtenIndex writtenBoundary fun X =>
  congrArg (fun map => map.thenMap ((projection P).map X)) (evaluate_guard X).symm

/-- The compiled guard is exactly the earlier two-operand guarded
    pullback, with no change to the named whole path. -/
def compiledGuard (X : declaration.next.models.Obj) :
    PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps.Iso
      (guardedPath.space X) (faceContext (rule.arity.face X)) :=
  combinedIso (value false) (value true) profile profile (single false) (single true) X

/-- Each earlier model has the actual evaluation operation of the new
    rule. In particular the moving collapse admits a strict extension. -/
def interpreted (X : declaration.next.models.Obj) : Model rule where
  old := X
  value := evaluatePath.map X
  over := rfl
  onBoundary := evaluate_guard X

def interpretedCollapse : Arrow (interpreted sourceModel) (interpreted targetModel) where
  old := collapse
  preserves := evaluatePath.natural collapse

/-- The actual compiled arity and its actual written guard both lift
    original faces along the chosen earlier collapse. -/
def compiledGuardUniform : UniformFillers (over := rule.arity.guardMap collapse) Cofibrations.original :=
  shapeUniform fullPath clocks bothSigns collapse fullUniform

end Compile

variable {test : Tests.{0}} (laws : Laws test)

include laws in
/-- The original-face test implies actual test weakness for both the
    entire repaired arity and its double-guarded restriction. -/
theorem repaired_tests : test.weak (fullPath.change collapse) ∧ test.weak (guardedPath.change collapse) :=
  ⟨laws.uniformWeak _ fullUniform, laws.uniformWeak _ guardedUniform⟩

include laws in
theorem compiled_tests : test.weak (rule.arity.change collapse) ∧ test.weak (rule.arity.guardMap collapse) :=
  ⟨laws.uniformWeak _ fullUniform, laws.uniformWeak _ compiledGuardUniform⟩

/-- Ambient tests which detect the empty-component obstruction reject
    the strict raw comparison of the very same guarded operands. -/
theorem strict_not_weak (detects : ∀ {A B : Context.{0}} (f : Map A B), test.weak f → Nonempty (B.At 0) → Nonempty (A.At 0)) :
    ¬ test.weak (literal.change collapse) := fun weak => by
  obtain ⟨point⟩ := detects (literal.change collapse) weak ⟨literalTarget 0⟩
  exact literal_empty point

end
end NatCubical.Glue.Sections.SignatureNativePrefixSignedGuardCompatibilityExample
