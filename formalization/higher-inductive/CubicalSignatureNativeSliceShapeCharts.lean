import CubicalSignatureNativeGeneratedCompiledTower
import CubicalSignatureNativePrefixExactExpressions

namespace NatCubical.Glue.Sections.SignatureNativeSliceShapeCharts

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism external)
open SignatureNativePrefixArityLimits (product productLift productProjection pullback left right)
open SignatureNativePrefixExactExpressions (Generated)
open SignatureNativePrefixRecursiveCellTower (Object Move Endofunctor)
open SignatureNativePrefixRawArityMonos (constantArity productArity Comparison compatible)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixGuardedEndpoints (Rule)
open SignatureNativeGeneratedCompiledTower (ArityChart)
open SignatureNativeCompiledAttachmentTower (rawSeed)
open SignatureNativePrefixRecursiveFixedGuards (Parameter)
open SignatureNativePrefixRelativeMapSpaces (Product)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}} {carrier : Functor C (SignatureNativeDependentSorts.category B)}
  {P : Paths carrier} {D : Shape P} {X : C.Obj}

/-- The actual evaluated written shape at a seed, compared over its
    independently declared result shape. -/
structure SliceShapeChart {S : Shape P} (result : Morphism S D) (seed : Object (D.space X))
    (raw : Endofunctor (D.space X)) where
  cells : Iso (S.space X) (raw.obj seed).total
  result : cells.forward.thenMap (raw.obj seed).project = result.map X

namespace SliceShapeChart

variable {S : Shape P} {native : Morphism S D} {seed : Object (D.space X)}
  {raw : Endofunctor (D.space X)} (chart : SliceShapeChart native seed raw)

theorem backward_result : chart.cells.backward.thenMap (native.map X) = (raw.obj seed).project := by
  apply Map.equal_of_apply_eq
  intro d point
  exact (congrArg (fun map => map.apply (chart.cells.backward.apply point)) chart.result).symm.trans
    (congrArg (raw.obj seed).project.apply (chart.cells.forward_backward point))

/-- Retain the original parameter map, including every external clock
    coordinate, on the same result-preserving chart. -/
def Profile {K : Context.{u}} (original : Morphism S (external P K)) (chosen : Parameter raw K) : Prop :=
  chart.cells.forward.thenMap (chosen.map seed) = original.map X


/-- Freeze a written shape at the original model as a constant raw
    arity, retaining the actual evaluated result map. -/
def fixedArity {S : Shape P} (native : Morphism S D) : Endofunctor (D.space X) :=
  constantArity ⟨S.space X, native.map X⟩

def fixedChart {S : Shape P} (native : Morphism S D) (seed : Object (D.space X)) :
    SliceShapeChart native seed (fixedArity (X := X) native) :=
  ⟨⟨Map.identityMap _, Map.identityMap _, fun _ => rfl, fun _ => rfl⟩, rfl⟩

/-- A composed slice chart with its exact parameter comparison is the
    chart required by the guarded compiler. -/
def toArityChart {entry : Endpoint D} {motion : Motions entry} (rule : Rule entry motion)
    {raw : Endofunctor (D.space X)} (parameter : Parameter raw rule.profile)
    (cells : SliceShapeChart rule.result (rawSeed (entry := entry) X) raw)
    (profile : cells.Profile rule.parameter parameter) :
    ArityChart rule X parameter :=
  ⟨cells.cells, cells.result, profile⟩

end SliceShapeChart

section Products

variable {J : Type u} {part : J → Shape P} (indices : ∀ j, Morphism (part j) D)

private def diagonal (J : Type u) (D : Shape P) : Morphism D (product fun _ : J => D) :=
  productLift (fun _ : J => D) fun _ => Morphism.id D

private abbrev namedResults : Morphism (product part) (product fun _ : J => D) :=
  productLift (fun _ : J => D) fun j => (productProjection part j).thenMap (indices j)

/-- The slice product retains an independent actual result. Each
    original coordinate is constrained to that result, also when the
    index type is empty. -/
def sliceProduct : Shape P := pullback (diagonal J D) (namedResults indices)

def productResult : Morphism (sliceProduct indices) D :=
  left (diagonal J D) (namedResults indices)

def productCoordinate (j : J) : Morphism (sliceProduct indices) (part j) :=
  (right (diagonal J D) (namedResults indices)).thenMap (productProjection part j)

theorem productCoordinate_result (j : J) :
    (productCoordinate indices j).thenMap (indices j) = productResult indices :=
  Morphism.ext (funext fun _ => Map.equal_of_apply_eq fun point => congrFun point.property j)

/-- A product of actual generated expressions is constructed using the
    dependent common-result compatibility of their result maps. -/
def generatedProduct (common : Generated P D) (children : ∀ j, Generated P (part j)) :
    Generated P (sliceProduct indices) :=
  .compatible (diagonal J D) (namedResults indices) common (.products part children)
    (.products (fun _ : J => D) fun _ => common)

variable {seed : Object (D.space X)} {raw : J → Endofunctor (D.space X)}
  (charts : ∀ j, SliceShapeChart (indices j) seed (raw j))

def rawProductCoordinate (j : J) : Move ((productArity raw).obj seed) ((raw j).obj seed) :=
  ⟨⟨fun point => point.val.2 j, fun _ _ => rfl⟩, Map.equal_of_apply_eq fun point => point.property j⟩

/-- The component readings identify the entire generated raw
    product with the typed common-result product. -/
def productChart : SliceShapeChart (productResult indices) seed (productArity raw) where
  cells := {
    forward := ⟨fun point => ⟨(point.val.1, fun j => (charts j).cells.forward.apply (point.val.2 j)),
      fun j => (congrArg (fun map => map.apply (point.val.2 j)) (charts j).result).trans (congrFun point.property j)⟩,
      fun point sub => Subtype.ext (Prod.ext rfl (funext fun j => (charts j).cells.forward.natural (point.val.2 j) sub))⟩
    backward := ⟨fun point => ⟨(point.val.1, fun j => (charts j).cells.backward.apply (point.val.2 j)),
      funext fun j => (congrArg (fun map => map.apply (point.val.2 j)) (charts j).backward_result).trans (point.property j)⟩,
      fun point sub => Subtype.ext (Prod.ext rfl (funext fun j => (charts j).cells.backward.natural (point.val.2 j) sub))⟩
    backward_forward point := Subtype.ext (Prod.ext rfl (funext fun j => (charts j).cells.backward_forward (point.val.2 j)))
    forward_backward point := Subtype.ext (Prod.ext rfl (funext fun j => (charts j).cells.forward_backward (point.val.2 j))) }
  result := rfl

theorem productChart_coordinate (j : J) :
    (productChart indices charts).cells.forward.thenMap (rawProductCoordinate (seed := seed) j).val =
      ((productCoordinate indices j).map X).thenMap (charts j).cells.forward := rfl

end Products

section Compatibility

variable {L R E : Shape P} (leftMap : Morphism L E) (rightMap : Morphism R E)
  (leftResult : Morphism L D) (rightResult : Morphism R D) (commonResult : Morphism E D)

abbrev compatibleResult : Morphism (pullback leftMap rightMap) D :=
  (left leftMap rightMap).thenMap leftResult

/-- Compatibility keeps the right result as well whenever both actual
    native comparison maps preserve the independently written result. -/
theorem compatible_right_result (atLeft : leftMap.thenMap commonResult = leftResult)
    (atRight : rightMap.thenMap commonResult = rightResult) :
    (right leftMap rightMap).thenMap rightResult = compatibleResult leftMap rightMap leftResult := by
  rw [← atLeft, ← atRight]
  apply Morphism.ext
  funext model
  exact Map.equal_of_apply_eq fun point => congrArg (commonResult.map model).apply point.property

variable {seed : Object (D.space X)} {F G H : Endofunctor (D.space X)}
  (leftChart : SliceShapeChart leftResult seed F) (rightChart : SliceShapeChart rightResult seed G)
  (commonChart : SliceShapeChart commonResult seed H)
  (first : Comparison F H) (next : Comparison G H)

/-- The raw comparison reads the original native comparison at the actual
    checked common shape, pointwise in every generalized probe. -/
def ComparisonChart {S : Shape P} {result : Morphism S D} {raw : Endofunctor (D.space X)}
    {commonResult : Morphism E D}
    (commonChart : SliceShapeChart commonResult seed H)
    (actual : Morphism S E) (chart : SliceShapeChart result seed raw) (move : Comparison raw H) : Prop :=
  chart.cells.forward.thenMap (move.value seed).val = (actual.map X).thenMap commonChart.cells.forward

private theorem comparison_backward {S : Shape P} {result : Morphism S D} {raw : Endofunctor (D.space X)}
    (actual : Morphism S E) (chart : SliceShapeChart result seed raw) (move : Comparison raw H)
    (reads : ComparisonChart commonChart actual chart move) :
    chart.cells.backward.thenMap (actual.map X) = (move.value seed).val.thenMap commonChart.cells.backward := by
  apply Map.equal_of_apply_eq
  intro d point
  have observed := (congrArg (fun map => map.apply (chart.cells.backward.apply point)) reads).symm.trans
    (congrArg (move.value seed).val.apply (chart.cells.forward_backward point))
  exact (commonChart.cells.backward_forward ((actual.map X).apply (chart.cells.backward.apply point))).symm.trans
    (congrArg commonChart.cells.backward.apply observed)

def rawCompatibleLeft : Move ((compatible first next).obj seed) (F.obj seed) :=
  ⟨⟨fun point => point.val.1, fun _ _ => rfl⟩, rfl⟩

def rawCompatibleRight : Move ((compatible first next).obj seed) (G.obj seed) where
  val := ⟨fun point => point.val.2, fun _ _ => rfl⟩
  property := Map.equal_of_apply_eq fun point =>
    (congrArg (fun map => map.apply point.val.2) (next.value seed).property).symm.trans
      ((congrArg (H.obj seed).project.apply point.property).trans
        (congrArg (fun map => map.apply point.val.1) (first.value seed).property))

variable (leftReads : ComparisonChart commonChart leftMap leftChart first)
  (rightReads : ComparisonChart commonChart rightMap rightChart next)

/-- The native and raw pullbacks name the same generalized compatible
    pair, with both comparisons through the actual dependent common
    shape and no independent pair chart. -/
def compatibleChart : SliceShapeChart (compatibleResult leftMap rightMap leftResult) seed (compatible first next) where
  cells := {
    forward := ⟨fun point => ⟨(leftChart.cells.forward.apply point.val.1, rightChart.cells.forward.apply point.val.2),
      (congrArg (fun map => map.apply point.val.2) rightReads).trans
        ((congrArg commonChart.cells.forward.apply point.property).trans
          (congrArg (fun map => map.apply point.val.1) leftReads).symm)⟩,
      fun point sub => Subtype.ext (Prod.ext (leftChart.cells.forward.natural point.val.1 sub)
        (rightChart.cells.forward.natural point.val.2 sub))⟩
    backward := ⟨fun point => ⟨(leftChart.cells.backward.apply point.val.1, rightChart.cells.backward.apply point.val.2),
      (congrArg (fun map => map.apply point.val.2) (comparison_backward (commonResult := commonResult) (commonChart := commonChart)
        (actual := rightMap) (chart := rightChart) (move := next) (reads := rightReads))).trans
        ((congrArg commonChart.cells.backward.apply point.property).trans
          (congrArg (fun map => map.apply point.val.1) (comparison_backward (commonResult := commonResult) (commonChart := commonChart)
            (actual := leftMap) (chart := leftChart) (move := first) (reads := leftReads))).symm)⟩,
      fun point sub => Subtype.ext (Prod.ext (leftChart.cells.backward.natural point.val.1 sub)
        (rightChart.cells.backward.natural point.val.2 sub))⟩
    backward_forward point := Subtype.ext (Prod.ext (leftChart.cells.backward_forward point.val.1)
      (rightChart.cells.backward_forward point.val.2))
    forward_backward point := Subtype.ext (Prod.ext (leftChart.cells.forward_backward point.val.1)
      (rightChart.cells.forward_backward point.val.2)) }
  result := Map.equal_of_apply_eq fun point => congrArg (fun map => map.apply point.val.1) leftChart.result

theorem compatibleChart_left :
    (compatibleChart (leftMap := leftMap) (rightMap := rightMap) (leftResult := leftResult)
      (rightResult := rightResult) (commonResult := commonResult) (leftChart := leftChart) (rightChart := rightChart)
      (commonChart := commonChart) (first := first) (next := next) (leftReads := leftReads) (rightReads := rightReads)).cells.forward.thenMap (rawCompatibleLeft (seed := seed) first next).val =
    ((left leftMap rightMap).map X).thenMap leftChart.cells.forward := rfl

theorem compatibleChart_right :
    (compatibleChart (leftMap := leftMap) (rightMap := rightMap) (leftResult := leftResult)
      (rightResult := rightResult) (commonResult := commonResult) (leftChart := leftChart) (rightChart := rightChart)
      (commonChart := commonChart) (first := first) (next := next) (leftReads := leftReads) (rightReads := rightReads)).cells.forward.thenMap (rawCompatibleRight (seed := seed) first next).val =
    ((right leftMap rightMap).map X).thenMap rightChart.cells.forward := rfl

end Compatibility

section Profiles

variable {S : Shape P}

/-- Product of the original, independently written external parameters. -/
def profileProduct {J : Type u} (part : J → Context.{u}) : Context.{u} where
  At d := ∀ j, (part j).At d
  restrict value sub j := (part j).restrict (value j) sub
  identity value := funext fun j => (part j).identity (value j)
  compose value first next := funext fun j => (part j).compose (value j) first next
  congruent value _ _ same := funext fun j => (part j).congruent (value j) same

private def collectProfiles {J : Type u} {K : J → Context.{u}}
    (parameters : ∀ j, Morphism S (external P (K j))) :
    Morphism S (external P (profileProduct K)) where
  map X := ⟨fun point j => ((parameters j).map X).apply point, fun point sub =>
    funext fun j => ((parameters j).map X).natural point sub⟩
  natural f := Map.equal_of_apply_eq fun point =>
    funext fun j => congrArg (fun map => map.apply point) ((parameters j).natural f)
  preserves f := Map.equal_of_apply_eq fun point =>
    funext fun j => congrArg (fun map => map.apply point) ((parameters j).preserves f)

variable {J : Type u} {part : J → Shape P} {K : J → Context.{u}}
  (indices : ∀ j, Morphism (part j) D)
  (native : ∀ j, Morphism (part j) (external P (K j)))
  {raw : J → Endofunctor (D.space X)}

def productProfiles : Morphism (sliceProduct indices) (external P (profileProduct K)) :=
  collectProfiles fun j => (productCoordinate indices j).thenMap (native j)

def productParameter (parameters : ∀ j, Parameter (raw j) (K j)) :
    Parameter (productArity raw) (profileProduct K) where
  map model := ⟨fun point j => ((parameters j).map model).apply (point.val.2 j), fun point sub =>
    funext fun j => ((parameters j).map model).natural (point.val.2 j) sub⟩
  natural f := Map.equal_of_apply_eq fun point =>
    funext fun j => congrArg (fun map => map.apply (point.val.2 j)) ((parameters j).natural f)

variable {seed : Object (D.space X)} (charts : ∀ j, SliceShapeChart (indices j) seed (raw j))
  (parameters : ∀ j, Parameter (raw j) (K j))

/-- Every original clock is compared by its own component chart. -/
theorem productChart_profile (reads : ∀ j, (charts j).Profile (native j) (parameters j)) :
    (productChart indices charts).Profile (productProfiles indices native) (productParameter parameters) :=
  Map.equal_of_apply_eq fun point =>
    funext fun j => congrArg (fun map => map.apply (point.val.2 j)) (reads j)

end Profiles

section CompatibleProfiles

variable {S : Shape P} {K N : Context.{u}}

private def pairProfiles (first : Morphism S (external P K)) (next : Morphism S (external P N)) :
    Morphism S (external P (Product K N)) where
  map X := ⟨fun point => ((first.map X).apply point, (next.map X).apply point), fun point sub =>
    Prod.ext ((first.map X).natural point sub) ((next.map X).natural point sub)⟩
  natural f := Map.equal_of_apply_eq fun point =>
    Prod.ext (congrArg (fun map => map.apply point) (first.natural f))
      (congrArg (fun map => map.apply point) (next.natural f))
  preserves f := Map.equal_of_apply_eq fun point =>
    Prod.ext (congrArg (fun map => map.apply point) (first.preserves f))
      (congrArg (fun map => map.apply point) (next.preserves f))

variable {L R E : Shape P} (leftMap : Morphism L E) (rightMap : Morphism R E)
  {leftResult : Morphism L D} {rightResult : Morphism R D} {commonResult : Morphism E D}
  {seed : Object (D.space X)} {F G H : Endofunctor (D.space X)}
  (first : Comparison F H) (next : Comparison G H)
  (leftProfile : Morphism L (external P K)) (rightProfile : Morphism R (external P N))
  (leftParameter : Parameter F K) (rightParameter : Parameter G N)

def compatibleProfiles : Morphism (pullback leftMap rightMap) (external P (Product K N)) :=
  pairProfiles ((left leftMap rightMap).thenMap leftProfile) ((right leftMap rightMap).thenMap rightProfile)

def compatibleParameter : Parameter (compatible first next) (Product K N) where
  map model := ⟨fun point => ((leftParameter.map model).apply point.val.1, (rightParameter.map model).apply point.val.2),
    fun point sub => Prod.ext ((leftParameter.map model).natural point.val.1 sub) ((rightParameter.map model).natural point.val.2 sub)⟩
  natural f := Map.equal_of_apply_eq fun point =>
    Prod.ext (congrArg (fun map => map.apply point.val.1) (leftParameter.natural f))
      (congrArg (fun map => map.apply point.val.2) (rightParameter.natural f))

variable (leftChart : SliceShapeChart leftResult seed F) (rightChart : SliceShapeChart rightResult seed G)
  (commonChart : SliceShapeChart commonResult seed H)
  (leftReads : ComparisonChart commonChart leftMap leftChart first)
  (rightReads : ComparisonChart commonChart rightMap rightChart next)

/-- The actual compatible pair retains both original external profiles. -/
theorem compatibleChart_profile
    (retainedLeft : leftChart.Profile leftProfile leftParameter) (retainedRight : rightChart.Profile rightProfile rightParameter) :
    (compatibleChart (leftMap := leftMap) (rightMap := rightMap) (leftResult := leftResult)
      (rightResult := rightResult) (commonResult := commonResult) (leftChart := leftChart) (rightChart := rightChart)
      (commonChart := commonChart) (first := first) (next := next) (leftReads := leftReads) (rightReads := rightReads)).Profile
      (compatibleProfiles leftMap rightMap leftProfile rightProfile)
      (compatibleParameter first next leftParameter rightParameter) :=
  Map.equal_of_apply_eq fun point =>
    Prod.ext (congrArg (fun map => map.apply point.val.1) retainedLeft)
      (congrArg (fun map => map.apply point.val.2) retainedRight)

end CompatibleProfiles

end
end NatCubical.Glue.Sections.SignatureNativeSliceShapeCharts
