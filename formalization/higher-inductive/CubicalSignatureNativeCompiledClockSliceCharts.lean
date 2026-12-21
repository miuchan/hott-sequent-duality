import CubicalSignatureNativeSliceShapeCharts
import CubicalSignatureNativeCompiledVerticalTower

namespace NatCubical.Glue.Sections.SignatureNativeCompiledClockSliceCharts

open SignatureIdentityCompiler (Context)
open SignatureNativeDependentSorts (Model)
open SignatureNativeCompiledVerticalTower (paths entry)
open SignatureNativePrefixExpressions (Shape Morphism indices external)
open SignatureNativePrefixArityLimits (product productProjection productLift pullback)
open SignatureNativePrefixRecursiveCellTower (Object Move Endofunctor)
open SignatureNativePrefixRawArityMonos (vertical parameterArity constantArity Comparison compatible productArity)
open SignatureNativePrefixRecursiveFixedGuards (Parameter)
open SignatureNativeCompiledAttachmentTower (rawSeed)
open SignatureNativeGeneratedRawArities (Generated)
open SignatureNativeSliceShapeCharts
  (SliceShapeChart ComparisonChart compatibleChart compatibleResult compatibleProfiles compatibleParameter compatibleChart_profile
    sliceProduct productResult productCoordinate productChart productProfiles productParameter productChart_profile)
open SignatureNativePathInputRule (Clock)

universe u

noncomputable section

inductive FramePart : Type u
  | result
  | clock

inductive InputPart : Type u
  | vertical (tag : Bool)
  | frame

variable (B : Context.{u})

def frameParts : FramePart.{u} → Shape (paths B)
  | .result => indices (paths B)
  | .clock => external (paths B) Clock

abbrev frame : Shape (paths B) := product (frameParts B)

def frameResult : Morphism (frame B) (indices (paths B)) :=
  productProjection (frameParts B) .result

def frameClock : Morphism (frame B) (external (paths B) Clock) :=
  productProjection (frameParts B) .clock

/-- Read both the declared result and the independent full clock from
    an actual native written vertical input. -/
def stamp : Morphism (SignatureNativeCompiledVerticalTower.input B) (frame B) :=
  productLift (frameParts B) fun
    | .result => SignatureNativeCompiledVerticalTower.result B
    | .clock => SignatureNativeCompiledVerticalTower.parameter B

variable {B} (X : Model B)

abbrev index := X.index.family.total
abbrev seed := rawSeed (entry := entry B) X
abbrev row : Endofunctor (index X) := parameterArity vertical Clock
abbrev frameArity : Endofunctor (index X) :=
  constantArity ⟨(frame B).space X, (frameResult B).map X⟩

def verticalChart : SliceShapeChart (SignatureNativeCompiledVerticalTower.result B) (seed X) (row X) :=
  ⟨(SignatureNativeCompiledVerticalTower.firstChart X).cells,
    (SignatureNativeCompiledVerticalTower.firstChart X).result⟩

def frameChart : SliceShapeChart (frameResult B) (seed X) (frameArity X) :=
  SliceShapeChart.fixedChart (X := X) (frameResult B) (seed X)

def rowParameter : Parameter (row X) Clock :=
  SignatureNativePrefixRawArityMonos.parameter vertical Clock

def frameParameter : Parameter (frameArity X) Clock where
  map _ := (frameClock B).map X
  natural _ := rfl

theorem row_profile :
    (verticalChart X).Profile (SignatureNativeCompiledVerticalTower.parameter B) (rowParameter X) := rfl

theorem frame_profile : (frameChart X).Profile (frameClock B) (frameParameter X) := rfl

private def rawStampMap (carrier : Object (index X)) :
    Map ((row X).obj carrier).total ((frameArity X).obj carrier).total where
  apply point part := match part with
    | .result => ((row X).obj carrier).project.apply point
    | .clock => point.2
  natural point sub := funext fun part => match part with
    | .result => ((row X).obj carrier).project.natural point sub
    | .clock => rfl

def rawStamp : Comparison (row X) (frameArity X) where
  value carrier := ⟨rawStampMap X carrier, rfl⟩
  natural move := Subtype.ext (Map.equal_of_apply_eq fun point => funext fun part => match part with
    | .result => (congrArg (fun map => map.apply point) ((row X).map move).property).symm
    | .clock => rfl)

theorem stampChart : ComparisonChart (frameChart X) (stamp B) (verticalChart X) (rawStamp X) :=
  Map.equal_of_apply_eq fun point => funext fun part => match part with
    | .result => congrArg (fun map => map.apply point) (verticalChart X).result
    | .clock => rfl

abbrev sharedInput (B : Context.{u}) := pullback (stamp B) (stamp B)
abbrev sharedRaw := compatible (rawStamp X) (rawStamp X)

/-- Two actual paths can be compared over the entire frame. This
    compatibility holds both the declared result and the written
    clock fixed across their two readings. -/
def sharedChart : SliceShapeChart
    (compatibleResult (stamp B) (stamp B) (SignatureNativeCompiledVerticalTower.result B))
    (seed X) (sharedRaw X) :=
  compatibleChart (stamp B) (stamp B) (SignatureNativeCompiledVerticalTower.result B)
    (SignatureNativeCompiledVerticalTower.result B) (frameResult B)
    (verticalChart X) (verticalChart X) (frameChart X) (rawStamp X) (rawStamp X) (stampChart X) (stampChart X)

theorem shared_clock {d : Nat} (point : ((sharedInput B).space X).At d) :
    ((SignatureNativeCompiledVerticalTower.parameter B).map X).apply point.val.1 =
      ((SignatureNativeCompiledVerticalTower.parameter B).map X).apply point.val.2 :=
  (congrFun point.property FramePart.clock).symm

theorem shared_profile :
    (sharedChart X).Profile
      (compatibleProfiles (stamp B) (stamp B) (SignatureNativeCompiledVerticalTower.parameter B)
        (SignatureNativeCompiledVerticalTower.parameter B))
      (compatibleParameter (D := indices (paths B)) (X := X) (rawStamp X) (rawStamp X) (rowParameter X) (rowParameter X)) :=
  compatibleChart_profile (D := indices (paths B)) (X := X) (stamp B) (stamp B) (rawStamp X) (rawStamp X)
    (SignatureNativeCompiledVerticalTower.parameter B) (SignatureNativeCompiledVerticalTower.parameter B)
    (rowParameter X) (rowParameter X) (verticalChart X) (verticalChart X) (frameChart X)
    (stampChart X) (stampChart X) (row_profile X) (row_profile X)

variable (B)

def parts : InputPart.{u} → Shape (paths B)
  | .vertical _ => SignatureNativeCompiledVerticalTower.input B
  | .frame => frame B

def results : ∀ part, Morphism (parts B part) (indices (paths B))
  | .vertical _ => SignatureNativeCompiledVerticalTower.result B
  | .frame => frameResult B

def profiles : ∀ part, Morphism (parts B part) (external (paths B) Clock)
  | .vertical _ => SignatureNativeCompiledVerticalTower.parameter B
  | .frame => frameClock B

variable {B}

def partArities : InputPart.{u} → Endofunctor (index X)
  | .vertical _ => row X
  | .frame => frameArity X

def partCharts : ∀ part, SliceShapeChart (results B part) (seed X) (partArities X part)
  | .vertical _ => verticalChart X
  | .frame => frameChart X

def partParameters : ∀ part, Parameter (partArities X part) Clock
  | .vertical _ => rowParameter X
  | .frame => frameParameter X

theorem part_profiles (part : InputPart.{u}) :
    (partCharts X part).Profile (profiles B part) (partParameters X part) := by
  cases part with
  | vertical _ => exact row_profile X
  | frame => exact frame_profile X

/-- Two independent vertical inputs and an independent index/clock
    frame form one actual product over the declared result. -/
def mixedChart : SliceShapeChart (productResult (results B)) (seed X) (productArity (partArities X)) :=
  productChart (results B) (partCharts X)

theorem mixed_profiles :
    (mixedChart X).Profile (productProfiles (results B) (profiles B)) (productParameter (partParameters X)) :=
  productChart_profile (results B) (profiles B) (partCharts X) (partParameters X) (part_profiles X)


section Recipes

open SignatureNativePrefixArityContinuity (finiteBound)
open PrincipalMatching (DirectedStages)

private def rowRecipe : Generated (row X) :=
  .parameter .path Clock

def sharedRecipe : Generated (sharedRaw X) :=
  .compare (rawStamp X) (rawStamp X) (rowRecipe X) (rowRecipe X)
    (.fixed ⟨(frame B).space X, (frameResult B).map X⟩)

theorem sharedBounds {I : DirectedStages.{u}} : (sharedRecipe X).Bounds I :=
  ⟨True.intro, True.intro, True.intro⟩

def partRecipes : ∀ part, Generated (partArities X part)
  | .vertical _ => rowRecipe X
  | .frame => .fixed ⟨(frame B).space X, (frameResult B).map X⟩

def mixedRecipe : Generated (productArity (partArities X)) :=
  .product (partArities X) (partRecipes X)

private def positions (i : Fin 3) : InputPart.{u} :=
  if i.val = 0 then .vertical false else if i.val = 1 then .vertical true else .frame

private theorem positions_cover (part : InputPart.{u}) : ∃ i, positions i = part := by
  cases part with
  | vertical tag =>
    cases tag with
    | false => exact ⟨0, rfl⟩
    | true => exact ⟨1, rfl⟩
  | frame => exact ⟨2, rfl⟩

theorem mixedBounds {I : DirectedStages.{u}} : (mixedRecipe X).Bounds I :=
  ⟨finiteBound positions positions_cover, fun part => by cases part <;> exact True.intro⟩

end Recipes

section NativeRecipes

open SignatureNativePrefixExpressions (fromNative fromNativeMap)

private def frameGenerated (B : Context.{u}) :
    SignatureNativePrefixExactExpressions.Generated (paths B) (frame B) :=
  .products (frameParts B) fun
    | .result => .index
    | .clock => .fixed Clock

private def pairGenerated (B : Context.{u}) :
    SignatureNativePrefixExactExpressions.Generated (paths B) (fromNative (SignatureNativePathInputRule.endpointPair B)) :=
  .compatible (fromNativeMap (SignatureNativeArityMotions.projection B))
    (fromNativeMap (SignatureNativeArityMotions.projection B)) .total .total .index

private def verticalGenerated (B : Context.{u}) :
    SignatureNativePrefixExactExpressions.Generated (paths B) (SignatureNativeCompiledVerticalTower.input B) :=
  .products (fun part => fromNative (SignatureNativePathInputRule.argumentShapes B part)) fun
    | .identity => .compatible
      (fromNativeMap (SignatureNativeArityRelativeIdentities.prescribed
        (SignatureNativePathInputRule.pairIndex B) (SignatureNativePathInputRule.pairEnd B)))
      (fromNativeMap (SignatureNativeArityRelativeIdentities.observed (SignatureNativeArityMotions.projection B)))
      (pairGenerated B) (.paths .total)
      (.products (fun part => fromNative (SignatureNativeArityRelativeIdentities.requestShapes
        (SignatureNativeArityMotions.totals B) (SignatureNativeArityMotions.indices B) part)) fun
        | .endpoint _ => .total
        | .index => .paths .index)
    | .clock => .fixed Clock

def sharedGenerated (B : Context.{u}) :
    SignatureNativePrefixExactExpressions.Generated (paths B) (sharedInput B) :=
  .compatible (stamp B) (stamp B) (verticalGenerated B) (verticalGenerated B) (frameGenerated B)

def mixedGenerated (B : Context.{u}) :
    SignatureNativePrefixExactExpressions.Generated (paths B) (sliceProduct (results B)) :=
  SignatureNativeSliceShapeCharts.generatedProduct (results B) .index fun
    | .vertical _ => verticalGenerated B
    | .frame => frameGenerated B

end NativeRecipes

end
end NatCubical.Glue.Sections.SignatureNativeCompiledClockSliceCharts
