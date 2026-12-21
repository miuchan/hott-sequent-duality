import CubicalSignatureNativeIteratedPathInputTests
import CubicalSignatureNativeGuardedJointMatching

namespace NatCubical.Glue.Sections.SignatureNativeMarkedPathInputRules

open SignatureIdentityCompiler (Context)
open SignatureNativeDependentSorts (Model Arrow Marked matchingMap)
open SignatureNativePathInputRule (rule endpointPair pairIndex pairEnd Clock)
open SignatureNativePrefixPaths (native)
open SignatureNativePrefixExpressions (fromNative fromNativeMap projection Morphism)
open SignatureNativeGuardedCellRoofRectification (jointTarget JointPoint)
open SignatureNativeGuardedJointMatching (forgetLeft forgetLeftUniform forgetRight forgetRightUniform)
open SignatureNativePrefixRelativeInputUniformity (identityUniform)
open SignatureNativeVerticalPathTests (arityChart arityChart_move)
open SignatureNativeIteratedPathInputTests (fixedProductUniform)
open SignatureNativePrefixGuardUniformity (guardUniform)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators
  (UniformFillers)

universe u

noncomputable section

variable {B : Context.{u}} {X Y : Model B} (f : Arrow X Y)

private abbrev sourcePair := (endpointPair B).space X
private abbrev targetPair := (endpointPair B).space Y
private abbrev first := Arrow.id X
private abbrev later := (first (X := X)).thenMap f
private abbrev indexedPair := f.index.value.pullback ((pairIndex B).map Y)

private def into : Map (sourcePair (X := X)) (jointTarget (first (X := X)) (first (X := X))) where
  apply point := ⟨X.projection.value.apply point.val.1, point.val.1, point.val.2, rfl, point.property.symm⟩
  natural point sub := JointPoint.ext _ _ (X.projection.value.natural point.val.1 sub) rfl rfl

private def back : Map (jointTarget (first (X := X)) (first (X := X))) (sourcePair (X := X)) where
  apply point := ⟨(point.left, point.right), point.rightAt.symm.trans point.leftAt⟩
  natural _ _ := Subtype.ext rfl

private def toPair : Map (jointTarget (later f) (later f)) (indexedPair f) where
  apply point := ⟨(⟨(point.left, point.right), point.rightAt.symm.trans point.leftAt⟩, point.index), point.leftAt⟩
  natural _ _ := Subtype.ext (Prod.ext (Subtype.ext rfl) rfl)

private def fromPair : Map (indexedPair f) (jointTarget (later f) (later f)) where
  apply point := ⟨point.val.2, point.val.1.val.1, point.val.1.val.2,
    point.property, point.property.trans point.val.1.property.symm⟩
  natural _ _ := JointPoint.ext _ _ rfl rfl rfl

private def movePair : Map (sourcePair (X := X)) (indexedPair f) where
  apply point := ⟨((endpointPair B).change f |>.apply point, X.projection.value.apply point.val.1), f.commutes_at point.val.1⟩
  natural point sub := Subtype.ext (Prod.ext (((endpointPair B).change f).natural point sub)
    (X.projection.value.natural point.val.1 sub))

/-- The actual pair of endpoints lifts independently through the same
    relative matching map at one chosen source index. -/
def endpointPairUniform (index : UniformFillers (over := f.index.value) Cofibrations.original)
    (matching : UniformFillers (over := matchingMap f) Cofibrations.original) :
    UniformFillers (over := (endpointPair B).change f) Cofibrations.original := by
  let lower := forgetLeft (first (X := X)) (first (X := X)) f
  let upper := forgetRight (later f) (first (X := X)) f
  let joint := (forgetLeftUniform (first (X := X)) (first (X := X)) f matching).compose
    (forgetRightUniform (later f) (first (X := X)) f matching)
  let names : UniformFillers (over := movePair f) Cofibrations.original :=
    UniformFillers.retract (larger := lower.thenMap upper) {
      intoDomain := into
      backDomain := back
      intoBase := fromPair f
      backBase := toPair f
      intoSquare _ := JointPoint.ext _ _ rfl rfl rfl
      backSquare point := Subtype.ext (Prod.ext (Subtype.ext rfl) point.leftAt.symm)
      domainCancel _ := Subtype.ext rfl
      baseCancel _ := Subtype.ext (Prod.ext (Subtype.ext rfl) rfl) } joint
  exact names.compose (index.pullback ((pairIndex B).map Y))

private theorem pairTyped (side : Bool) :
    (fromNativeMap (pairEnd B side)).thenMap (projection (native B)) = fromNativeMap (pairIndex B) := by
  cases side
  · rfl
  · exact Morphism.ext (funext fun _ => Map.equal_of_apply_eq fun point => point.property)

open BoundSides (CubeSub)
open SignatureNativePrefixIdentityInputs (identityArity write)
open SignatureNativePathInputExactness (VerticalPaths verticalEndpoint verticalEndpoint_over_at moveVertical)

private abbrev proofArity (B : Context.{u}) :=
  identityArity (projection (native B)) (fromNativeMap (pairIndex B)) (fun side => fromNativeMap (pairEnd B side))

private def proofUniform (index : UniformFillers (over := f.index.value) Cofibrations.original)
    (matching : UniformFillers (over := matchingMap f) Cofibrations.original) :
    UniformFillers (over := (proofArity B).change f) Cofibrations.original :=
  identityUniform (projection (native B)) f (fromNativeMap (pairIndex B))
    (fun side => fromNativeMap (pairEnd B side)) pairTyped (endpointPairUniform f index matching) matching

private def onlyProof (T : Model B) : Map ((proofArity B).space T) (VerticalPaths T) where
  apply point := ⟨(T.projection.value.apply point.val.1.val.1, point.val.2), congrFun point.property .index⟩
  natural point sub := Subtype.ext (Prod.ext (T.projection.value.natural point.val.1.val.1 sub) rfl)

private def bothEndpoints (T : Model B) : Map (VerticalPaths T) ((proofArity B).space T) where
  apply point :=
    let atEnd := fun side => (verticalEndpoint T.projection.value side).apply point
    let projected := verticalEndpoint_over_at T.projection.value point
    write (projection (native B)) (fromNativeMap (pairIndex B)) (fun side => fromNativeMap (pairEnd B side))
      ⟨⟨(atEnd false, atEnd true), (projected true).trans (projected false).symm⟩,
        point.val.2, fun side => by cases side <;> rfl,
        point.property.trans (congrArg (fun value => T.index.family.total.restrict value CubeSub.weaken) (projected false).symm)⟩
  natural point sub := Subtype.ext (Prod.ext
    (Subtype.ext (Prod.ext (Box.end_restrict (context := T.total.family.total) point.val.2 sub false)
      (Box.end_restrict (context := T.total.family.total) point.val.2 sub true))) rfl)

/-- The native marked map of the raw vertical path presheaf, without the clock. -/
def verticalUniform (index : UniformFillers (over := f.index.value) Cofibrations.original)
    (matching : UniformFillers (over := matchingMap f) Cofibrations.original) :
    UniformFillers (over := moveVertical f) Cofibrations.original :=
  UniformFillers.retract (larger := (proofArity B).change f) {
    intoDomain := bothEndpoints X
    backDomain := onlyProof X
    intoBase := bothEndpoints Y
    backBase := onlyProof Y
    intoSquare point := Subtype.ext (Prod.ext (Subtype.ext (Prod.ext
      (f.total.value.natural point.val.2 (CubeSub.close false)).symm
      (f.total.value.natural point.val.2 (CubeSub.close true)).symm)) rfl)
    backSquare point := Subtype.ext (Prod.ext (f.commutes_at point.val.1.val.1) rfl)
    domainCancel point := Subtype.ext (Prod.ext (verticalEndpoint_over_at X.projection.value point false) rfl)
    baseCancel point := Subtype.ext (Prod.ext (verticalEndpoint_over_at Y.projection.value point false) rfl) }
    (proofUniform f index matching)

/-- The first actual entire arity carries chosen uniform lifts along every native mark. -/
def firstArityUniform (marked : Marked f) : UniformFillers (over := (rule B).arity.change f) Cofibrations.original := by
  let normalized := fixedProductUniform Clock (verticalUniform f (Classical.choice marked.1) (Classical.choice marked.2))
  exact UniformFillers.retract (larger := SignatureNativePrefixRelativeMapSpaces.tensor
      (SignatureNativePathInputExactness.moveVertical f) (Map.identityMap Clock)) {
    intoDomain := (arityChart X).forward
    backDomain := (arityChart X).backward
    intoBase := (arityChart Y).forward
    backBase := (arityChart Y).backward
    intoSquare point := (congrArg (fun map => map.apply point) (arityChart_move f)).symm
    backSquare point := by
      have reads := congrArg (fun map => map.apply ((arityChart X).backward.apply point)) (arityChart_move f)
      have names := reads.trans (congrArg (SignatureNativePrefixRelativeMapSpaces.tensor
        (SignatureNativePathInputExactness.moveVertical f) (Map.identityMap Clock)).apply ((arityChart X).forward_backward point))
      exact ((arityChart Y).backward_forward ((rule B).arity.change f |>.apply ((arityChart X).backward.apply point))).symm.trans
        (congrArg (arityChart Y).backward.apply names)
    domainCancel := (arityChart X).backward_forward
    baseCancel := (arityChart Y).backward_forward } normalized

def firstGuardUniform (marked : Marked f) : UniformFillers (over := (rule B).arity.guardMap f) Cofibrations.original :=
  guardUniform (rule B).arity f (firstArityUniform f marked)

section Second

variable {S T : SignatureNativeGuardedCellModels.Model (rule B)} (g : SignatureNativeGuardedCellModels.Arrow S T)

def secondArityUniform (marked : Marked g.old) :
    UniformFillers (over := (SignatureNativeIteratedPathInput.rule B).arity.change g) Cofibrations.original :=
  SignatureNativeIteratedPathInputTests.arityUniform g (firstArityUniform g.old marked) (Classical.choice marked.2)

def secondGuardUniform (marked : Marked g.old) :
    UniformFillers (over := (SignatureNativeIteratedPathInput.rule B).arity.guardMap g) Cofibrations.original :=
  guardUniform (SignatureNativeIteratedPathInput.rule B).arity g (secondArityUniform g marked)

end Second
end
end NatCubical.Glue.Sections.SignatureNativeMarkedPathInputRules
