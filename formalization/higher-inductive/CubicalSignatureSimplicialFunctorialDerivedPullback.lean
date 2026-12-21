import CubicalSignatureSimplicialFunctorialHornCompletion
import CubicalSignatureSimplicialRightProperInversion

namespace NatCubical.Glue.Sections.SignatureSimplicialFunctorialDerivedPullback

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Inverse)
open GuardedCarrierReflection (composeInverse)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialKanHomotopyCategory (complete unit)
open SignatureSimplicialFunctorialHornCompletion (Move completeStrict completeStrict_reads strictCompletion)
open SignatureSimplicialDependentSections (pullback left right pullMap baseChangeKan)
open SignatureSimplicialNamedHomotopyFibre (targetInverse)
open SignatureSimplicialFibrantReduction (nativeRealization)
open SignatureSimplicialHornCompletion (stages right_kan left_lifts factorizes)
open SignatureSimplicialHornGridAttachment (basicProducts)
open SignatureSimplicialFibrantTests (composeKan)
open SignatureSimplicialKanFibreInvariant (mapFibre realizedMapFibre)
open SignatureSimplicialRightProperInversion (realizedPullInverted realizedForgetBase)

universe u

noncomputable section

structure Cospan where
  source : Simplicial.{u}
  base : Simplicial.{u}
  parameter : Simplicial.{u}
  projection : Simplicial.Map source base
  argument : Simplicial.Map parameter base

structure Change (X Y : Cospan.{u}) where
  source : Simplicial.Map X.source Y.source
  base : Simplicial.Map X.base Y.base
  parameter : Simplicial.Map X.parameter Y.parameter
  sourceReads : source.thenMap Y.projection = X.projection.thenMap base
  parameterReads : parameter.thenMap Y.argument = X.argument.thenMap base

namespace Change

variable {X Y Z : Cospan.{u}}

theorem ext {f g : Change X Y}
    (source : f.source = g.source) (base : f.base = g.base) (parameter : f.parameter = g.parameter) : f = g := by
  cases f
  cases g
  cases source
  cases base
  cases parameter
  rfl

def identity (X : Cospan.{u}) : Change X X :=
  ⟨Simplicial.Map.identity X.source, Simplicial.Map.identity X.base,
    Simplicial.Map.identity X.parameter, rfl, rfl⟩

def thenDo (f : Change X Y) (g : Change Y Z) : Change X Z where
  source := f.source.thenMap g.source
  base := f.base.thenMap g.base
  parameter := f.parameter.thenMap g.parameter
  sourceReads :=
    (congrArg f.source.thenMap g.sourceReads).trans (congrArg (·.thenMap g.base) f.sourceReads)
  parameterReads :=
    (congrArg f.parameter.thenMap g.parameterReads).trans (congrArg (·.thenMap g.base) f.parameterReads)

end Change

def diagrams : SortCategory.{u+1,u} where
  Obj := Cospan
  Hom := Change
  id := Change.identity
  thenDo := Change.thenDo
  id_then _ := Change.ext rfl rfl rfl
  then_id _ := Change.ext rfl rfl rfl
  assoc _ _ _ := Change.ext rfl rfl rfl

abbrev strict (X : Cospan.{u}) := pullback X.projection X.argument
abbrev completedLeg (X : Cospan.{u}) := completeStrict X.projection
abbrev factorUnit (X : Cospan.{u}) := SignatureSimplicialHornCompletion.left (completedLeg X)
abbrev factored (X : Cospan.{u}) := SignatureSimplicialHornCompletion.right (completedLeg X)
abbrev atBase (X : Cospan.{u}) := completeStrict X.argument
abbrev resolved (X : Cospan.{u}) := pullback (factored X) (atBase X)

def resolvedKan (X : Cospan.{u}) : SignatureSimplicialHorn.Kan (Simplicial.point (resolved X)) :=
  composeKan _ _ (baseChangeKan (factored X) (atBase X) (right_kan (completedLeg X)))
    (Classical.choice (complete X.parameter).property)

variable {X Y Z : Cospan.{u}} (f : Change X Y)

def strictMap : Simplicial.Map (strict X) (strict Y) where
  apply x := ⟨(f.source.apply x.val.1, f.parameter.apply x.val.2),
    (congrArg (fun m => m.apply x.val.1) f.sourceReads).trans
      ((congrArg f.base.apply x.property).trans (congrArg (fun m => m.apply x.val.2) f.parameterReads).symm)⟩
  natural a x := Subtype.ext (Prod.ext (f.source.natural a x.val.1) (f.parameter.natural a x.val.2))

private def factorChange :
    Move (X := stages (completedLeg X) 0) (Y := stages (completedLeg Y) 0) (completeStrict f.base) :=
  ⟨completeStrict f.source, (strictCompletion.map_comp f.source Y.projection).symm.trans
    ((congrArg completeStrict f.sourceReads).trans (strictCompletion.map_comp X.projection f.base))⟩

abbrev factorMap := SignatureSimplicialFunctorialHornCompletion.map (factorChange f)

theorem factorMap_over : (factorMap f).thenMap (factored Y) = (factored X).thenMap (completeStrict f.base) :=
  SignatureSimplicialFunctorialHornCompletion.map_right (factorChange f)

theorem factorMap_unit : (factorUnit X).thenMap (factorMap f) = (completeStrict f.source).thenMap (factorUnit Y) :=
  SignatureSimplicialFunctorialHornCompletion.map_left (factorChange f)

theorem parameter_over : (completeStrict f.parameter).thenMap (atBase Y) = (atBase X).thenMap (completeStrict f.base) :=
  (strictCompletion.map_comp f.parameter Y.argument).symm.trans
    ((congrArg completeStrict f.parameterReads).trans (strictCompletion.map_comp X.argument f.base))

def resolvedMap : Simplicial.Map (resolved X) (resolved Y) where
  apply x := ⟨((factorMap f).apply x.val.1, (completeStrict f.parameter).apply x.val.2),
    (congrArg (fun m => m.apply x.val.1) (factorMap_over f)).trans
      ((congrArg (completeStrict f.base).apply x.property).trans
        (congrArg (fun m => m.apply x.val.2) (parameter_over f)).symm)⟩
  natural a x := Subtype.ext (Prod.ext ((factorMap f).natural a x.val.1)
    ((completeStrict f.parameter).natural a x.val.2))

theorem resolvedMap_id (X : Cospan.{u}) : resolvedMap (Change.identity X) = Simplicial.Map.identity (resolved X) := by
  apply Simplicial.Map.ext
  intro n x
  have first : factorMap (Change.identity X) = Simplicial.Map.identity _ :=
    (SignatureSimplicialFunctorialHornCompletion.map_congr (g := Move.identity (stages (completedLeg X) 0))
      (strictCompletion.map_id X.base) (strictCompletion.map_id X.source)).trans
      (SignatureSimplicialFunctorialHornCompletion.map_identity (completedLeg X))
  exact Subtype.ext (Prod.ext
    (congrArg (fun m => m.apply x.val.1) first)
    (congrArg (fun m => m.apply x.val.2) (strictCompletion.map_id X.parameter)))

theorem resolvedMap_comp (g : Change Y Z) :
    resolvedMap (f.thenDo g) = (resolvedMap f).thenMap (resolvedMap g) := by
  have maps : factorMap (f.thenDo g) = (factorMap f).thenMap (factorMap g) :=
    (SignatureSimplicialFunctorialHornCompletion.map_congr
      (f := factorChange (f.thenDo g)) (g := (factorChange f).thenDo (factorChange g))
      (strictCompletion.map_comp f.base g.base) (strictCompletion.map_comp f.source g.source)).trans
      (SignatureSimplicialFunctorialHornCompletion.map_comp _ _)
  exact Simplicial.Map.ext fun x => Subtype.ext (Prod.ext (congrArg (fun m => m.apply x.val.1) maps)
    (congrArg (fun m => m.apply x.val.2) (strictCompletion.map_comp f.parameter g.parameter)))

def strictFunctor : Functor diagrams.{u} Simplicial.category.{u} where
  obj := strict
  map := strictMap
  map_id _ := rfl
  map_comp _ _ := rfl

def resolvedFunctor : Functor diagrams.{u} SignatureSimplicialKanHomotopyCategory.simplicial.{u} where
  obj X := ⟨resolved X, ⟨resolvedKan X⟩⟩
  map := resolvedMap
  map_id := resolvedMap_id
  map_comp := resolvedMap_comp

/-- The strict cospan contributes both of its original coordinates
    to the completed pullback. -/
def intoResolved (X : Cospan.{u}) : Simplicial.Map (strict X) (resolved X) where
  apply x := ⟨((factorUnit X).apply ((unit X.source).apply x.val.1), (unit X.parameter).apply x.val.2),
    (congrArg (fun m => m.apply ((unit X.source).apply x.val.1)) (factorizes (completedLeg X))).trans
      ((congrArg (fun m => m.apply x.val.1) (completeStrict_reads X.projection)).trans
        ((congrArg (unit X.base).apply x.property).trans
          (congrArg (fun m => m.apply x.val.2) (completeStrict_reads X.argument)).symm))⟩
  natural a x := Subtype.ext (Prod.ext (((unit X.source).thenMap (factorUnit X)).natural a x.val.1)
    ((unit X.parameter).natural a x.val.2))

theorem intoResolved_natural :
    (intoResolved X).thenMap (resolvedMap f) = (strictMap f).thenMap (intoResolved Y) :=
  Simplicial.Map.ext fun x => Subtype.ext (Prod.ext
    ((congrArg (fun m => m.apply ((unit X.source).apply x.val.1)) (factorMap_unit f)).trans
      (congrArg (fun m => (factorUnit Y).apply (m.apply x.val.1)) (completeStrict_reads f.source)))
    (congrArg (fun m => m.apply x.val.2) (completeStrict_reads f.parameter)))

/-- The strict comparison embeds all original simplices. Both of its
    coordinates are successive original horn-stage inclusions. -/
theorem intoResolved_injective (X : Cospan.{u}) (n : Nat) :
    Function.Injective ((intoResolved X).apply (n := n)) := by
  intro x y same
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · exact SignatureSimplicialHornCompletion.left_injective (Simplicial.point X.source) n
      (SignatureSimplicialHornCompletion.left_injective (completedLeg X) n
        (congrArg (fun p => p.val.1) same))
  · exact SignatureSimplicialHornCompletion.left_injective (Simplicial.point X.parameter) n
      (congrArg (fun p => p.val.2) same)

section Invariance

private abbrev eval := nativeRealization.functor

private def strictCompletionInverse {A B : Simplicial.{u}} (g : Simplicial.Map A B)
    (inverted : Inverse (eval.map g)) : Inverse (eval.map (completeStrict g)) := by
  have reads := (eval.map_comp g (unit B)).symm.trans
    ((congrArg eval.map (completeStrict_reads g).symm).trans (eval.map_comp (unit A) (completeStrict g)))
  exact GuardedCarrierReflection.InvertibleSquare.bottom reads (targetInverse (Y := A)) (targetInverse (Y := B)) inverted

private def factorUnitInverse (X : Cospan.{u}) : Inverse (eval.map (factorUnit X)) :=
  SignatureSimplicialCompletionInversion.inverseFromLifts (factorUnit X) basicProducts
    (fun test witness => left_lifts (completedLeg X) test (Classical.choice witness))

/-- If the original left leg of the cospan is inverted, projection
    from the resolved pullback to its completed parameter is inverted. -/
def resolvedProjectionInverse (X : Cospan.{u}) (inverted : Inverse (eval.map X.projection)) :
    Inverse (eval.map (right (factored X) (atBase X))) := by
  let q := factored X
  let take := factorUnit X
  let K := SignatureSimplicialKanHomotopyCategory.category
  have squares : K.thenDo (eval.map (completedLeg X)) (K.id _) = K.thenDo (eval.map take) (eval.map q) :=
    (K.then_id _).trans
      ((congrArg eval.map (factorizes (completedLeg X)).symm).trans
        (eval.map_comp take q))
  have weak := GuardedCarrierReflection.InvertibleSquare.bottom squares (factorUnitInverse X)
    ⟨_, K.id_then _, K.id_then _⟩ (strictCompletionInverse X.projection inverted)
  have good : SignatureSimplicialTrivialExtension.Trivial q := fun {_ _} i mono =>
    SignatureSimplicialFibrationRecognition.trivialOfInverted q (right_kan (completedLeg X)) weak i mono
  exact SignatureSimplicialTrivialInversion.inverseInRealization (right q (atBase X)) nativeRealization
    (SignatureSimplicialTrivialExtension.pullbackTrivial q (atBase X) good)

private def factorInverseOf (inverted : Inverse (eval.map f.source)) : Inverse (eval.map (factorMap f)) := by
  have reads := (eval.map_comp (completeStrict f.source) (factorUnit Y)).symm.trans
    ((congrArg eval.map (factorMap_unit f).symm).trans (eval.map_comp (factorUnit X) (factorMap f)))
  exact GuardedCarrierReflection.InvertibleSquare.bottom reads
    (factorUnitInverse X) (factorUnitInverse Y) (strictCompletionInverse f.source inverted)

private abbrev intermediate := pullback (factored Y) (completeStrict f.base)

private def intoIntermediate :
    Simplicial.Map (SignatureSimplicialHornCompletion.replaced (completedLeg X)) (intermediate f) where
  apply x := ⟨((factorMap f).apply x, (factored X).apply x), congrArg (fun m => m.apply x) (factorMap_over f)⟩
  natural a x := Subtype.ext (Prod.ext ((factorMap f).natural a x) ((factored X).natural a x))

private def intermediateInverse (sourceWeak : Inverse (eval.map f.source)) (baseWeak : Inverse (eval.map f.base)) :
    Inverse (eval.map (intoIntermediate f)) := by
  let forget := left (factored Y) (completeStrict f.base)
  have downstairs := realizedForgetBase (factored Y) (completeStrict f.base) (right_kan (completedLeg Y))
    (strictCompletionInverse f.base baseWeak)
  have whole : Inverse (eval.map ((intoIntermediate f).thenMap forget)) := factorInverseOf f sourceWeak
  let K := SignatureSimplicialKanHomotopyCategory.category
  have reads := (eval.map_comp (intoIntermediate f) forget).symm.trans (K.then_id (eval.map ((intoIntermediate f).thenMap forget))).symm
  exact GuardedCarrierReflection.InvertibleSquare.top reads whole downstairs
    ⟨_, K.id_then _, K.id_then _⟩

private abbrev middleProjection := right (factored Y) (completeStrict f.base)

private def flatten :
    Simplicial.Map (pullback (middleProjection f) (atBase X)) (pullback (factored Y) ((atBase X).thenMap (completeStrict f.base))) where
  apply x := ⟨(x.val.1.val.1, x.val.2),
    x.val.1.property.trans (congrArg (completeStrict f.base).apply x.property)⟩
  natural _ _ := rfl

private def unflatten :
    Simplicial.Map (pullback (factored Y) ((atBase X).thenMap (completeStrict f.base))) (pullback (middleProjection f) (atBase X)) where
  apply x := ⟨(⟨(x.val.1, (atBase X).apply x.val.2), x.property⟩, x.val.2), rfl⟩
  natural a x := Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl ((atBase X).natural a x.val.2))) rfl)

private def flattenInverse : Inverse (eval.map (flatten f)) :=
  nativeRealization.strictInverse (flatten f) (unflatten f)
    (Simplicial.Map.ext fun x => Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl x.property.symm)) rfl)) rfl

private abbrev alongParam :=
  pullMap (factored Y) (completeStrict f.parameter) (parameter_over f)

set_option maxHeartbeats 1600000 in
/-- Objectwise inverted maps of strict cospans induce an inverse on
    their functorially chosen Kan homotopy pullbacks. The first change
    is between fibrations over the same base, and the last is the
    actual base change of the completed right leg. -/
def resolvedInverse (sourceWeak : Inverse (eval.map f.source))
    (baseWeak : Inverse (eval.map f.base)) (parameterWeak : Inverse (eval.map f.parameter)) :
    Inverse (eval.map (resolvedMap f)) := by
  let changeFirst := mapFibre (atBase X) (intoIntermediate f) (q := middleProjection f) (p := factored X) rfl
  have first : Inverse (eval.map changeFirst) :=
    realizedMapFibre (intoIntermediate f) (q := middleProjection f) (p := factored X) rfl (atBase X)
      (right_kan (completedLeg X))
      (baseChangeKan (factored Y) (completeStrict f.base) (right_kan (completedLeg Y)))
      (intermediateInverse f sourceWeak baseWeak)
  have last : Inverse (eval.map (alongParam f)) :=
    realizedPullInverted (factored Y) (completeStrict f.parameter) (parameter_over f)
      (right_kan (completedLeg Y)) (strictCompletionInverse f.parameter parameterWeak)
  have reads : changeFirst.thenMap ((flatten f).thenMap (alongParam f)) = resolvedMap f := rfl
  exact reads ▸ nativeRealization.composed first (nativeRealization.composed (flattenInverse f) last)

end Invariance
end
end NatCubical.Glue.Sections.SignatureSimplicialFunctorialDerivedPullback
