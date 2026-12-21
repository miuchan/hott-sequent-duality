import CubicalSignatureNativeGuardedRealizationInputs
import CubicalSignatureNativeGuardedRealizationComparison
import CubicalSignatureMixedRealization

namespace NatCubical.Glue.Sections.SignatureNativeGuardedMixedRealization

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixEndpointTotals (total)
open SignatureNativePrefixEndpointPathNames (Naming)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixGuardedEndpoints (Rule Model TerminalFibres roofFunctor)
open SignatureNativePrefixUniverseModels (matchingMap)
open SignatureNativePrefixCodeLineEndpointPaths (interpretedArrow)
open SignatureNativeGuardedReedyChoiceFibres (EarlierMarked earlierRead)
open SignatureNativeGuardedChoiceProjection (stationaryFunctor Strict includeStrict)
open SignatureNativeGuardedReedyRoofComparison (completedProjection strictComparison)
open SignatureNativePrefixPathSquareAction (Square)
open SignatureNativeGeneratedPathSquares (Compatible)
open SignatureNativeRoofResolutionGeometry (Geometry)
open SignatureNativeSmallAttachmentRoofRealizationComparison (NerveEquivalence)
open SignatureNativeGuardedRealizationInputs
open SignatureNativeGuardedRealizationComparison (bridgeInverse bridgeInverse_over_marked)
open SignatureSimplicialRealization (Simplicial Realization)
open SignatureMixedRealization (Mixed MixedRealization)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Inverse Functor)
open GuardedCarrierReflection (composeInverse)
open RoofNerves
open BrownDenominators (UniformFillers ContractedFibres)

universe u v w

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {D : Shape P.paths} {entry : Endpoint D} {motion : Motions entry}
  {rule : Rule entry motion} (source target : Model rule) (names : Naming entry motion)
  (terminal : TerminalFibres rule P.terminal.obj) (base : P.Supported D) (support : EndpointSupport P entry)

def full : Mixed.{u+1} where
  grade := Full source target
  restrict := fullOrdinal source target
  ident _ := Map.equal_of_apply_eq fun simplex => Nerve.restrict_id simplex
  comp a b := Map.equal_of_apply_eq fun simplex => Nerve.restrict_comp simplex b a

def marked : Mixed.{u+1} where
  grade := Marked source target names terminal base support
  restrict := markedOrdinal source target names terminal base support
  ident _ := Map.equal_of_apply_eq fun simplex => Nerve.restrict_id simplex
  comp a b := Map.equal_of_apply_eq fun simplex => Nerve.restrict_comp simplex b a

def synchronized : Mixed.{u+1} where
  grade := Completed source target
  restrict := completedOrdinal source target
  ident _ := Map.equal_of_apply_eq fun point => Sigma.ext (Nerve.restrict_id point.1)
    (by cases Nerve.restrict_id point.1; exact heq_of_eq (Subtype.ext (Nerve.restrict_id point.2.val)))
  comp a b := Map.equal_of_apply_eq fun point => Sigma.ext (Nerve.restrict_comp point.1 b a)
    (by cases Nerve.restrict_comp point.1 b a; exact heq_of_eq (Subtype.ext (Nerve.restrict_comp point.2.val b a)))

abbrev earlier := Mixed.constant (Simplicial.nerve (SignatureNativeGuardedChoiceProjection.Earlier source target))
abbrev markedEarlier := Mixed.constant (Simplicial.nerve (EarlierMarked source target))

def projection : Mixed.Map (full source target) (earlier source target) :=
  ⟨projectEarlier source target, projectEarlier_ordinal source target⟩

def includeOld : Mixed.Map (markedEarlier source target) (earlier source target) :=
  Mixed.constantMap (Simplicial.nerveMap (earlierRead source target))

def includeMarked : Mixed.Map (marked source target names terminal base support) (full source target) :=
  ⟨includeGuarded source target names terminal base support, includeGuarded_ordinal source target names terminal base support⟩

def synchronizedProjection : Mixed.Map (synchronized source target) (markedEarlier source target) :=
  ⟨projectCompleted source target, projectCompleted_ordinal source target⟩

def liftMarked : Mixed.Map (marked source target names terminal base support) (synchronized source target) :=
  ⟨completeGuarded source target names terminal base support, completeGuarded_ordinal source target names terminal base support⟩

def readSynchronized : Mixed.Map (synchronized source target) (full source target) :=
  ⟨readCompleted source target, readCompleted_ordinal source target⟩

def stationaryOld : Mixed.Map (earlier source target) (earlier source target) :=
  Mixed.constantMap (Simplicial.nerveMap (stationaryFunctor source target))

theorem readSynchronized_projects : (readSynchronized source target).thenMap (projection source target) =
    (synchronizedProjection source target).thenMap ((includeOld source target).thenMap (stationaryOld source target)) :=
  Mixed.Map.ext (readCompleted_projects source target)

/-- Both endpoints of the original stationary graph homotopy now
    compare actual maps of mixed diagrams. -/
def onGuarded : Mixed.Homotopy (includeMarked source target names terminal base support)
    ((liftMarked source target names terminal base support).thenMap (readSynchronized source target)) where
  level rank := {
    value := fun point time => (compared source target names terminal base support time).apply point
    zero := fun {n} point => congrArg (fun map => map.apply (d := rank) point)
      (compared_zero source target names terminal base support n)
    one := fun {n} point => congrArg (fun map => map.apply (d := rank) point)
      (compared_one source target names terminal base support n)
    natural := fun shape point time => congrArg (fun map => map.apply (d := rank) point)
      (compared_ordinal source target names terminal base support shape time) }
  cubes point time sub := (compared source target names terminal base support time).natural point sub

/-- The earlier stationary graph uses cubically constant time and
    commutes with every original cubical probe. -/
def onEarlier : Mixed.Homotopy (Mixed.Map.identity (earlier source target)) (stationaryOld source target) where
  level _ := Simplicial.nerveHomotopy (earlierHomotopy source target)
  cubes _ _ _ := rfl

abbrev strict := Mixed.constant (Simplicial.nerve (Strict source target))

def strictInclusion : Mixed.Map (strict source target) (full source target) where
  grade := (includeStrict source target).nerveMap
  natural a := ((includeStrict source target).nerveMap_ordinal a).symm

def forgetStrict : Mixed.Map (strict source target) (earlier source target) :=
  Mixed.constantMap (Simplicial.nerveMap (roofFunctor source target))

/-- At every original rank the mixed projection reads exactly the old
    roof of a strict guarded roof, with no new representatives. -/
theorem strict_projects : (strictInclusion source target).thenMap (projection source target) = forgetStrict source target := rfl

section Realization

variable {T : SortCategory.{v,w}} {simplicial : Realization.{u+1,v,w} T}
  (eval : MixedRealization simplicial)

def realizeEquivalence {A B : SortCategory.{u+1,u+1}} {f : Functor A B} (equiv : NerveEquivalence f) :
    Inverse (simplicial.functor.map (Simplicial.nerveMap f)) where
  inv := simplicial.functor.map (Simplicial.nerveMap equiv.back)
  forward_inv := (simplicial.functor.map_comp _ _).symm.trans
    ((simplicial.nerveZigzag equiv.before).trans (simplicial.functor.map_id _))
  inv_forward := (simplicial.functor.map_comp _ _).symm.trans
    ((simplicial.nerveZigzag equiv.after).trans (simplicial.functor.map_id _))

variable (geometry : Geometry P)
  (input : ∀ {X Y U V : P.models.Obj} {f : P.models.Hom X Y} {g : P.models.Hom U V} (square : Square P f g),
    Compatible f g square.target (geometry.square.map square) rule.input)
  (resultSquare : ∀ {X Y U V : P.models.Obj} {f : P.models.Hom X Y} {g : P.models.Hom U V} (square : Square P f g),
    Compatible f g square.target (geometry.square.map square) (total entry motion))

/-- The original rankwise strict comparison gives an inverse for the
    evaluated inclusion of the strict diagram. -/
def strictInclusionInverse : Inverse (eval.both.map (strictInclusion source target)) :=
  eval.columns (strictInclusion source target) fun rank =>
    realizeEquivalence (strictComparison source target names base support geometry input resultSquare rank)

variable (output : ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y), P.Marked f →
    UniformFillers (over := matchingMap (interpretedArrow entry f)) Cofibrations.original)
  (result : ContractedFibres (entry.family target.old).family.projection)

def synchronizedInverse : Inverse (eval.both.map (synchronizedProjection source target)) :=
  eval.rows (synchronizedProjection source target) fun n =>
    eval.contract (completedProjection source target names base support output result n)

theorem evaluated_hg : T.thenDo (eval.both.map (liftMarked source target names terminal base support))
    (eval.both.map (readSynchronized source target)) = eval.both.map (includeMarked source target names terminal base support) :=
  (eval.both.map_comp _ _).symm.trans (eval.homotopy (onGuarded source target names terminal base support)).symm

theorem evaluated_ph : T.thenDo (eval.both.map (readSynchronized source target)) (eval.both.map (projection source target)) =
    T.thenDo (eval.both.map (synchronizedProjection source target)) (eval.both.map (includeOld source target)) := by
  let E := eval.both
  have station : E.map (stationaryOld source target) = T.id (E.obj (earlier source target)) :=
    ((eval.homotopy (onEarlier source target)).symm).trans (E.map_id _)
  exact (E.map_comp _ _).symm.trans
    ((congrArg E.map (readSynchronized_projects source target)).trans
      ((E.map_comp _ _).trans (congrArg (T.thenDo (E.map (synchronizedProjection source target)))
        ((E.map_comp _ _).trans ((congrArg (T.thenDo (E.map (includeOld source target))) station).trans
          (T.then_id _))))))

/-- The inverting evaluation provides an explicit inverse for the
    actual full guarded projection, with an exact read over the marked base. -/
def projectionInverse
    (guarded : Inverse (eval.both.map (includeMarked source target names terminal base support)))
    (older : Inverse (eval.both.map (includeOld source target))) :
    Inverse (eval.both.map (projection source target)) :=
  bridgeInverse (evaluated_hg source target names terminal base support eval) (evaluated_ph source target eval)
    guarded older (synchronizedInverse source target names base support eval output result)

theorem inverse_over_marked
    (guarded : Inverse (eval.both.map (includeMarked source target names terminal base support)))
    (older : Inverse (eval.both.map (includeOld source target))) :
    T.thenDo (eval.both.map (includeOld source target))
      (projectionInverse source target names terminal base support eval output result guarded older).inv =
    T.thenDo (synchronizedInverse source target names base support eval output result).inv
      (eval.both.map (readSynchronized source target)) :=
  bridgeInverse_over_marked (evaluated_hg source target names terminal base support eval)
    (evaluated_ph source target eval) guarded older (synchronizedInverse source target names base support eval output result)

/-- Compose the actual comparison inverse with the original strict
    inclusion to recover inversion of the evaluated old-roof functor. -/
def forgetStrictInverse
    (guarded : Inverse (eval.both.map (includeMarked source target names terminal base support)))
    (older : Inverse (eval.both.map (includeOld source target))) :
    Inverse (eval.both.map (forgetStrict source target)) :=
  ((eval.both.map_comp _ _).symm.trans (congrArg eval.both.map (strict_projects source target))) ▸
    composeInverse (strictInclusionInverse source target names base support eval geometry input resultSquare)
      (projectionInverse source target names terminal base support eval output result guarded older)

/-- The actual ordinary strict nerve comparison follows by conjugacy
    with the realization of the same cubically constant diagrams. -/
def forgetNerveInverse
    (guarded : Inverse (eval.both.map (includeMarked source target names terminal base support)))
    (older : Inverse (eval.both.map (includeOld source target))) :
    Inverse (simplicial.functor.map (Simplicial.nerveMap (roofFunctor source target))) :=
  eval.constantMapInverse (Simplicial.nerveMap (roofFunctor source target))
    (forgetStrictInverse source target names terminal base support eval geometry input resultSquare output result guarded older)

end Realization

end
end NatCubical.Glue.Sections.SignatureNativeGuardedMixedRealization
