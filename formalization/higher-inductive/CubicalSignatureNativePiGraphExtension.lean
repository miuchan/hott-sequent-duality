import CubicalSignatureNativePiClockComparison

namespace NatCubical.Glue.Sections.SignatureNativePiGraphExtension

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePiClockComparison (GraphFunctions GraphArguments clockLower productMotionWithSection productMotionWithSection_graphOn)
open SmallDisplayedProducts (fibrant presentation encodeMap encodeMap_decodeMap)
open DependentProduct (ArgumentSection compactMapWithSection)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths
  (paths constant applyPaths)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)

universe u

noncomputable section

variable {R A : Context.{u}} {W : Fibrant.{u+1,u} R} {U : Fibrant.{u+1,u} A}
  {Z : Fibrant.{u+1,u} W.family.total} {X : Fibrant.{u+1,u} U.family.total}
  {graphBase : Map R A} {backBase : Map A R}
  (graphLower : FamilyMap W.family.projection U.family.projection graphBase)
  (backLower : FamilyMap U.family.projection W.family.projection backBase)
  (baseRetract : graphBase.thenMap backBase = Map.identityMap R)
  (readBody : FamilyMap X.family.projection Z.family.projection backLower.value)
  (bodyLift : readBody.Lift)

include baseRetract in
private theorem readArgumentFits {d e : Nat} (parameter : R.At d) (sub : CubeSub d e)
    (arg : U.family.total.At e) (named : U.family.projection.apply arg = A.restrict (graphBase.apply parameter) sub) :
    W.family.projection.apply (backLower.value.apply arg) = R.restrict parameter sub :=
  (backLower.over arg).trans ((congrArg backBase.apply named).trans
    (((backBase.natural (graphBase.apply parameter) sub).symm).trans
      (congrArg (fun value => R.restrict value sub) (congrArg (fun map => map.apply parameter) baseRetract))))

/-- Extend an actual dependent section to the graph by reading each
    argument back along the retraction and lifting its original body value. -/
def extendSection {d : Nat} {parameter : R.At d}
    (body : DependentProduct.Section W.family.projection Z.family.projection parameter) :
    DependentProduct.Section U.family.projection X.family.projection (graphBase.apply parameter) where
  apply sub arg named :=
    let oldArg := backLower.value.apply arg
    let fits := readArgumentFits backLower baseRetract parameter sub arg named
    bodyLift.lift arg (body.apply sub oldArg fits) (body.atArgument sub oldArg fits)
  atArgument sub arg named := bodyLift.lift_parameter _ _ _
  natural sub arg named further after := by
    apply bodyLift.ext
    · exact (X.family.projection.natural _ further).symm.trans
        ((congrArg (fun point => U.family.total.restrict point further) (bodyLift.lift_parameter _ _ _)).trans
          (bodyLift.lift_parameter _ _ _).symm)
    · let oldArg := backLower.value.apply arg
      have oldFits := readArgumentFits backLower baseRetract parameter sub arg named
      have nextFits := readArgumentFits backLower baseRetract parameter (sub.thenDo further)
        (U.family.total.restrict arg further) after
      have sameArg := (backLower.value.natural arg further)
      have localFits : W.family.projection.apply (W.family.total.restrict oldArg further) =
          R.restrict parameter (sub.thenDo further) :=
        (congrArg W.family.projection.apply sameArg).trans nextFits
      refine (readBody.value.natural _ further).symm.trans
        ((congrArg (fun value => Z.family.total.restrict value further) (bodyLift.lift_value _ _ _)).trans ?_)
      exact (body.natural sub oldArg oldFits further localFits).trans
        ((body.apply_arg_eq (sub.thenDo further) sameArg localFits nextFits).trans
          (bodyLift.lift_value _ _ _).symm)
  congruent same arg named after := by
    apply bodyLift.ext
    · exact (bodyLift.lift_parameter _ _ _).trans (bodyLift.lift_parameter _ _ _).symm
    · exact (bodyLift.lift_value _ _ _).trans
        ((body.congruent same (backLower.value.apply arg) _ _).trans (bodyLift.lift_value _ _ _).symm)

private theorem extendSection_restrict {d e : Nat} {parameter : R.At d}
    (body : DependentProduct.Section W.family.projection Z.family.projection parameter) (sub : CubeSub d e) :
    HEq ((extendSection backLower baseRetract readBody bodyLift body).restrict sub)
      (extendSection backLower baseRetract readBody bodyLift (body.restrict sub)) := by
  apply DependentProduct.Section.dependent_ext (graphBase.natural parameter sub)
  intro f next arg firstFits nextFits
  rfl

private def extendDisplayed :
    FamilyMap (DependentProduct.displayed W.family.projection Z.family.projection).projection
      (DependentProduct.displayed U.family.projection X.family.projection).projection graphBase where
  value := ⟨fun point => ⟨graphBase.apply point.1, extendSection backLower baseRetract readBody bodyLift point.2⟩,
    fun point sub => Sigma.ext (graphBase.natural point.1 sub) (extendSection_restrict backLower baseRetract readBody bodyLift point.2 sub)⟩
  over _ := rfl

/-- Extend any compact function over the original graph parameter to
    the actual chosen product at the path apex. -/
def extend : FamilyMap (fibrant W Z).family.projection (fibrant U X).family.projection graphBase :=
  (((presentation W.family Z.family).encode).thenFamily (extendDisplayed backLower baseRetract readBody bodyLift)).thenFamily
    (presentation U.family X.family).decode

variable (drawBody : FamilyMap Z.family.projection X.family.projection graphLower.value)
  (lowerRetract : graphLower.value.thenMap backLower.value = Map.identityMap _)
  (bodyRetract : drawBody.value.thenMap readBody.value = Map.identityMap _)

include lowerRetract bodyRetract in
theorem extendSection_graph {d e : Nat} {parameter : R.At d}
    (body : DependentProduct.Section W.family.projection Z.family.projection parameter)
    (sub : CubeSub d e) (arg : W.family.total.At e)
    (oldFits : W.family.projection.apply arg = R.restrict parameter sub)
    (graphFits : U.family.projection.apply (graphLower.value.apply arg) = A.restrict (graphBase.apply parameter) sub) :
    (extendSection backLower baseRetract readBody bodyLift body).apply sub (graphLower.value.apply arg) graphFits =
      drawBody.value.apply (body.apply sub arg oldFits) := by
  apply bodyLift.ext
  · exact (bodyLift.lift_parameter _ _ _).trans
      ((drawBody.over (body.apply sub arg oldFits)).trans
        (congrArg graphLower.value.apply (body.atArgument sub arg oldFits))).symm
  · exact (bodyLift.lift_value _ _ _).trans
      ((body.apply_arg_eq sub (congrArg (fun move => move.apply arg) lowerRetract) _ oldFits).trans
        (congrArg (fun move => move.apply (body.apply sub arg oldFits)) bodyRetract).symm)

theorem extend_projection {Q : Context.{u}} (original : Map Q (fibrant W Z).family.total) :
    (original.thenMap (extend backLower baseRetract readBody bodyLift).value).thenMap (fibrant U X).family.projection =
      (original.thenMap (fibrant W Z).family.projection).thenMap graphBase :=
  Map.equal_of_apply_eq fun point => (extend backLower baseRetract readBody bodyLift).over (original.apply point)

include lowerRetract bodyRetract in
theorem extend_graph {Q : Context.{u}} (original : Map Q (fibrant W Z).family.total) :
    GraphFunctions graphLower drawBody original (original.thenMap (extend backLower baseRetract readBody bodyLift).value) := by
  intro d e point sub arg oldFits graphFits
  let source := (encodeMap W.family Z.family).apply (original.apply point)
  let product := (extendDisplayed backLower baseRetract readBody bodyLift).value.apply source
  change (SmallDisplayedProducts.Member.encode (SmallDisplayedProducts.Member.decode product.2)).apply
    sub (graphLower.value.apply arg) graphFits = _
  exact (congrArg (fun function => function.apply sub (graphLower.value.apply arg) graphFits)
    (SmallDisplayedProducts.Member.encode_decode product.2)).trans
    (extendSection_graph graphLower backLower baseRetract readBody bodyLift drawBody lowerRetract bodyRetract
      source.2 sub arg oldFits graphFits)

section Stationary

variable {D : Context.{u}} {V : Fibrant.{u+1,u} D} {Y : Fibrant.{u+1,u} V.family.total}
  (base : Map A (paths D)) (lower : Map U.family.total (paths V.family.total)) (body : Map X.family.total (paths Y.family.total))
  (lowerBase : lower.thenMap (applyPaths V.family.projection) = U.family.projection.thenMap base)
  (bodyBase : body.thenMap (applyPaths Y.family.projection) = X.family.projection.thenMap lower)
  {endBase : Map R D} (endLower : FamilyMap W.family.projection V.family.projection endBase)
  (endBody : FamilyMap Z.family.projection Y.family.projection endLower.value)
  (baseGraph : graphBase.thenMap base = endBase.thenMap (constant D))
  (bodyGraph : drawBody.value.thenMap body = endBody.value.thenMap (constant Y.family.total))
  (choice : ArgumentSection (clockLower base lower lowerBase)) (endChoice : ArgumentSection endLower)

include lowerRetract bodyRetract baseGraph bodyGraph in
/-- At stationary graph parameters the extended compact function has the
    constant direct product trajectory, using the actual lower leg to
    build the needed graph-function agreement. -/
theorem stationary {Q : Context.{u}} (original : Map Q (fibrant W Z).family.total)
    (arguments : GraphArguments base lower lowerBase graphLower endLower choice endChoice) :
    (original.thenMap (extend backLower baseRetract readBody bodyLift).value).thenMap
      (productMotionWithSection base lower body lowerBase bodyBase choice) =
      (original.thenMap (compactMapWithSection endLower endBody endChoice).value).thenMap
        (constant (fibrant V Y).family.total) :=
  productMotionWithSection_graphOn base lower body lowerBase bodyBase graphLower drawBody endLower endBody
    baseGraph bodyGraph original (original.thenMap (extend backLower baseRetract readBody bodyLift).value)
    (extend_projection backLower baseRetract readBody bodyLift original) choice endChoice arguments
    (extend_graph graphLower backLower baseRetract readBody bodyLift drawBody lowerRetract bodyRetract original)

end Stationary

section Reindex

private theorem reindexedFits (body : Fibrant.{u+1,u} W.family.total)
    (retract : graphLower.value.thenMap backLower.value = Map.identityMap W.family.total)
    {d : Nat} (point : body.family.total.At d) :
    body.family.projection.apply point = backLower.value.apply (graphLower.value.apply (body.family.projection.apply point)) :=
  (congrArg (fun move => move.apply (body.family.projection.apply point)) retract).symm

/-- When the target body is the literal pullback along the lower leg,
    draw the old body value at its graph argument by the actual pullback lift. -/
def reindexedDraw (body : Fibrant.{u+1,u} W.family.total)
    (retract : graphLower.value.thenMap backLower.value = Map.identityMap W.family.total) :
    FamilyMap body.family.projection (body.reindex backLower.value).family.projection graphLower.value where
  value := liftMap (body.family.reindexLift backLower.value) (body.family.projection.thenMap graphLower.value)
      (Map.identityMap body.family.total) (reindexedFits graphLower backLower body retract)
  over point := (body.family.reindexLift backLower.value).lift_parameter
    (graphLower.value.apply (body.family.projection.apply point)) point (reindexedFits graphLower backLower body retract point)

theorem reindexedDraw_reads (body : Fibrant.{u+1,u} W.family.total)
    (retract : graphLower.value.thenMap backLower.value = Map.identityMap W.family.total) :
    (reindexedDraw graphLower backLower body retract).value.thenMap (body.family.reindexFamilyMap backLower.value).value =
      Map.identityMap body.family.total :=
  Map.equal_of_apply_eq fun point => (body.family.reindexLift backLower.value).lift_value
    (graphLower.value.apply (body.family.projection.apply point)) point (reindexedFits graphLower backLower body retract point)

end Reindex

end
end NatCubical.Glue.Sections.SignatureNativePiGraphExtension
