import CubicalSignatureNativeCheckedPositivePiMotion

namespace NatCubical.Glue.Sections.SignatureNativePiClockReindex

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape Morphism indices)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex includeFamily)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions reindexMotions_reads)
open SignatureNativePrefixDisplayPresentation (native)
open SignatureNativePiClockComparison
  (evaluate evaluate_pre evaluate_post clocked lowerDrop lowerDropLift argumentClock clockLower)
open SignatureNativeMixedPrefixes (Prefix)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open BrownMappingPaths (applyPaths)
open SignatureNativeCodeLinePullbacks (Cylinder)
open SignatureNativeCodeLineGeometry (cylinderMap)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)

universe u x y

noncomputable section

section Square

variable {A B C D E F G H : Context.{u}}
  {firstOver : Map A E} {secondOver : Map B F} {thirdOver : Map C G} {fourthOver : Map D H}
  {firstBase : Map E F} {secondBase : Map F H} {thirdBase : Map G H} {fourthBase : Map E G}
  (first : FamilyMap firstOver secondOver firstBase) (second : FamilyMap secondOver fourthOver secondBase)
  (third : FamilyMap thirdOver fourthOver thirdBase) (fourth : FamilyMap firstOver thirdOver fourthBase)
  (base : firstBase.thenMap secondBase = fourthBase.thenMap thirdBase)
  (square : first.value.thenMap second.value = fourth.value.thenMap third.value)
  (firstLift : first.Lift) (secondLift : second.Lift) (thirdLift : third.Lift)

include base in
private theorem fitsOuter {d : Nat} (parameter : E.At d) (value : C.At d)
    (fits : thirdOver.apply value = fourthBase.apply parameter) :
    fourthOver.apply (third.value.apply value) = (firstBase.thenMap secondBase).apply parameter :=
  (third.over value).trans ((congrArg thirdBase.apply fits).trans
    (congrArg (fun map : Map E H => map.apply parameter) base).symm)

private def liftOuter {d : Nat} (parameter : E.At d) (value : C.At d)
    (fits : thirdOver.apply value = fourthBase.apply parameter) : A.At d :=
  (firstLift.thenLift secondLift).lift parameter (third.value.apply value)
    (fitsOuter third base parameter value fits)

/-- In a commuting square of family comparisons, compare a proposed lift
    via the composite through the other two sides, then read the original
    intermediate value by uniqueness in the target comparison. -/
def cartesianFourth : fourth.Lift where
  lift := liftOuter (first := first) (second := second) (third := third) (base := base)
    (firstLift := firstLift) (secondLift := secondLift)
  lift_parameter parameter value fits :=
    (firstLift.thenLift secondLift).lift_parameter parameter (third.value.apply value)
      (fitsOuter third base parameter value fits)
  lift_value parameter value fits := by
    let chosen := liftOuter (first := first) (second := second) (third := third) (base := base)
      (firstLift := firstLift) (secondLift := secondLift) parameter value fits
    let named := fitsOuter third base parameter value fits
    apply thirdLift.ext
    · exact (fourth.over chosen).trans
        ((congrArg fourthBase.apply ((firstLift.thenLift secondLift).lift_parameter parameter _ named)).trans fits.symm)
    · exact (congrArg (fun map => map.apply chosen) square).symm.trans
        ((firstLift.thenLift secondLift).lift_value parameter (third.value.apply value) named)
  ext {d} firstPoint nextPoint parameter value := by
    apply (firstLift.thenLift secondLift).ext parameter
    exact (congrArg (fun map => map.apply firstPoint) square).trans
      ((congrArg third.value.apply value).trans (congrArg (fun map => map.apply nextPoint) square).symm)

end Square

section Cylinder

variable {A D : Context.{u}} (old : Fibrant.{u+1,u} A) (sub : Map D A)

private abbrev localFamily := old.reindex sub
private abbrev localInclude := old.family.reindexFamilyMap sub

private theorem clockInclude_fits {d : Nat} (point : (clocked (localFamily old sub)).family.total.At d) :
    old.family.projection.apply ((localInclude old sub).value.apply
      ((lowerDrop (localFamily old sub)).value.apply point)) =
        ((cylinderMap sub).apply point.1).1 := rfl

private def clockInclude : FamilyMap (clocked (localFamily old sub)).family.projection (clocked old).family.projection
    (cylinderMap sub) where
  value := liftMap (lowerDropLift old) ((clocked (localFamily old sub)).family.projection.thenMap (cylinderMap sub))
    ((lowerDrop (localFamily old sub)).value.thenMap (localInclude old sub).value) (clockInclude_fits old sub)
  over point := (lowerDropLift old).lift_parameter _ _ (clockInclude_fits old sub point)

private theorem clockInclude_reads :
    (clockInclude old sub).value.thenMap (lowerDrop old).value =
    (lowerDrop (localFamily old sub)).value.thenMap (localInclude old sub).value :=
  Map.equal_of_apply_eq fun point => (lowerDropLift old).lift_value _ _ (clockInclude_fits old sub point)

private def clockIncludeLift : (clockInclude old sub).Lift :=
  cartesianFourth (lowerDrop (localFamily old sub)) (localInclude old sub) (lowerDrop old)
    (clockInclude old sub) (Map.equal_of_apply_eq fun _ => rfl) (clockInclude_reads old sub).symm
    (lowerDropLift (localFamily old sub)) (old.family.reindexLift sub) (lowerDropLift old)

private theorem clockInclude_coordinates :
    (clockInclude old sub).value.thenMap (argumentClock old) =
      (argumentClock (localFamily old sub)).thenMap (cylinderMap (localInclude old sub).value) := by
  apply Map.equal_of_apply_eq
  intro d point
  refine Prod.ext (congrArg (fun map => map.apply point) (clockInclude_reads old sub)) ?_
  exact congrArg (fun value : (Cylinder A).At d => value.2) ((clockInclude old sub).over point)

end Cylinder

section Reindex

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier} {A D : Shape P}
  (entry : Endpoint D) (motion : Motions entry) (sub : Morphism A D) {X Y : C.Obj} (f : C.Hom X Y)

abbrev originalClock := clockLower (D.motion f) (motion.value f) (motion.projects f)

abbrev localClock := clockLower (A.motion f) ((reindexMotions entry sub motion).value f)
  ((reindexMotions entry sub motion).projects f)

private theorem reindex_base :
    (cylinderMap (sub.map (P f).apex)).thenMap (evaluate (D.motion f)) =
      (evaluate (A.motion f)).thenMap (sub.map Y) :=
  (evaluate_pre (sub.map (P f).apex) (D.motion f)).symm.trans
    ((congrArg evaluate (sub.preserves f)).trans (evaluate_post (A.motion f) (sub.map Y)))

private theorem reindex_clock_square :
    (clockInclude (entry.family (P f).apex) (sub.map (P f).apex)).value.thenMap (originalClock entry motion f).value =
      (localClock entry motion sub f).value.thenMap (includeFamily entry sub Y).value := by
  let ambient := entry.family (P f).apex
  let here := (reindex entry sub).family (P f).apex
  let source := (includeFamily entry sub (P f).apex).value
  let target := (includeFamily entry sub Y).value
  let read := ((reindexMotions entry sub motion).value f)
  have evaluated : (cylinderMap source).thenMap (evaluate (motion.value f)) = (evaluate read).thenMap target :=
    (evaluate_pre source (motion.value f)).symm.trans
      ((congrArg evaluate (reindexMotions_reads entry sub motion f).symm).trans (evaluate_post read target))
  change ((clockInclude ambient (sub.map (P f).apex)).value.thenMap (argumentClock ambient)).thenMap (evaluate (motion.value f)) =
    (argumentClock here).thenMap ((evaluate read).thenMap target)
  exact (congrArg (fun map => map.thenMap (evaluate (motion.value f)))
    (clockInclude_coordinates ambient (sub.map (P f).apex))).trans
    (congrArg (argumentClock here).thenMap evaluated)

/-- The full clock square is Cartesian after checked reindexing whenever
    it is Cartesian for the ambient displayed family. -/
def reindexedLift (ambient : (originalClock entry motion f).Lift) : (localClock entry motion sub f).Lift :=
  cartesianFourth (clockInclude (entry.family (P f).apex) (sub.map (P f).apex)) (originalClock entry motion f)
    (includeFamily entry sub Y) (localClock entry motion sub f) (reindex_base sub f)
    (reindex_clock_square entry motion sub f) (clockIncludeLift (entry.family (P f).apex) (sub.map (P f).apex))
    ambient ((entry.family Y).family.reindexLift (sub.map Y))

end Reindex

open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixProductBinderSections (positiveSite)
open SignatureNativeCheckedPositivePi (endpoint lowerCartesian)
open SignatureNativeCheckedPositivePiMotion (ClockLifts)

variable {B : Context.{u}} {P : Prefix B}

abbrev CarrierClockLifts (P : Prefix B) :=
  ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y), (originalClock (native P.paths).endpoint (native P.paths).motions f).Lift

/-- A single ambient carrier clock lift supplies the required argument
    comparison for each actually checked positive product. -/
def checkedLifts {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope} {domain : RawTerm}
    (selected : CodeRead host site domain) (ambient : CarrierClockLifts P) : ClockLifts selected :=
  fun f => reindexedLift (native P.paths).endpoint (native P.paths).motions selected.index f (ambient f)

/-- Interpret the checked positive product on whole parameter paths
    using the single earlier carrier-level clock comparison. -/
def checkedMotions {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope} {domain bodySource : RawTerm}
    (selected : CodeRead host site domain) (body : Meaning host (positiveSite selected) bodySource)
    (bodyMotion : Motions body.endpoint) (strict : lowerCartesian (P := P)) (ambient : CarrierClockLifts P) :
    Motions (endpoint selected body strict) :=
  SignatureNativeCheckedPositivePiMotion.motions selected body bodyMotion strict (checkedLifts selected ambient)

end
end NatCubical.Glue.Sections.SignatureNativePiClockReindex
