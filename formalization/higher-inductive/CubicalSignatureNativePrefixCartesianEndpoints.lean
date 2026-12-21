import CubicalSignatureNativePrefixExternalPiMotions
import CubicalSignatureNativePrefixSigmaMotions
import CubicalPresheafPathBaseChangeCoherence

namespace NatCubical.Glue.Sections.SignatureNativePrefixCartesianEndpoints

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism external)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex includeFamily change_reads)
open SignatureNativePrefixCodeLineEndpointPaths (interpretedArrow)
open SignatureNativePrefixUniverseModels (matchingMap matchingTarget)
open SignatureNativePrefixPiEndpoints (Cartesian compactLift)
open SignatureNativePrefixSigmaEndpoints (Over sigma pack unpack pairMap upperEndpoint)
open SignatureNativePrefixExternalEndpointArguments (fixed lower upper opened cartesian lowerMotions readOpenedMorphism upperEndpoint_eq)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning product productEndpoint product_endpoint)
open SignatureNativePrefixLexicalSites (Site)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open CubicalMaps (Iso)
open BrownDenominators (UniformFillers)

universe u x y

noncomputable section

section Substitution

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {A D : Shape P} (entry : Endpoint D) (site : Morphism A D) {X Y : C.Obj}
  (f : C.Hom X Y) (oldLift : (entry.change f).Lift)

private abbrev localFamily (Z : C.Obj) := ((reindex entry site).family Z).family
private abbrev atValue (Z : C.Obj) := (includeFamily entry site Z).value
private abbrev atLift (Z : C.Obj) := (entry.family Z).family.reindexLift (site.map Z)

private theorem before_fits {d : Nat} (parameter : (A.space X).At d) (value : (localFamily entry site Y).total.At d)
    (over : (localFamily entry site Y).projection.apply value = (A.change f).apply parameter) :
    (entry.family Y).family.projection.apply ((atValue entry site Y).apply value) =
      (D.change f).apply ((site.map X).apply parameter) :=
  ((includeFamily entry site Y).over value).trans
    ((congrArg (site.map Y).apply over).trans
      (congrArg (fun map => map.apply parameter) (site.natural f)).symm)

private def before {d : Nat} (parameter : (A.space X).At d) (value : (localFamily entry site Y).total.At d)
    (over : (localFamily entry site Y).projection.apply value = (A.change f).apply parameter) :
    (entry.family X).family.total.At d :=
  oldLift.lift ((site.map X).apply parameter) ((atValue entry site Y).apply value) (before_fits entry site f parameter value over)

/-- Cartesian endpoint comparisons stay Cartesian under the actual
    evaluated substitution. This needs no relative fill hypothesis. -/
def reindexedLift : ((reindex entry site).change f).Lift where
  lift parameter value fits :=
    (atLift entry site X).lift parameter (before entry site f oldLift parameter value fits) (oldLift.lift_parameter _ _ _)
  lift_parameter _ _ _ := (atLift entry site X).lift_parameter _ _ _
  lift_value parameter value fits := by
    let old := before entry site f oldLift parameter value fits
    let raised := (atLift entry site X).lift parameter old (oldLift.lift_parameter _ _ _)
    apply (atLift entry site Y).ext
    · exact (((reindex entry site).change f).over raised).trans
        ((congrArg (A.change f).apply ((atLift entry site X).lift_parameter _ _ _)).trans fits.symm)
    · exact (congrArg (fun map => map.apply raised) (change_reads entry site f)).trans
        ((congrArg (entry.change f).value.apply ((atLift entry site X).lift_value _ _ _)).trans
          (oldLift.lift_value _ _ _))
  ext := by
    intro d left right base value
    apply (atLift entry site X).ext base
    apply oldLift.ext
    · exact ((includeFamily entry site X).over left).trans
        ((congrArg (site.map X).apply base).trans ((includeFamily entry site X).over right).symm)
    · exact (congrArg (fun map => map.apply left) (change_reads entry site f)).symm.trans
        ((congrArg (atValue entry site Y).apply value).trans
          (congrArg (fun map => map.apply right) (change_reads entry site f)))

end Substitution

section Matching

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {D : Shape P} (entry : Endpoint D) {X Y : C.Obj} (f : C.Hom X Y) (lift : (entry.change f).Lift)

private abbrev native := interpretedArrow entry f

/-- The actual matching object is isomorphic to the original source for
    a Cartesian result arrow, including all generalized probes. -/
def matchingIso : Iso (entry.family X).family.total (matchingTarget (native entry f)) where
  forward := matchingMap (native entry f)
  backward := {
    apply point := lift.lift point.val.2 point.val.1 point.property.symm
    natural point probe := by
      let value := lift.lift point.val.2 point.val.1 point.property.symm
      apply lift.ext
      · exact ((entry.family X).family.projection.natural value probe).symm.trans
          ((congrArg (fun item => (D.space X).restrict item probe) (lift.lift_parameter _ _ _)).trans
            (lift.lift_parameter _ _ _).symm)
      · exact ((entry.change f).value.natural value probe).symm.trans
          ((congrArg (fun item => (entry.family Y).family.total.restrict item probe) (lift.lift_value _ _ _)).trans
            (lift.lift_value _ _ _).symm) }
  backward_forward point := lift.ext (lift.lift_parameter _ _ _) (lift.lift_value _ _ _)
  forward_backward point := Subtype.ext (Prod.ext (lift.lift_value _ _ _) (lift.lift_parameter _ _ _))

/-- In particular an actual Cartesian arrow has the stronger chosen
    relative original-face uniform structure. -/
def matchingUniform : UniformFillers (over := matchingMap (native entry f)) Cofibrations.original :=
  let iso := matchingIso entry f lift
  UniformFillers.retract (larger := Map.identityMap (matchingTarget (native entry f))) {
    intoDomain := iso.forward
    backDomain := iso.backward
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare _ := rfl
    backSquare := iso.forward_backward
    domainCancel := iso.backward_forward
    baseCancel _ := rfl }
    (UniformFillers.identity _ Cofibrations.original)

variable {T : Context.{u}}

/-- Every actual fixed external display has Cartesian relative
    matching maps after any evaluated profile substitution. -/
def fixedReindex (profile : Morphism D (external P T)) (family : Fibrant.{u+1,u} T) :
    Cartesian (reindex (fixed family) profile) :=
  fun f => reindexedLift (fixed family) profile f (FamilyMap.identityLift family.family.projection)

end Matching

section Sigma

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {D : Shape P} (first : Endpoint D) (second : Over first) {X Y : C.Obj}
  (f : C.Hom X Y) (lo : (first.change f).Lift) (hi : (second.change f).Lift)

private abbrev raw := DependentSum.changeLift (first.change f) (second.change f) lo hi
private abbrev assemble (Z : C.Obj) := pack (first.family Z) (second.family Z)
private abbrev flatten (Z : C.Obj) := unpack (first.family Z) (second.family Z)

/-- The sum's matching problem is solved by the original two Cartesian
    lifts, preserving the complete nested member. -/
def sigmaLift : ((sigma first second).change f).Lift where
  lift parameter value fits :=
    (assemble first second X).apply
      ((raw first second f lo hi).lift parameter ((flatten first second Y).apply value) fits)
  lift_parameter _ _ _ := (raw first second f lo hi).lift_parameter _ _ _
  lift_value _ _ _ :=
    congrArg (assemble first second Y).apply ((raw first second f lo hi).lift_value _ _ _)
  ext {_d} {left right} parameter value :=
    congrArg (assemble first second X).apply
      ((raw first second f lo hi).ext
        (left := (flatten first second X).apply left) (right := (flatten first second X).apply right)
        parameter (congrArg (flatten first second Y).apply value))

end Sigma

section ExternalProduct

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {scope : Scope.{u}} {host : Host.{u}} {site : Site P scope} {domain : Fibrant.{u+1,u} scope.base}
  {token : Nat} {source : RawTerm} (external : host.external.type scope.base token = some domain)
  (body : Meaning host (opened site domain) source)

private def upperLift {X Y : C.Obj} (f : C.Hom X Y) (original : (body.endpoint.change f).Lift) :
    ((upper site domain body.endpoint).change f).Lift :=
  reindexedLift body.endpoint (readOpenedMorphism site domain) f original

/-- The actual external small product is Cartesian on any arrow for
    which its interpreted body is Cartesian, in particular on denominators
    when that is the available hypothesis. -/
def productLift {X Y : C.Obj} (f : C.Hom X Y) (bodyLift : (body.endpoint.change f).Lift) :
    ((product external body).endpoint.change f).Lift :=
  (product_endpoint external body).symm ▸
    compactLift ((lower site domain).change f) ((upper site domain body.endpoint).change f)
      (cartesian site domain f) (upperLift body f bodyLift)

def productCartesian (bodyLift : Cartesian body.endpoint) :
    Cartesian (product external body).endpoint :=
  fun f => productLift external body f (bodyLift f)

end ExternalProduct

end
end NatCubical.Glue.Sections.SignatureNativePrefixCartesianEndpoints
