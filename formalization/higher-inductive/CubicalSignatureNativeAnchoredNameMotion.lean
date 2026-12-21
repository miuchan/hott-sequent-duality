import CubicalSignatureNativeStationaryJointPath

namespace NatCubical.Glue.Sections.SignatureNativeAnchoredNameMotion

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

universe u

variable {S E P A B : Context.{u}} {name : Map S E} {intoProfile : Map P B} {anchorOver : Map A B}
  (pair : Map E (anchorOver.pullback intoProfile))

private abbrev base := pair.thenMap (anchorOver.pullbackProjection intoProfile)
private abbrev anchor := pair.thenMap (anchorOver.pullbackForget intoProfile)

variable (line : RelativeMapHomotopy (name.thenMap (base pair)) (base pair))

/-- A stationary profile line is stationary in the larger anchored
    profile as soon as its retained boundary coordinate is stationary. -/
def constrain (stationary : ∀ {d} (point : S.At d),
    (anchor pair).apply (line.line point) = A.restrict ((anchor pair).apply (name.apply point)) CubeSub.weaken) :
    RelativeMapHomotopy (name.thenMap pair) pair where
  line := line.line
  lineAt point := Subtype.ext (Prod.ext (line.lineAt point) (stationary point))
  natural := line.natural

variable {U : Context.{u}} (along : Map S U) (fixedName : Map U A)
  (reads : name.thenMap (anchor pair) = along.thenMap fixedName)

/-- Naturality towards the original fixed name gives a whole stationary
    line over the literal anchor pullback, in every cubical degree. -/
def fromBoundary (natural : ∀ {d} (point : S.At d),
    (anchor pair).apply (line.line point) = A.restrict (fixedName.apply (along.apply point)) CubeSub.weaken) :
    RelativeMapHomotopy (name.thenMap pair) pair :=
  constrain pair line (fun point => (natural point).trans
    (congrArg (fun value => A.restrict value CubeSub.weaken) (congrArg (fun map => map.apply point) reads).symm))

theorem fromBoundary_endpoint (natural : ∀ {d} (point : S.At d),
    (anchor pair).apply (line.line point) = A.restrict (fixedName.apply (along.apply point)) CubeSub.weaken)
    (side : Bool) :
    ((fromBoundary pair line along fixedName reads natural).atEnd side).value = (line.atEnd side).value := rfl

end NatCubical.Glue.Sections.SignatureNativeAnchoredNameMotion
