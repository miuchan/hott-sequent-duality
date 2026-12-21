import CubicalSignatureNativeVaryingSpanCartesianFactor
import CubicalSignatureNativeDiscreteCodeLineObstruction
import CubicalSignatureNativeNonSingletonEndpointUniformExample

namespace NatCubical.Glue.Sections.SignatureNativeVaryingCartesianRoofLegs

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow)
open SignatureNativeMixedCodeLineExtension (Marked)
open SignatureNativeVaryingReedySpans (transport)
open SignatureNativeVaryingCartesianLine (projection wholeLift)
open SignatureNativeVaryingTransportCartesian (middleLift)
open SignatureNativeCartesianMatchingFactor (uniform_iff)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators
  (UniformFillers)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} {ends : Bool → Endpoint S}
  {X : P.models.Obj} (Y : Model ends) (f : P.models.Hom X Y.old)
  (fibres : ∀ side, ((ends side).change f).Lift)
  {Z : Model ends} (g : Arrow Z Y) (k : P.models.Hom Z.old X)
  (over : g.native.old = P.models.thenDo k f)

private abbrev factor := SignatureNativeVaryingCartesianLine.factor Y f fibres g k over

/-- The original native relative matching test of a varying roof leg
    is exactly the test of its factored leg at the Cartesian target,
    including when the underlying old arrow of the original roof leg
    is arbitrary. -/
theorem legMatching_iff :
    Nonempty (UniformFillers (over := SignatureNativePrefixUniverseModels.matchingMap g.native) Cofibrations.original) ↔
      Nonempty (UniformFillers (over := SignatureNativePrefixUniverseModels.matchingMap (factor Y f fibres g k over).native)
        Cofibrations.original) := by
  have composite : (factor Y f fibres g k over).native.thenMap (projection Y f fibres).native = g.native :=
    congrArg Arrow.native (SignatureNativeVaryingCartesianLine.factor_commutes Y f fibres g k over)
  exact composite ▸ (uniform_iff (factor Y f fibres g k over).native (projection Y f fibres).native (wholeLift Y f fibres)).symm

/-- In particular a marked incoming roof leg becomes a marked map
    over the identity at its original apex. -/
theorem vertical_marked {Z : Model ends} (g : Arrow Z Y) (f : P.models.Hom Z.old Y.old)
    (fibres : ∀ side, ((ends side).change f).Lift) (reads : g.native.old = f) (mark : Marked P ends g) :
    Marked P ends (factor Y f fibres g (P.models.id Z.old) (reads.trans (P.models.id_then f).symm)) :=
  ⟨P.identityMarked Z.old, (legMatching_iff Y f fibres g _ (reads.trans (P.models.id_then f).symm)).mp mark.2⟩

private abbrev mapLeg {first next : Model ends} (g : Arrow first next) := (transport ends).map g

/-- The exact factorizations of existing roof legs before and after
    transport agree on the original strictly varying arrow. This
    applies independently to the marked incoming and arbitrary outgoing
    leg over any prescribed old roof. -/
theorem transport_factor :
    (transport ends).map (factor Y f fibres g k over) =
      SignatureNativeVaryingSpanCartesianFactor.factor (mapLeg (projection Y f fibres))
        (middleLift (projection Y f fibres) (wholeLift Y f fibres)) fibres (mapLeg g) k over := by
  apply SignatureNativeVaryingSpanCartesianFactor.factor_unique (mapLeg (projection Y f fibres))
    (middleLift (projection Y f fibres) (wholeLift Y f fibres)) fibres (mapLeg g) k over _ rfl
  exact ((transport ends).map_comp _ _).symm.trans
    (congrArg (transport ends).map (SignatureNativeVaryingCartesianLine.factor_commutes Y f fibres g k over))

end

section Discrete

open SignatureNativeDiscreteCodeLineObstruction (ends)
open SignatureNativeCheckedTwoPointsFree (labels label)
open BoundSides (CubeSub)

variable {B : Context.{u}} (P : Prefix B) (A : Context.{u})

/-- Actual fixed discrete Boolean endpoint diagrams are Cartesian over
    every earlier arrow of any native prefix. -/
def discrete_lifts {X Y : P.models.Obj} (f : P.models.Hom X Y) :
    ∀ side, ((ends P.paths A side).change f).Lift :=
  fun _ => FamilyMap.identityLift _

/-- The absolute endpoint premise of the contracted comparison genuinely
    fails for these same checked cubical displays. An identity wall
    contraction cannot join the two distinct Boolean labels. -/
theorem discrete_not_uniform (point : A.At 0) :
    ¬ Nonempty (UniformFillers (over := (labels A).family.projection) Cofibrations.original) := by
  rintro ⟨fills⟩
  let contract := fills.contractedFibres
  have labelEq (side : Bool) :
      ((label A side).apply point).2 = (contract.centre.apply point).2 := by
    let p := (label A side).apply point
    let line := contract.line p
    have constant : ((labels A).family.total.restrict line (CubeSub.close true)).2 =
        ((labels A).family.total.restrict line (CubeSub.close false)).2 := rfl
    exact (congrArg (fun value => value.2) (contract.upper p)).symm.trans
      (constant.trans (congrArg (fun value => value.2) (contract.lower p)))
  exact Bool.noConfusion (congrArg ULift.down ((labelEq false).trans (labelEq true).symm))

end Discrete

section CheckedBoundary

noncomputable section

open SignatureKaposiKovacsSyntax (Scope Host)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixCodeDerivation (CodeDerivation)
open SignatureNativePrefixCodeMeaningSubstitution (freshSite freshUniverse_endpoint)
open SignatureNativeNonSingletonEndpointUniformExample (collapse collapse_marked different_labels)

variable {B : Context.{0}} {old : Prefix B} {scope : Scope.{0}}
  (site : Site old.paths scope) (host : Host.{0}) (X : old.models.Obj)

private abbrev extended := old.adjoinUniverse site.input

private def checkedCode : CodeDerivation (P := extended site) host (freshSite site) (.variable 0) :=
  .fresh site

/-- A marked arrow of an originally checked fresh endpoint need not be
    Cartesian. The two Boolean labels over the same original input
    cube have the same complete image after the actual marked collapse. -/
theorem checked_not_cartesian (point : (site.input.space X).At 0) :
    ¬ Nonempty (((checkedCode site host).evaluate.endpoint.change (collapse site X)).Lift) := by
  rintro ⟨cartesian⟩
  change ((SignatureNativePrefixCodeMeaningSubstitution.freshUniverse host site).endpoint.change
    (collapse site X)).Lift at cartesian
  rw [freshUniverse_endpoint] at cartesian
  exact different_labels point (cartesian.ext rfl rfl)

/-- The non-Cartesian arrow still passes the original relative endpoint
    test, so Cartesian endpoint transport is a stronger premise than
    the established marking of checked structural code. -/
theorem checked_still_marked :
    Nonempty (UniformFillers
      (over := SignatureNativePrefixUniverseModels.matchingMap
        (SignatureNativePrefixCodeLineEndpointPaths.interpretedArrow
          (checkedCode site host).evaluate.endpoint (collapse site X))) Cofibrations.original) :=
  SignatureNativeCheckedEndpointMatchingUniform.preserves (checkedCode site host) trivial _ (collapse_marked site X)

end
end CheckedBoundary

end NatCubical.Glue.Sections.SignatureNativeVaryingCartesianRoofLegs
