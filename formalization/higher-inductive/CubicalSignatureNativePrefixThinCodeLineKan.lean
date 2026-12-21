import CubicalSignatureNativePrefixCodeLineCertificates
import CubicalSignatureNativePrefixCodeLineUnitPullbacks

namespace NatCubical.Glue.Sections.SignatureNativePrefixThinCodeLineKan

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow)
open SignatureNativePrefixCodeLinePullbacks (EndpointCone)
open SignatureNativePrefixShapePullbacks (AtPullback)
open SignatureNativePrefixCodeLinePairPullback (Operations comparison prescribed whole)
open SignatureNativePrefixCodeLineMatchingGlue
  (EndpointSupport Repairs matchingCone markedCone matchingEndpoints markedEndpoints)
open SignatureNativePrefixCodeLinePairMarkedPullback (markedSupport)
open SignatureNativePrefixCodeLineUnitPullbacks (preserves_thin unit_ext)
open SignatureNativePrefixUniverseModels (matchingMap)
open SignatureNativeSignedDisplayRealignment (EndpointIso)
open SignatureNativePrefixCylinders (signed)
open SignatureNativeCodeLinePullbacks (Cylinder endpointMap)
open SignatureNativePointedRoofs (unitFamily)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open OperationalHypercovers (Pullback)

universe u x y

noncomputable section

/-- Every actual cube over a prescribed base cube is unique when it exists. -/
def Thin {A : Context.{u}} (family : Fibrant.{u+1,u} A) : Prop :=
  ∀ {d : Nat} {first next : family.family.total.At d}, first.1 = next.1 → first = next

theorem Thin.unit (A : Context.{u}) : Thin (unitFamily A) :=
  fun {_ _ _} same => unit_ext same

private theorem comparison_thin {A : Context.{u}} {F : Fibrant.{u+1,u} (Cylinder A)}
    {ends : Bool → Fibrant.{u+1,u} A} {side : Bool}
    (change : EndpointIso F.family (fun sign => (ends sign).family) side)
    (known : Thin (ends side)) : Thin (F.reindex (endpointMap A side)) := by
  intro d first next base
  have over := change.over
  have agrees : (change.iso.forward.apply first).1 = (change.iso.forward.apply next).1 :=
    (congrArg (fun map => map.apply first) over).trans
      (base.trans (congrArg (fun map => map.apply next) over).symm)
  exact (change.iso.backward_forward first).symm.trans
    ((congrArg change.iso.backward.apply (known agrees)).trans (change.iso.backward_forward next))

section Operation

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {S : Shape P} {ends : Bool → Endpoint S} {X Y Z : Model ends}
  (a : Arrow X Z) (b : Arrow Y Z) (cone : Pullback (D := C) a.native.old b.native.old)
  (chosen : Kan Cofibrations.original (matchingMap b.native))
  (arityCone : AtPullback S cone) (earlier : ∀ side, EndpointCone a b cone side)

/-- A chosen matching pullback can retain every original signed composition
    whenever each prescribed endpoint at the chosen apex has thin fibres. -/
def operations (thin : ∀ side, Thin (prescribed a b cone side)) :
    Operations a b cone chosen arityCone earlier :=
  Operations.ofPreserves a b cone chosen arityCone earlier fun side => by
    let chart := comparison a b cone chosen arityCone earlier side
    let source := prescribed a b cone side
    let target := (whole a b cone chosen).family.reindex ((signed S side).map cone.apex)
    intro d box allowed
    exact @preserves_thin _ _ source target _ chart.backwardFamily
      (fun {_ _ _} same => comparison_thin chart (thin side) same) d box allowed

end Operation

section Prefix

variable {B : Context.{u}} (prior : Prefix B) {S : Shape prior.paths} (ends : Bool → Endpoint S)
  (arity : prior.Supported S) (support : ∀ side, EndpointSupport prior (ends side))

/-- Use only degreewise thinness at the actual regular and marked pullback
    apexes. The original matching maps and their chosen Kan data are reused. -/
def repairsAt
    (regular : ∀ {X Y Z : Model ends} (a : Arrow X Z) (b : Arrow Y Z)
      (fib : SignatureNativeMixedCodeLineExtension.Incoming prior ends b) (side : Bool),
      Thin ((ends side).family (matchingCone prior a b fib).apex))
    (marked : ∀ {X Y Z : Model ends} (a : Arrow X Z) (b : Arrow Y Z)
      (mark : SignatureNativeMixedCodeLineExtension.Marked prior ends b) (side : Bool),
      Thin ((ends side).family (markedCone prior a b mark).apex)) :
    Repairs prior ends arity support where
  matching a b fib :=
    operations a b (matchingCone prior a b fib) fib.2 (arity a.native.old b.native.old fib.1)
      (matchingEndpoints prior support a b fib) (regular a b fib)
  marked a b mark :=
    operations a b (markedCone prior a b mark) (Classical.choice mark.2).kan
      (markedSupport prior S arity a.native.old b.native.old mark.1)
      (markedEndpoints prior support a b mark) (marked a b mark)

/-- All regular and marked signed Kan choices follow from thinness of the
    actual endpoint displays. The two chosen families may vary with the model. -/
def repairs (thin : ∀ side X, Thin ((ends side).family X)) : Repairs prior ends arity support :=
  repairsAt prior ends arity support (fun _ _ _ side => thin side _) (fun _ _ _ side => thin side _)

end Prefix

section Source

open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixCodeDerivation (CodeDerivation)
open SignatureNativePrefixDecodedDeclarationCertificates (Requirements)
open SignatureNativePrefixCodeLineCertificates (PathRequirements arity matching compile)
open SignatureNativeCheckedMixedTelescope (Checked lineEnds lineBind)
open SignatureNativeMixedCodeLineEvaluated (Endpoints)

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {first last : RawTerm} (low : CodeDerivation host site first) (high : CodeDerivation host site last)
  (lowLeaves : low.LeafMotions) (highLeaves : high.LeafMotions)
  (lowInputs : Requirements low lowLeaves) (highInputs : Requirements high highLeaves)
  (lowPaths : PathRequirements low) (highPaths : PathRequirements high)

/-- No separate signed repair packet is needed for these actual written
    code-line endpoints: it is computed at the selected model cones. -/
def checkedLine (thin : ∀ side X, Thin ((lineEnds low.evaluate high.evaluate side).family X)) :
    Endpoints P (lineEnds low.evaluate high.evaluate) :=
  compile low high lowLeaves highLeaves lowInputs highInputs lowPaths highPaths
    (repairs P (lineEnds low.evaluate high.evaluate) (arity (site := site))
      (matching low high lowLeaves highLeaves lowInputs highInputs) thin)

/-- A written self-identity with a certified thin endpoint installs its
    actual constrained model category using the synthesized signed Kan data. -/
def selfLine (thin : ∀ X, Thin (low.evaluate.endpoint.family X)) :
    Endpoints P (lineEnds low.evaluate low.evaluate) :=
  checkedLine low low lowLeaves lowLeaves lowInputs lowInputs lowPaths lowPaths
    (fun side X => by cases side <;> exact thin X)

def selfTape (thin : ∀ X, Thin (low.evaluate.endpoint.family X)) :
    Checked host site [.codeIdentity first first] (lineBind (selfLine low lowLeaves lowInputs lowPaths thin)) :=
  .line low low (selfLine low lowLeaves lowInputs lowPaths thin) (.nil _)

end Source

end
end NatCubical.Glue.Sections.SignatureNativePrefixThinCodeLineKan
