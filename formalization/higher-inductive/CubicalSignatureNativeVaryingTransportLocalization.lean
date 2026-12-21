import CubicalSignatureNativeSampledMarkedTransportRoof
import CubicalSignatureNativeVaryingMarkedTransportInverses
import CubicalSignatureNativeCheckedEndpointMatchingUniform
import CubicalSignatureLocalizationTransformations

namespace NatCubical.Glue.Sections.SignatureNativeVaryingTransportLocalization

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow)
open SignatureNativeVaryingReedySpans (JointSpan transport localizedTransport)
open SignatureNativeVaryingSpanLineSampling (realizedLine centerRoute toLine toLine_natural)
open SignatureNativeVaryingSpanPathTransposition
  (Square transpose evaluated crossing half crossing_center crossing_half half_original)
open SignatureNativeVaryingSignedPathFunctor (paths lower upper pathEndpoints_localized evaluations_localized)
open SignatureNativeCodeLineTableMatching (matching)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open RoofLocalization (Functor Inverse Transformation)
open RoofNerves
open GuardedCarrierReflection Localization

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} (ends : Bool → Endpoint S)

private abbrev lines := SignatureNativePrefixCodeLineModels.category ends
private abbrev spans := SignatureNativeVaryingReedySpans.category ends
private abbrev lineMarks {X Y : Model ends} (f : Arrow X Y) :=
  SignatureNativeMixedCodeLineExtension.Marked P ends f
private abbrev spanMarks {X Y : JointSpan ends} (f : (spans ends).Hom X Y) :=
  SignatureNativeVaryingSignedSpanCategory.Marked ends f
private abbrev lineGraph := includeMaps (D := lines ends) (lineMarks ends)
private abbrev spanGraph := includeMaps (D := spans ends) (spanMarks ends)
private abbrev L := SignatureNativeVaryingSignedSpanCategory.LocalizedLines ends
private abbrev R := SignatureNativeVaryingReedySpans.Localized ends
private abbrev spanComp {ends : Bool → Endpoint S} {U V W : JointSpan ends}
    (f : (spans ends).Hom U V) (g : (spans ends).Hom V W) := (spans ends).thenDo f g
private abbrev lineComp {ends : Bool → Endpoint S} {U V W : Model ends}
    (f : (L ends).Hom U V) (g : (L ends).Hom V W) := (L ends).thenDo f g
private abbrev relativeComp {ends : Bool → Endpoint S} {U V W : JointSpan ends}
    (f : (R ends).Hom U V) (g : (R ends).Hom V W) := (R ends).thenDo f g
local infixr:70 " ≫ₛ " => spanComp
local infixr:70 " ≫ₗ " => lineComp
local infixr:70 " ≫ᵣ " => relativeComp

private abbrev denoted {X : JointSpan ends} {Y : Model ends}
    (f : (spans ends).Hom X ((transport ends).obj Y)) :=
  (lineGraph ends).map (toLine f)

private theorem sample_path {U V : JointSpan ends} {Y : Model ends}
    (pre : (spans ends).Hom U V) (route : (spans ends).Hom V ((transport ends).obj ((paths ends).obj Y))) :
    denoted ends (pre ≫ₛ route ≫ₛ (transport ends).map ((lower ends).component Y)) =
      denoted ends (pre ≫ₛ route ≫ₛ (transport ends).map ((upper ends).component Y)) := by
  have use (evaluation : Arrow ((paths ends).obj Y) Y) :
      toLine (pre ≫ₛ route ≫ₛ (transport ends).map evaluation) =
        (toLine (pre ≫ₛ route)).thenMap evaluation :=
    (congrArg toLine ((spans ends).assoc pre route ((transport ends).map evaluation)).symm).trans
      (toLine_natural (pre ≫ₛ route) evaluation)
  exact (congrArg (lineGraph ends).map (use ((lower ends).component Y))).trans
    ((pathEndpoints_localized (toLine (pre ≫ₛ route))).trans
      (congrArg (lineGraph ends).map (use ((upper ends).component Y))).symm)

private theorem sampledEvaluation {U V : JointSpan ends} {Y : Model ends}
    (pre : (spans ends).Hom U V) {f : P.models.Hom V.span.middle.old Y.old} (sq : Square f) :
    denoted ends (pre ≫ₛ evaluated sq false) = denoted ends (pre ≫ₛ evaluated sq true) :=
  sample_path ends pre (transpose sq)

private theorem spanEvaluation {V : JointSpan ends} {Y : Model ends}
    {f : P.models.Hom V.span.middle.old Y.old} (sq : Square f) :
    (spanGraph ends).map (evaluated sq false) = (spanGraph ends).map (evaluated sq true) := by
  let C := R ends
  let q := spanGraph ends
  let path := transpose sq
  let lo := (transport ends).map ((lower ends).component Y)
  let hi := (transport ends).map ((upper ends).component Y)
  have equal : q.map lo = q.map hi :=
    congrArg (localizedTransport ends).map (evaluations_localized Y)
  exact (q.map_comp path lo).trans
    ((congrArg (C.thenDo (q.map path)) equal).trans (q.map_comp path hi).symm)

/-- The readback comparison can be precomposed by any actual varying
    span map and then sampled on the chosen Glue line. The equalities
    use the two protected crossing paths with their original time. -/
theorem sampledReadback {U V : JointSpan ends} {Y : Model ends}
    (pre : (spans ends).Hom U V) (f : (spans ends).Hom V ((transport ends).obj Y)) :
    denoted ends (pre ≫ₛ centerRoute V ≫ₛ (transport ends).map (toLine f)) =
      denoted ends (pre ≫ₛ f) := by
  let record (arrow : (spans ends).Hom V ((transport ends).obj Y)) := denoted ends (pre ≫ₛ arrow)
  exact (congrArg record (crossing_center f).symm).trans
    ((sampledEvaluation ends pre (crossing f)).symm.trans
      ((congrArg record (crossing_half f)).trans
        ((sampledEvaluation ends pre (half f)).trans (congrArg record (half_original f)))))

/-- The same two paths give the exact comparison in the original
    varying span localization. -/
theorem spanReadback {V : JointSpan ends} {Y : Model ends} (f : (spans ends).Hom V ((transport ends).obj Y)) :
    (spanGraph ends).map (centerRoute V ≫ₛ (transport ends).map (toLine f)) = (spanGraph ends).map f := by
  let q (arrow : (spans ends).Hom V ((transport ends).obj Y)) := (spanGraph ends).map arrow
  exact (congrArg q (crossing_center f).symm).trans
    ((spanEvaluation ends (crossing f)).symm.trans
      ((congrArg q (crossing_half f)).trans
        ((spanEvaluation ends (half f)).trans (congrArg q (half_original f)))))

private theorem sample_post {S₀ : JointSpan ends} {X Y : Model ends}
    (f : (spans ends).Hom S₀ ((transport ends).obj X)) (g : Arrow X Y) :
    denoted ends f ≫ₗ (lineGraph ends).map g = denoted ends (f ≫ₛ (transport ends).map g) :=
  ((lineGraph ends).map_comp (toLine f) g).symm.trans (congrArg (lineGraph ends).map (toLine_natural f g).symm)

private abbrev sample {S₀ T : JointSpan ends} (f : (spans ends).Hom S₀ T) := toLine (f ≫ₛ centerRoute T)

private theorem sample_comp {S₀ T U : JointSpan ends} (f : (spans ends).Hom S₀ T) (g : (spans ends).Hom T U) :
    (lineGraph ends).map (sample ends (f ≫ₛ g)) =
      (lineGraph ends).map (sample ends f) ≫ₗ (lineGraph ends).map (sample ends g) := by
  let last := g ≫ₛ centerRoute U
  let step := toLine last
  have moves := (sample_post ends (f ≫ₛ centerRoute T) step).trans
    ((congrArg (denoted ends) ((spans ends).assoc f (centerRoute T) ((transport ends).map step))).trans
      (sampledReadback ends f last))
  exact (congrArg (denoted ends) ((spans ends).assoc f g (centerRoute U))).trans moves.symm

section Inversion

variable (lineOld :
    ∀ {X Y : Model ends} (a : Arrow X Y), P.Marked a.native.old → Inverse ((lineGraph ends).map a))
  (centre : ∀ S₀ : JointSpan ends, Inverse ((spanGraph ends).map (centerRoute S₀)))

include lineOld in
private theorem sample_identity (S₀ : JointSpan ends) :
    (lineGraph ends).map (sample ends ((spans ends).id S₀)) = (L ends).id (realizedLine S₀) := by
  let a := toLine (centerRoute S₀)
  let inverse := lineOld a (P.identityMarked S₀.span.middle.old)
  have oldRead : (lineGraph ends).map (sample ends ((spans ends).id S₀)) = (lineGraph ends).map a :=
    congrArg (denoted ends) ((spans ends).id_then (centerRoute S₀))
  have unit : (lineGraph ends).map a =
      (lineGraph ends).map a ≫ₗ (lineGraph ends).map a := by
    have same := sample_comp ends ((spans ends).id S₀) ((spans ends).id S₀)
    have composeId := congrArg (fun m => (lineGraph ends).map (sample ends m))
      ((spans ends).id_then ((spans ends).id S₀))
    exact (oldRead.symm.trans composeId.symm).trans
      (same.trans (congrArg (fun x => x ≫ₗ x) oldRead))
  exact oldRead.trans
    (Inverse.cancel_right inverse (unit.symm.trans ((L ends).id_then ((lineGraph ends).map a)).symm))

private def onSpans : Functor (spans ends) (L ends) where
  obj := realizedLine
  map f := (lineGraph ends).map (sample ends f)
  map_id := sample_identity ends lineOld
  map_comp := sample_comp ends

/-- Glue sampling acts on the original ordinary marked localization
    once maps over marked earlier arrows invert. -/
def realization : Functor (R ends) (L ends) :=
  descend (spanMarks ends) (onSpans ends lineOld) (fun f mark => by
    apply lineOld (sample ends f)
    change P.Marked (P.models.thenDo f.middle.old (P.models.id _))
    exact (P.models.then_id f.middle.old).symm ▸ mark.1)

private theorem unit_original {U V : JointSpan ends} (f : (spans ends).Hom U V) :
    (spanGraph ends).map f ≫ᵣ (spanGraph ends).map (centerRoute V) =
      (spanGraph ends).map (centerRoute U) ≫ᵣ
        (((realization ends lineOld).comp (localizedTransport ends)).map ((spanGraph ends).map f)) := by
  let m := sample ends f
  change (spanGraph ends).map f ≫ᵣ (spanGraph ends).map (centerRoute V) =
    (spanGraph ends).map (centerRoute U) ≫ᵣ (spanGraph ends).map ((transport ends).map m)
  exact ((spanGraph ends).map_comp f (centerRoute V)).symm.trans
    ((spanReadback ends (f ≫ₛ centerRoute V)).symm.trans ((spanGraph ends).map_comp (centerRoute U) ((transport ends).map m)))

private abbrev receive (X : Model ends) := toLine ((spans ends).id ((transport ends).obj X))

private theorem counit_original {X Y : Model ends} (f : Arrow X Y) :
    (((localizedTransport ends).comp (realization ends lineOld)).map ((lineGraph ends).map f)) ≫ₗ
      (lineGraph ends).map (receive ends Y) =
        (lineGraph ends).map (receive ends X) ≫ₗ (lineGraph ends).map f := by
  let move := (transport ends).map f
  let one := (spans ends).id ((transport ends).obj Y)
  let m := receive ends Y
  change denoted ends (move ≫ₛ centerRoute ((transport ends).obj Y)) ≫ₗ (lineGraph ends).map m =
    (lineGraph ends).map (receive ends X) ≫ₗ (lineGraph ends).map f
  exact (sample_post ends (move ≫ₛ centerRoute ((transport ends).obj Y)) m).trans
    ((congrArg (denoted ends) ((spans ends).assoc move (centerRoute ((transport ends).obj Y)) ((transport ends).map m))).trans
      ((sampledReadback ends move one).trans
        ((congrArg (denoted ends) (((spans ends).then_id move).trans ((spans ends).id_then move).symm)).trans
          (sample_post ends ((spans ends).id ((transport ends).obj X)) f).symm)))

/-- Ordinary localization equivalence with the original marks. The
    constructions are natural at arbitrary strict earlier arrows,
    including arrows that have no Cartesian endpoint lift. -/
def equivalenceFromInversions : LocalizedEquivalence.Data (R ends) (L ends) where
  forward := realization ends lineOld
  backward := localizedTransport ends
  unit := Localization.transformation (spanMarks ends)
    (F := Nerve.identity (R ends)) (G := (realization ends lineOld).comp (localizedTransport ends))
    (fun S₀ => (spanGraph ends).map (centerRoute S₀)) (unit_original ends lineOld)
  counit := Localization.transformation (C := lines ends) (lineMarks ends)
    (F := (localizedTransport ends).comp (realization ends lineOld)) (G := Nerve.identity (L ends))
    (fun X => (lineGraph ends).map (receive ends X)) (counit_original ends lineOld)
  unitInverse := centre
  counitInverse X := lineOld (receive ends X) (P.identityMarked X.old)

end Inversion

/-- Varying transport is an equivalence of the original ordinary
    marked localizations when the two endpoint diagrams preserve
    relative uniform fillers along earlier marks. The proof uses
    neither absolute endpoint contractions nor endpoint Cartesian
    lifts. In particular it applies to the checked structural
    endpoint diagrams. -/
def equivalence
    (relative : ∀ side, SignatureNativeCheckedEndpointMatchingUniform.Preserves (P := P) (ends side)) :
    LocalizedEquivalence.Data (R ends) (L ends) :=
  equivalenceFromInversions ends
    (fun a mark => SignatureNativeVaryingMarkedTransportInverses.inverseOverMarked a mark
      (fun side => Classical.choice (relative side a.native.old mark)))
    SignatureNativeVaryingMarkedTransportInverses.centerRouteInverse

section Checked

open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeRawNamedCodeIdentity (Checked)
open SignatureNativeCheckedEndpointMatchingUniform (Certificate namedEnds)

variable {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope} {first last : RawTerm}

/-- The ordinary comparison applies to the exact two endpoints of
    an original checked code-identity head with their checked
    structural certificates. -/
def checkedEquivalence (head : Checked host site first last)
    (lower : Certificate head.lower.tree) (upper : Certificate head.upper.tree) :
    LocalizedEquivalence.Data (R head.ends) (L head.ends) :=
  equivalence head.ends (namedEnds head lower upper)

end Checked
end
end NatCubical.Glue.Sections.SignatureNativeVaryingTransportLocalization
