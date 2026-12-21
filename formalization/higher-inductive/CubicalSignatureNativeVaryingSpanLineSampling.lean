import CubicalSignatureNativeVaryingReedySpans
import CubicalSignatureNativeSpanToLineEvaluation
import CubicalSignatureTransportCommaContraction

namespace NatCubical.Glue.Sections.SignatureNativeVaryingSpanLineSampling

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow)
open SignatureNativePrefixCylinders (cylinder)
open SignatureNativePrefixUniverseVerticalMaps (write)
open SignatureNativeVaryingReedySpans (JointSpan transport)
open SignatureNativeVaryingSpanFixedComparison (readSpan)
open SignatureNativeCodeLineFixedFibre (install installedInclude fixedLeg)
open SignatureNativeVaryingCodeLineSpans (totalObject endpointArrow_trajectory totalMap_trajectory)
open SignatureNativeCodeLineTransportSpans (clock)
open SignatureNativeLinePathSpans (trajectory)
open SignatureNativeLineVariableClockEvaluation (clock_evaluate)
open SignatureNativePathInputRule (evaluateCube evaluateCube_map evaluateCube_natural evaluateCube_endpoint)
open RelativeMapHomotopy (endPosition)
open SignatureNativeMarkedSpanSections (sections section_leg)
open SignatureNativeMarkedSpanGlueRealization (realize comparison)
open SignatureNativeSpanToLineEvaluation (apexPoint apexPoint_over apexPoint_signed)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (endpoint)
open SignatureTransportCommaContraction (CenterChoice)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} {ends : Bool → Endpoint S}

abbrev realizedLine (X : JointSpan ends) : Model ends :=
  install ends X.span.middle.old (realize (readSpan ends X.span))

/-- The Glue centre in the varying category keeps the earlier model and
    both original endpoint diagrams. Its route is the fixed span unit
    viewed in the actual varying span category. -/
def centerRoute (X : JointSpan ends) : (SignatureNativeVaryingReedySpans.category ends).Hom
    X ((transport ends).obj (realizedLine X)) where
  middle := write X.span.middle.old (comparison (readSpan ends X.span)).value
  signed side := by
    apply SignatureNativePrefixUniverseModels.Arrow.ext
    · change P.models.thenDo (P.models.id X.span.middle.old) (P.models.id X.span.middle.old) =
        P.models.thenDo (X.span.leg side).old (P.models.id X.span.middle.old)
      exact congrArg (fun old => P.models.thenDo old (P.models.id X.span.middle.old)) (X.span.overId side).symm
    · have reads := congrArg FamilyMap.value ((comparison (readSpan ends X.span)).commutes side)
      exact (congrArg (comparison (readSpan ends X.span)).value.value.thenMap
          (fixedLeg (ends := ends) (old := X.span.middle.old) (realize (readSpan ends X.span)) side)).trans
        (reads.trans (congrArg (X.span.leg side).value.value.thenMap ((ends side).map_id _)).symm)

variable {X : JointSpan ends} {Y : Model ends}
  (f : (SignatureNativeVaryingReedySpans.category ends).Hom X ((transport ends).obj Y))

private abbrev full (Y : Model ends) := trajectory (clock (S.space Y.old)) Y.native.family

/-- Evaluate the target's actual named trajectory at the unchanged
    generalized clock, while its earlier coordinates follow the span map. -/
def sample {d : Nat} (point : X.span.middle.total.At d) (time : (representable 1).At d) :
    Y.native.total.At d :=
  evaluateCube Y.native.total ((full Y).apply (f.middle.value.value.apply point)) time

theorem sample_over {d : Nat} (point : X.span.middle.total.At d) (time : (representable 1).At d) :
    Y.native.projection.apply (sample f point time) = ((S.change f.middle.old).apply point.1, time) :=
  (evaluateCube_map Y.native.projection _ time).trans
    ((clock_evaluate ((f.middle.value.value.apply point).1) time).trans (Prod.ext (f.middle.value.over point) rfl))

theorem sample_natural {d e : Nat} (point : X.span.middle.total.At d) (time : (representable 1).At d)
    (sub : CubeSub d e) :
    Y.native.total.restrict (sample f point time) sub =
      sample f (X.span.middle.total.restrict point sub) ((representable 1).restrict time sub) :=
  (evaluateCube_natural Y.native.total _ time sub).trans
    (congrArg (fun line => evaluateCube Y.native.total line ((representable 1).restrict time sub))
      (((full Y).natural (f.middle.value.value.apply point) sub).trans
        (congrArg (full Y).apply (f.middle.value.value.natural point sub))))

theorem sample_signed (side : Bool) {d : Nat} (point : X.span.middle.total.At d) :
    sample f point (endPosition side) =
      (Y.includeEnd side).value.apply (((ends side).change f.middle.old).value.apply
        ((X.span.leg side).value.value.apply point)) :=
  (evaluateCube_endpoint Y.native.total _ side).trans
    ((endpointArrow_trajectory Y side (f.middle.value.value.apply point)).symm.trans
      (congrArg (Y.includeEnd side).value.apply (congrArg (fun move =>
        (SignatureNativePrefixUniverseModels.Arrow.value move).value.apply point) (f.signed side))))

theorem sample_target {Z : Model ends} (move : Arrow Y Z) {d : Nat} (point : X.span.middle.total.At d)
    (time : (representable 1).At d) :
    sample ((SignatureNativeVaryingReedySpans.category ends).thenDo f ((transport ends).map move)) point time =
      move.native.value.value.apply (sample f point time) :=
  (congrArg (fun line => evaluateCube Z.native.total line time)
    (totalMap_trajectory move (f.middle.value.value.apply point))).trans
      (evaluateCube_map move.native.value.value ((full Y).apply (f.middle.value.value.apply point)) time).symm

/-- A strict map of varying spans into the transport of a line produces
    a strict signed map from the actual Glue line. This retains the
    original earlier map and its two evaluated endpoint squares. -/
def toLine : Arrow (realizedLine X) Y where
  native :=
    ⟨f.middle.old, ⟨⟨fun point => sample f ((apexPoint (readSpan ends X.span)).apply point) point.1.2,
      fun point sub =>
        (sample_natural f ((apexPoint (readSpan ends X.span)).apply point) point.1.2 sub).trans
          (congrArg (fun named => sample f named ((representable 1).restrict point.1.2 sub))
            ((apexPoint (readSpan ends X.span)).natural point sub))⟩,
      fun point => (sample_over f ((apexPoint (readSpan ends X.span)).apply point) point.1.2).trans
        (Prod.ext (congrArg (S.change f.middle.old).apply (apexPoint_over (readSpan ends X.span) point)) rfl)⟩⟩
  atEnd side := Map.equal_of_apply_eq fun point => by
    let source := realizedLine X
    let signedPoint := (source.includeEnd side).value.apply point
    have time : signedPoint.1.2 = endPosition side := congrArg Prod.snd ((source.includeEnd side).over point)
    have apex : (apexPoint (readSpan ends X.span)).apply signedPoint =
        ((sections (readSpan ends X.span) side).value.apply point) :=
      (congrArg (fun map => (apexPoint (readSpan ends X.span)).apply (map.apply point))
        (installedInclude ends X.span.middle.old (realize (readSpan ends X.span)) side)).trans
          (apexPoint_signed (readSpan ends X.span) side point)
    have split : (X.span.leg side).value.value.apply ((sections (readSpan ends X.span) side).value.apply point) = point :=
      congrArg (fun arrow => (FamilyMap.value arrow).apply point)
        (section_leg (readSpan ends X.span) side)
    change sample f ((apexPoint (readSpan ends X.span)).apply signedPoint) signedPoint.1.2 = _
    rw [apex, time]
    exact
      (sample_signed f side _).trans (congrArg (fun value =>
        (Y.includeEnd side).value.apply (((ends side).change f.middle.old).value.apply value)) split)

/-- The sampler is strictly natural along the receiving line, including
    composition of arbitrary earlier arrows. -/
theorem toLine_natural {Z : Model ends} (move : Arrow Y Z) :
    toLine ((SignatureNativeVaryingReedySpans.category ends).thenDo f ((transport ends).map move)) =
      (toLine f).thenMap move :=
  Arrow.ext (SignatureNativePrefixUniverseModels.Arrow.ext rfl
    (Map.equal_of_apply_eq fun point => sample_target f move
      ((apexPoint (readSpan ends X.span)).apply point) point.1.2))

/-- The actual varying transport comma has the chosen Glue centre and
    a natural family of receiving arrows on its original strict maps. -/
def centerChoice (X : JointSpan ends) : CenterChoice (transport ends) X where
  center := ⟨realizedLine X, centerRoute X⟩
  choose Y := toLine Y.route
  natural move := (toLine_natural _ move.val).symm.trans (congrArg toLine move.property)

end
end NatCubical.Glue.Sections.SignatureNativeVaryingSpanLineSampling
