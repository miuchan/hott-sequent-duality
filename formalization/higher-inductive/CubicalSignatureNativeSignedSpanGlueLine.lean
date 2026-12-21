import CubicalSignatureNativeSignedSpanGlueFibreExtension
import CubicalSignatureNativeSignedSpanSmallGlue

namespace NatCubical.Glue.Sections.SignatureNativeSignedSpanGlueLine

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeCodeLinePullbacks (Cylinder endpointMap)
open SignatureNativeSignedSpanGlueData (face data partProjection partLift endpoint)
open SignatureNativeSignedDisplayRealignment (EndpointIso prescribedInclude prescribedInclude_exact wholeIso)
open SignatureNativeFixedCodeLineTransport (EndpointSpan Line)
open SignatureNativeUniverseRoofs (Model Arrow category)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u

noncomputable section

variable {A : Context.{u}} {ends : Bool → Model A} (span : EndpointSpan ends) (sections : ∀ side, Arrow (ends side) span.apex)

abbrev raw := data ends span sections

private abbrev originalPart (side : Bool) {d : Nat} (point : (ends side).family.total.At d) :
    (raw span sections).PartAt ((endpointMap A side).apply point.1) := ⟨⟨side, point⟩, rfl⟩

/-- The literal insertion of an original signed member in raw Glue. -/
def rawSigned (side : Bool) : FamilyMap (ends side).family.projection (raw span sections).contextMap (endpointMap A side) where
  value := ⟨fun point => ⟨(endpointMap A side).apply point.1,
    (raw span sections).fromPart (originalPart span sections side point)⟩, fun point sub => by
      have base := (endpointMap A side).natural point.1 sub
      apply Sigma.ext base
      apply Data.Value.heq_components base
      · exact (raw span sections).forward.natural ⟨side, point⟩ sub
      · intro e next before after
        exact ((raw span sections).Part.compose ⟨side, point⟩ sub next).symm⟩
  over _ := rfl

private def partOnFace {d : Nat} (p : {point : (raw span sections).glued.At d // (face A).holds point.1}) :
    (raw span sections).Part.At d := (p.val.2.openAt p.property).val

private theorem signed_injective (side : Bool) {d : Nat} {left right : (ends side).family.total.At d}
    (same : (rawSigned span sections side).value.apply left = (rawSigned span sections side).value.apply right) : left = right := by
  let first : {point : (raw span sections).glued.At d // (face A).holds point.1} :=
    ⟨(rawSigned span sections side).value.apply left, ((endpoint A side).apply left.1).property⟩
  let next : {point : (raw span sections).glued.At d // (face A).holds point.1} :=
    ⟨(rawSigned span sections side).value.apply right, ((endpoint A side).apply right.1).property⟩
  have eq : partOnFace span sections first = partOnFace span sections next :=
    congrArg (partOnFace span sections) (Subtype.ext same)
  have leftRead : partOnFace span sections first = ⟨side, left⟩ :=
    congrArg Subtype.val ((raw span sections).openAt_fromPart (originalPart span sections side left) first.property)
  have rightRead : partOnFace span sections next = ⟨side, right⟩ :=
    congrArg Subtype.val ((raw span sections).openAt_fromPart (originalPart span sections side right) next.property)
  exact eq_of_heq (Sigma.mk.inj (leftRead.symm.trans (eq.trans rightRead))).2

private abbrev exposed (side : Bool) (parameter : A.At d) (value : (raw span sections).glued.At d)
    (named : value.1 = (endpointMap A side).apply parameter) : (face A).holds value.1 :=
  named.symm ▸ ((endpoint A side).apply parameter).property

private abbrev openPart (side : Bool) (parameter : A.At d) (value : (raw span sections).glued.At d)
    (named : value.1 = (endpointMap A side).apply parameter) :=
  value.2.openAt (exposed span sections side parameter value named)

private theorem partFitting (side : Bool) (parameter : A.At d) (value : (raw span sections).glued.At d)
    (named : value.1 = (endpointMap A side).apply parameter) :
    (partProjection ends).apply (openPart span sections side parameter value named).val = (endpoint A side).apply parameter :=
  Subtype.ext ((openPart span sections side parameter value named).property.trans named)

private def liftSigned (side : Bool) (parameter : A.At d) (value : (raw span sections).glued.At d)
    (named : value.1 = (endpointMap A side).apply parameter) : (ends side).family.total.At d :=
  (partLift ends side).lift parameter (openPart span sections side parameter value named).val
    (partFitting span sections side parameter value named)

private theorem liftSigned_base (side : Bool) (parameter : A.At d) (value : (raw span sections).glued.At d)
    (named : value.1 = (endpointMap A side).apply parameter) : (liftSigned span sections side parameter value named).1 = parameter :=
  (partLift ends side).lift_parameter parameter (openPart span sections side parameter value named).val
    (partFitting span sections side parameter value named)

private theorem liftSigned_value (side : Bool) (parameter : A.At d) (value : (raw span sections).glued.At d)
    (named : value.1 = (endpointMap A side).apply parameter) :
    (rawSigned span sections side).value.apply (liftSigned span sections side parameter value named) = value := by
  let chosen := liftSigned span sections side parameter value named
  let piece := openPart span sections side parameter value named
  have name : (endpointMap A side).apply chosen.1 = value.1 :=
    (congrArg (endpointMap A side).apply (liftSigned_base span sections side parameter value named)).trans named.symm
  have samePart : (originalPart span sections side chosen).val = piece.val := (partLift ends side).lift_value _ _ _
  have recover := (raw span sections).fromPart_openAt value.2 (exposed span sections side parameter value named)
  refine Sigma.ext name (Data.Value.heq_components name ?_ ?_)
  · exact (congrArg (raw span sections).forward.apply samePart).trans (congrArg Data.Value.base recover)
  · intro e sub before after
    exact (congrArg (fun p => (raw span sections).Part.restrict p sub) samePart).trans
      (congrArg (fun p : (raw span sections).Value value.1 => p.pieces sub after) recover)

/-- The original endpoint is the actual Cartesian pullback of raw Glue
    over its signed face, before resizing or Kan realignment. -/
def rawSignedLift (side : Bool) : (rawSigned span sections side).Lift where
  lift := liftSigned span sections side
  lift_parameter := liftSigned_base span sections side
  lift_value := liftSigned_value span sections side
  ext _ same := signed_injective span sections side same

section Realignment

variable (extension : Data.FibreExtension (data := raw span sections) (cof := Cofibrations.original))

private abbrev small : SignatureNativeFibrewiseSmallGlue.SmallFibres (raw span sections) :=
  SignatureNativeSignedSpanSmallGlue.small ends span sections
private abbrev basic := SignatureNativeSignedSpanSmallGlue.model ends span sections extension
private abbrev chart := SignatureNativeSignedSpanSmallGlue.chart ends span sections
private abbrev encode := SignatureNativeFibrewiseSmallGlue.encode (raw span sections) (small span sections)

private def encodeLift : (encode span sections).Lift where
  lift _ point _ := (chart span sections).forward.apply point
  lift_parameter _ _ named := named
  lift_value _ point _ := (chart span sections).backward_forward point
  ext _ equal := ((chart span sections).forward_backward _).symm.trans
    ((congrArg (chart span sections).forward.apply equal).trans ((chart span sections).forward_backward _))

private abbrev signed (side : Bool) := (rawSigned span sections side).thenFamily (encode span sections)
private abbrev signedLift (side : Bool) := (rawSignedLift span sections side).thenLift (encodeLift span sections)
private abbrev restrictSigned (side : Bool) := (basic span sections extension).family.reindexFamilyMap (endpointMap A side)
private abbrev restrictLift (side : Bool) := (basic span sections extension).family.reindexLift (endpointMap A side)

private def toSide (side : Bool) : Map ((basic span sections extension).reindex (endpointMap A side)).family.total
    (ends side).family.total :=
  liftMap (signedLift span sections side) ((basic span sections extension).reindex (endpointMap A side)).family.projection
    (restrictSigned span sections extension side).value (restrictSigned span sections extension side).over

private def fromSide (side : Bool) : Map (ends side).family.total ((basic span sections extension).reindex (endpointMap A side)).family.total :=
  liftMap (restrictLift span sections extension side) (ends side).family.projection
    (signed span sections side).value (signed span sections side).over

private theorem toSide_base (side : Bool) {d : Nat} (point : ((basic span sections extension).reindex (endpointMap A side)).family.total.At d) :
    ((toSide span sections extension side).apply point).1 = point.1 :=
  (signedLift span sections side).lift_parameter _ _ ((restrictSigned span sections extension side).over point)

private theorem toSide_reads (side : Bool) {d : Nat}
    (point : ((basic span sections extension).reindex (endpointMap A side)).family.total.At d) :
    (signed span sections side).value.apply ((toSide span sections extension side).apply point) =
      (restrictSigned span sections extension side).value.apply point :=
  (signedLift span sections side).lift_value _ _ ((restrictSigned span sections extension side).over point)

private theorem fromSide_base (side : Bool) {d : Nat} (point : (ends side).family.total.At d) :
    ((fromSide span sections extension side).apply point).1 = point.1 :=
  (restrictLift span sections extension side).lift_parameter _ _ ((signed span sections side).over point)

private theorem fromSide_reads (side : Bool) {d : Nat} (point : (ends side).family.total.At d) :
    (restrictSigned span sections extension side).value.apply ((fromSide span sections extension side).apply point) =
      (signed span sections side).value.apply point :=
  (restrictLift span sections extension side).lift_value _ _ ((signed span sections side).over point)

/-- Both signed restrictions compare with their original prescribed
    endpoint by the two exact Cartesian lifts, after the fibre resizing. -/
def compare (side : Bool) : EndpointIso (basic span sections extension).family (fun tag => (ends tag).family) side where
  iso := ⟨toSide span sections extension side, fromSide span sections extension side,
    fun point => (restrictLift span sections extension side).ext
      ((fromSide_base span sections extension side _).trans (toSide_base span sections extension side point))
      ((fromSide_reads span sections extension side _).trans (toSide_reads span sections extension side point)),
    fun point => (signedLift span sections side).ext
      ((toSide_base span sections extension side _).trans (fromSide_base span sections extension side point))
      ((toSide_reads span sections extension side _).trans (fromSide_reads span sections extension side point))⟩
  over := Map.equal_of_apply_eq (toSide_base span sections extension side)

/-- The formed Glue line has the original two displayed endpoints and
    exactly their prescribed chosen Kan operations. -/
def line : Line ends where
  whole := SignatureNativePrefixCodeLineKanRealignment.fibrant (basic span sections extension) ends (compare span sections extension)
  atEnd := SignatureNativePrefixCodeLineKanRealignment.atEnd (basic span sections extension) ends (compare span sections extension)

private abbrev alignedChart := wholeIso (basic span sections extension).family (fun side => (ends side).family)
  (compare span sections extension)

/-- Read the realigned small signed line in the original raw Glue
    presentation, keeping its complete cube data. -/
def newLineToRaw : Iso (line span sections extension).whole.family.total (raw span sections).glued where
  forward := (alignedChart span sections extension).backward.thenMap (chart span sections).forward
  backward := (chart span sections).backward.thenMap (alignedChart span sections extension).forward
  backward_forward point := (congrArg (alignedChart span sections extension).forward.apply
    ((chart span sections).backward_forward ((alignedChart span sections extension).backward.apply point))).trans
    ((alignedChart span sections extension).forward_backward point)
  forward_backward point := (congrArg (chart span sections).forward.apply
    ((alignedChart span sections extension).backward_forward ((chart span sections).backward.apply point))).trans
    ((chart span sections).forward_backward point)

theorem newLineToRaw_over : (newLineToRaw span sections extension).forward.thenMap (raw span sections).contextMap =
    (line span sections extension).whole.family.projection := rfl

private theorem inclusion_eq (side : Bool) : (line span sections extension).include side =
    prescribedInclude (basic span sections extension).family (fun tag => (ends tag).family) (compare span sections extension) side := by
  have realized {T : Displayed.{u+1,u} (Cylinder A)} {E : Displayed.{u+1,u} A}
      (same : T.reindex (endpointMap A side) = E) :
      T.realizedMap (endpointMap A side) same =
        cast (congrArg (fun family => FamilyMap family.projection T.projection (endpointMap A side)) same)
          (T.reindexFamilyMap (endpointMap A side)) := by
    cases same
    rfl
  exact (realized (congrArg Fibrant.family ((line span sections extension).atEnd side))).trans
    (prescribedInclude_exact (basic span sections extension).family (fun tag => (ends tag).family) (compare span sections extension) side).symm

/-- After the declared endpoint's chosen Kan operations have been
    realigned, its actual inclusion still reads the literal `fromPart`
    at the same sign in the original raw Glue. -/
theorem include_reads (side : Bool) {d : Nat} (point : (ends side).family.total.At d) :
    (newLineToRaw span sections extension).forward.apply (((line span sections extension).include side).value.apply point) =
      (rawSigned span sections side).value.apply point := by
  rw [inclusion_eq span sections extension side]
  let old := (restrictSigned span sections extension side).value.apply ((fromSide span sections extension side).apply point)
  change (chart span sections).forward.apply ((alignedChart span sections extension).backward.apply
    ((alignedChart span sections extension).forward.apply old)) = _
  rw [(alignedChart span sections extension).backward_forward]
  exact (congrArg (chart span sections).forward.apply (fromSide_reads span sections extension side point)).trans
    ((chart span sections).forward_backward ((rawSigned span sections side).value.apply point))

end Realignment

end
end NatCubical.Glue.Sections.SignatureNativeSignedSpanGlueLine
