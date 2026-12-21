import CubicalSignatureNativeFixedCodeLineTransport
import CubicalSignatureNativeCodeLineClockSpan
import CubicalSignatureNativePrefixCodeLineKanRealignment
import CubicalSignatureNativePrefixFiniteCellAttachments

namespace NatCubical.Glue.Sections.SignatureNativeSignedSpanGlueData

open BoundSides (CubeSub Dimension)
open SignatureIdentityCompiler (Context)
open RelativeMapHomotopy (endPosition)
open SignatureNativeCodeLinePullbacks (Cylinder endpointMap)
open SignatureNativeCodeLineClockSpan (intervalDrop)
open SignatureNativeClockEndpoints (endPosition_restrict readSign readSign_end)
open SignatureNativePrefixCodeLineKanRealignment (signFace signFace_iff)
open SignatureNativePrefixFiniteCellAttachments (coproduct)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open SignatureNativeUniverseRoofs (Model Arrow)
open SignatureNativeFixedCodeLineTransport (EndpointSpan)

universe u

noncomputable section

variable (A : Context.{u})

/-- The actual cofibrant union of the two signed cylinder faces. -/
def guard : CofibrantParameterFace Cofibrations.original (Cylinder A) :=
  (signFace A false).union (signFace A true)

def face : Face (Cylinder A) := ⟨(guard A).Holds, (guard A).stable⟩

theorem sign_presented {d : Nat} (parameter : (Cylinder A).At d) :
    ∃ formula : Dimension d, Extent.atParameter (face A) parameter = Extent.formula formula := by
  obtain ⟨formula, given⟩ := (guard A).allows parameter
  refine ⟨formula, ?_⟩
  have equal : Extent.atParameter (face A) parameter = (guard A).extent parameter :=
    Extent.ext_holds fun sub => (guard A).restriction_holds parameter sub
  exact equal.trans given.symm

def faceTest : (face A).Test where
  exposed parameter := @decide _ ((guard A).test parameter CubeSub.identity)
  exposed_iff parameter := by
    letI := (guard A).test parameter CubeSub.identity
    exact Iff.of_eq decide_eq_true_eq

def sign {d : Nat} (point : (face A).context.At d) : Bool := readSign point.val.2

theorem sign_value {d : Nat} (point : (face A).context.At d) : point.val.2 = endPosition (sign A point) := by
  have visible : (signFace A false).Holds point.val ∨ (signFace A true).Holds point.val := point.property
  rcases visible with zero | one
  · have same := (signFace_iff A false point.val).mp zero
    have tag : sign A point = false := (congrArg readSign same).trans (readSign_end false)
    exact same.trans (congrArg endPosition tag.symm)
  · have same := (signFace_iff A true point.val).mp one
    have tag : sign A point = true := (congrArg readSign same).trans (readSign_end true)
    exact same.trans (congrArg endPosition tag.symm)

theorem sign_restrict {d e : Nat} (point : (face A).context.At d) (sub : CubeSub d e) :
    sign A ((face A).context.restrict point sub) = sign A point :=
  (congrArg readSign ((congrArg (fun tick => (representable 1).restrict tick sub) (sign_value A point)).trans
    (endPosition_restrict (sign A point) sub))).trans (readSign_end _)

def endpoint (side : Bool) : Map A (face A).context where
  apply point := ⟨(endpointMap A side).apply point, by
    have visible := (signFace_iff A side ((endpointMap A side).apply point)).mpr rfl
    cases side
    · exact Or.inl visible
    · exact Or.inr visible⟩
  natural point sub := Subtype.ext ((endpointMap A side).natural point sub)

theorem sign_endpoint (side : Bool) {d : Nat} (point : A.At d) : sign A ((endpoint A side).apply point) = side :=
  readSign_end side

theorem endpoint_sign {d : Nat} (point : (face A).context.At d) :
    (endpoint A (sign A point)).apply point.val.1 = point :=
  Subtype.ext (Prod.ext rfl (sign_value A point).symm)

variable {A} (ends : Bool → Model A)

/-- The partial family stores precisely the two prescribed signed totals. -/
abbrev part := coproduct (fun side => (ends side).family.total)

def partProjection : Map (part ends) (face A).context where
  apply point := (endpoint A point.1).apply point.2.1
  natural point sub := (endpoint A point.1).natural point.2.1 sub

def partChart (side : Bool) :
    FamilyMap (ends side).family.projection (partProjection ends) (endpoint A side) :=
  ⟨⟨fun point => ⟨side, point⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

private theorem chartTag (side : Bool) {d : Nat} (point : (part ends).At d) (parameter : A.At d)
    (same : (partProjection ends).apply point = (endpoint A side).apply parameter) : point.1 = side :=
  (sign_endpoint A point.1 point.2.1).symm.trans
    ((congrArg (sign A) same).trans (sign_endpoint A side parameter))

def partLift (side : Bool) : (partChart ends side).Lift where
  lift parameter value same := cast (congrArg (fun tag => (ends tag).family.total.At _) (chartTag ends side value parameter same)) value.2
  lift_parameter := by
    intro d parameter value same
    obtain ⟨tag, value⟩ := value
    have eq := chartTag ends side ⟨tag, value⟩ parameter same
    change tag = side at eq
    subst tag
    exact congrArg (fun cube => cube.val.1) same
  lift_value := by
    intro d parameter value same
    obtain ⟨tag, value⟩ := value
    have eq := chartTag ends side ⟨tag, value⟩ parameter same
    change tag = side at eq
    subst tag
    rfl
  ext _ same := eq_of_heq (Sigma.mk.inj same).2

variable (span : EndpointSpan ends)
  (sections : ∀ side, Arrow (ends side) span.apex)

abbrev ambient := span.apex.reindex (intervalDrop A)

private abbrev ambientChart := span.apex.family.reindexFamilyMap (intervalDrop A)

private def forwardAt (side : Bool) : Map (ends side).family.total (ambient ends span).family.total :=
  liftMap (span.apex.family.reindexLift (intervalDrop A))
    ((ends side).family.projection.thenMap (endpointMap A side)) (sections side).value (sections side).over

def forward : Map (part ends) (ambient ends span).family.total where
  apply point := (forwardAt ends span sections point.1).apply point.2
  natural point sub := (forwardAt ends span sections point.1).natural point.2 sub

theorem forward_base {d : Nat} (point : (part ends).At d) :
    ((forward ends span sections).apply point).1 = ((partProjection ends).apply point).val :=
  (span.apex.family.reindexLift (intervalDrop A)).lift_parameter ((partProjection ends).apply point).val
    ((sections point.1).value.apply point.2) ((sections point.1).over point.2)

theorem forward_value {d : Nat} (point : (part ends).At d) :
    (ambientChart ends span).value.apply ((forward ends span sections).apply point) = (sections point.1).value.apply point.2 :=
  (span.apex.family.reindexLift (intervalDrop A)).lift_value ((partProjection ends).apply point).val
    ((sections point.1).value.apply point.2) ((sections point.1).over point.2)

/-- The generic Glue data on the actual cylinder, over any native arity. -/
def data : Data (Cylinder A) (face A) where
  Base := (ambient ends span).family.total
  Part := part ends
  baseOver := (ambient ends span).family.projection
  partOver := ⟨fun point => ((partProjection ends).apply point).val, fun point sub =>
    congrArg Subtype.val ((partProjection ends).natural point sub)⟩
  supported point := ((partProjection ends).apply point).property
  forward := forward ends span sections
  over := forward_base ends span sections

theorem partProjection_exact : (data ends span sections).partFaceOver = partProjection ends :=
  Map.equal_of_apply_eq fun _ => rfl

/-- On the signed region read the apex value through the actual marked
    leg with the same sign. -/
def back (point : {a : (ambient ends span).family.total.At d // (face A).holds a.1}) : (part ends).At d :=
  let side := sign A ⟨point.val.1, point.property⟩
  ⟨side, (span.leg side).value.apply ((ambientChart ends span).value.apply point.val)⟩

theorem back_base (point : {a : (ambient ends span).family.total.At d // (face A).holds a.1}) :
    ((partProjection ends).apply (back ends span point)).val = point.val.1 := by
  let side := sign A ⟨point.val.1, point.property⟩
  exact (congrArg (endpointMap A side).apply ((span.leg side).over ((ambientChart ends span).value.apply point.val))).trans
    (congrArg Subtype.val (endpoint_sign A ⟨point.val.1, point.property⟩))

theorem back_forward (split : ∀ side, (sections side).thenFamily (span.leg side) =
    (SignatureNativeUniverseRoofs.category A).id (ends side)) (point : (part ends).At d) :
    back ends span ⟨(forward ends span sections).apply point,
      forward_base ends span sections point ▸ ((partProjection ends).apply point).property⟩ = point := by
  let atFace : (face A).context.At d := ⟨((forward ends span sections).apply point).1,
    forward_base ends span sections point ▸ ((partProjection ends).apply point).property⟩
  have faceEq : atFace = (partProjection ends).apply point := Subtype.ext (forward_base ends span sections point)
  have same : sign A atFace = point.1 := (congrArg (sign A) faceEq).trans (sign_endpoint A point.1 point.2.1)
  change (⟨sign A atFace, (span.leg (sign A atFace)).value.apply
    ((ambientChart ends span).value.apply ((forward ends span sections).apply point))⟩ : (part ends).At d) = point
  rw [same, forward_value]
  exact congrArg (Sigma.mk point.1) (congrArg (fun map : Arrow (ends point.1) (ends point.1) => map.value.apply point.2) (split point.1))

end
end NatCubical.Glue.Sections.SignatureNativeSignedSpanGlueData
