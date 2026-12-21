import CubicalSignatureNativeCartesianSpanRoofFibre

namespace NatCubical.Glue.Sections.SignatureNativeCartesianRoofTransportFibre

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint Model)
open SignatureNativeCodeLineFixedFibre (install read fibreCategory fixedEnds)
open SignatureNativeFixedCodeLineTransport (Line)
open SignatureNativeVaryingReedySpans (JointSpan transport includeFixed transport_readJoint)
open SignatureNativeVaryingSpanFixedComparison (readSpan)
open SignatureNativeVaryingCartesianLine (object projection projection_marked wholeLift)
open SignatureNativeVaryingTransportCartesian (middleLift)
open SignatureNativeVaryingCartesianRoofLegs (transport_factor)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)
open RoofLocalization (Functor)
open SignatureGraphRoofPostcomparison (render)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} {ends : Bool → Endpoint S}
  {W : P.models.Obj} {X Y : Model ends} (left : P.models.Hom W X.old) (right : P.models.Hom W Y.old)
  (leftEnds : ∀ side, ((ends side).change left).Lift) (rightEnds : ∀ side, ((ends side).change right).Lift)

private abbrev lineCategory := SignatureNativeCartesianLineRoofFibre.category (left := left) (right := right)

private abbrev spans := SignatureNativeVaryingReedySpans.category ends

private abbrev putLine := install ends W

/-- Read the exact transported span at the literal earlier model. Its
    joint Kan structure is the one of the original trajectory span. -/
def spanAt (F : Line (fixedEnds ends W)) :
    SignatureNativeEndpointSpanReedyFunctor.ReedySpan (fixedEnds ends W) :=
  ⟨readSpan ends ((transport ends).obj (putLine F)).span, transport_readJoint ends F⟩

private abbrev putSpan := (includeFixed ends W).obj

private abbrev leftModel := read ends (object X left leftEnds)
private abbrev rightModel := read ends (object Y right rightEnds)

abbrev leftProjection : (spans (ends := ends)).Hom
    (putSpan (spanAt (leftModel left leftEnds))) ((transport ends).obj X) :=
  (transport ends).map (projection X left leftEnds)

abbrev rightProjection : (spans (ends := ends)).Hom
    (putSpan (spanAt (rightModel right rightEnds))) ((transport ends).obj Y) :=
  (transport ends).map (projection Y right rightEnds)

private abbrev liftLeft := middleLift (projection X left leftEnds) (wholeLift X left leftEnds)
private abbrev liftRight := middleLift (projection Y right rightEnds) (wholeLift Y right rightEnds)

abbrev spanFibre :=
  SignatureNativeCartesianSpanRoofFibre.category
    (left := leftProjection left leftEnds) (right := rightProjection right rightEnds)

private def originalObj (roof : (lineCategory left right).Obj) :
    (spanFibre left right leftEnds rightEnds).Obj where
  apex := spanAt roof.apex
  incoming := (transport ends).map roof.incoming
  outgoing := (transport ends).map roof.outgoing
  incoming_old := roof.incoming_old
  outgoing_old := roof.outgoing_old
  incoming_mark := SignatureNativeVaryingSignedSpanCategory.transport_marked ends _ roof.incoming_mark

/-- Transport the original varying roof, keeping both of its earlier
    arrows, the marked left leg, and every vertical refinement. -/
def originalTransport : Functor (lineCategory left right) (spanFibre left right leftEnds rightEnds) where
  obj := originalObj left right leftEnds rightEnds
  map refine_ :=
    ⟨⟨(transport ends).map refine_.value.val, refine_.value.property⟩,
      ((transport ends).map_comp _ _).symm.trans (congrArg (transport ends).map refine_.left),
      ((transport ends).map_comp _ _).symm.trans (congrArg (transport ends).map refine_.right)⟩
  map_id A := SignatureNativeCartesianSpanRoofFibre.Move.ext
    (Subtype.ext ((transport ends).map_id (putLine A.apex)))
  map_comp f g := SignatureNativeCartesianSpanRoofFibre.Move.ext
    (Subtype.ext ((transport ends).map_comp f.value.val g.value.val))

private abbrev lineVertical := fibreCategory ends W
private abbrev spanVertical := SignatureNativeCartesianSpanRoofFibre.vertical ends W

/-- Transport on the literal fixed-model fibre, with each arrow's
    earlier component still exactly the identity. -/
def verticalTransport : Functor (lineVertical (ends := ends) (W := W)) (spanVertical (ends := ends) (W := W)) where
  obj := spanAt
  map f := ⟨(transport ends).map f.val, f.property⟩
  map_id A := Subtype.ext ((transport ends).map_id (putLine A))
  map_comp f g := Subtype.ext ((transport ends).map_comp f.val g.val)

private abbrev lineMark {A D : (lineVertical (ends := ends) (W := W)).Obj}
    (move : (lineVertical (ends := ends) (W := W)).Hom A D) :=
  SignatureNativeMixedCodeLineExtension.Marked P ends move.val

private abbrev spanMark {A D : (spanVertical (ends := ends) (W := W)).Obj}
    (move : (spanVertical (ends := ends) (W := W)).Hom A D) :=
  SignatureNativeVaryingSignedSpanCategory.Marked ends move.val

abbrev fixedTransport :=
  render (verticalTransport (ends := ends) (W := W)) lineMark spanMark
    (fun _ mark => SignatureNativeVaryingSignedSpanCategory.transport_marked ends _ mark)
    (leftModel left leftEnds) (rightModel right rightEnds)

private abbrev factorLines :=
  SignatureNativeCartesianLineRoofFibre.factorRoofs left right leftEnds rightEnds

private abbrev factorSpans :=
  SignatureNativeCartesianSpanRoofFibre.factorRoofs
    (leftProjection left leftEnds) (rightProjection right rightEnds)
    (liftLeft left leftEnds) (liftRight right rightEnds) leftEnds rightEnds

private theorem roof_ext {A D : (SignatureNativeCartesianSpanRoofFibre.fixedRoofs
    (leftProjection left leftEnds) (rightProjection right rightEnds)).Obj}
    (apex : A.apex = D.apex) (incoming : HEq A.left D.left) (outgoing : HEq A.right D.right) : A = D := by
  cases A
  cases D
  cases apex
  cases incoming
  cases outgoing
  rfl

private theorem object_compare (roof : (lineCategory left right).Obj) :
    (factorSpans left right leftEnds rightEnds).obj ((originalTransport left right leftEnds rightEnds).obj roof) =
      (fixedTransport left right leftEnds rightEnds).obj ((factorLines left right leftEnds rightEnds).obj roof) :=
  roof_ext left right leftEnds rightEnds rfl
    (heq_of_eq (Subtype.ext (transport_factor X left leftEnds roof.incoming (P.models.id W)
      (roof.incoming_old.trans (P.models.id_then left).symm)).symm))
    (heq_of_eq (Subtype.ext (transport_factor Y right rightEnds roof.outgoing (P.models.id W)
      (roof.outgoing_old.trans (P.models.id_then right).symm)).symm))

private theorem move_ext {A D A' D' : (SignatureNativeCartesianSpanRoofFibre.fixedRoofs
    (leftProjection left leftEnds) (rightProjection right rightEnds)).Obj}
    {first : Cocycle.Refinement spanMark A D} {next : Cocycle.Refinement spanMark A' D'}
    (sameA : A = A') (sameD : D = D') (same : HEq first.value next.value) : HEq first next := by
  cases sameA
  cases sameD
  exact heq_of_eq (Cocycle.Refinement.ext spanMark (eq_of_heq same))

/-- The comparison of strict roof fibres commutes with original
    transport before localization. In particular the induced square of
    their nerves keeps every original simplex and every restriction. -/
theorem commutes :
    (originalTransport left right leftEnds rightEnds).comp (factorSpans left right leftEnds rightEnds) =
      (factorLines left right leftEnds rightEnds).comp (fixedTransport left right leftEnds rightEnds) :=
  Functor.ext_pointwise (object_compare left right leftEnds rightEnds) fun {A D} _ =>
    move_ext left right leftEnds rightEnds (object_compare left right leftEnds rightEnds A)
      (object_compare left right leftEnds rightEnds D) HEq.rfl

end
end NatCubical.Glue.Sections.SignatureNativeCartesianRoofTransportFibre
