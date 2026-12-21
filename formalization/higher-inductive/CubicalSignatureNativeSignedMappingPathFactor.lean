import CubicalSignatureNativeSignedRestrictionUniform
import CubicalSignatureNativeSignedCartesianRealignment
import CubicalSignatureNativeMappingPathFibreExtension

namespace NatCubical.Glue.Sections.SignatureNativeSignedMappingPathFactor

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeCodeLinePullbacks (Cylinder endpointMap)
open SignatureNativeFixedCodeLineTransport (Line Move category)
open SignatureNativeUniverseRoofs (Model Arrow Marked)
open SignatureNativeUniverseMappingPaths (triples first last graph graph_first graph_last firstUniform)
open SignatureNativeSignedRestriction
  (Inclusions AtSigns display embed insert insertLift lineLift signedNamed factor uniformProjection)
open SignatureNativePrefixCodeLineKanRealignment (signFace)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open RoofLocalization (Inverse)
open GuardedCarrierReflection.Localization (includeMaps MarkedFactor)

universe u

noncomputable section

variable {A : Context.{u}} {ends : Bool → Model A} {X Y : Line ends} (f : Move ends X Y)

def signed : Inclusions (triples f.whole) ends := fun side => (X.include side).thenFamily (graph f.whole)

theorem first_signed (side : Bool) {d : Nat} (point : (ends side).family.total.At d) :
    (first f.whole).value.apply ((signed f side).value.apply point) = (X.include side).value.apply point :=
  congrArg (fun map : Arrow X.whole X.whole => map.value.apply ((X.include side).value.apply point)) (graph_first f.whole)

theorem last_signed (side : Bool) {d : Nat} (point : (ends side).family.total.At d) :
    (last f.whole).value.apply ((signed f side).value.apply point) = (Y.include side).value.apply point :=
  (congrArg (fun map : Arrow X.whole Y.whole => map.value.apply ((X.include side).value.apply point)) (graph_last f.whole)).trans
    (congrArg (fun map => map.apply point) (f.signed side))

private theorem signed_injective (side : Bool) {d : Nat} : Function.Injective (@(signed f side).value.apply d) := by
  intro x y same
  apply X.include_injective side
  exact (first_signed f side x).symm.trans
    ((congrArg (first f.whole).value.apply same).trans (first_signed f side y))

private def rawFirstUniform :=
  uniformProjection (signed f) (first f.whole) (first_signed f) (firstUniform f.whole)

private def basic : Model (Cylinder A) :=
  ⟨display (signed f), DependentSum.composedKan X.whole.kan (rawFirstUniform f).kan⟩

private def cartesian (side : Bool) := insertLift (signed f) side (@signed_injective A ends X Y f side)

private abbrev alignment := SignatureNativeSignedCartesianRealignment.chart
  (basic f) (insert (signed f)) (cartesian f)

/-- The signed mapping-path carrier is fibrant and has literally the
    original signed endpoints, with their chosen Kan operations. -/
def middle : Line ends :=
  SignatureNativeSignedCartesianRealignment.line (basic f) (insert (signed f)) (cartesian f)

private theorem include_reads (side : Bool) {d : Nat} (point : (ends side).family.total.At d) :
    (alignment f).forward.apply (((middle f).include side).value.apply point) =
      (insert (signed f) side).value.apply point :=
  SignatureNativeSignedCartesianRealignment.include_reads (basic f) (insert (signed f)) (cartesian f) side point

private def chart : Arrow (middle f).whole (basic f) :=
  ⟨(alignment f).forward, fun point =>
    congrArg (fun map => map.apply point)
      (SignatureNativeSignedCartesianRealignment.chart_over (basic f) (insert (signed f)) (cartesian f))⟩

/-- Read the complete ambient triple from an aligned signed path. -/
def read : Arrow (middle f).whole (triples f.whole) := (chart f).thenFamily (embed (signed f))

theorem read_signed (side : Bool) {d : Nat} (point : (ends side).family.total.At d) :
    (read f).value.apply (((middle f).include side).value.apply point) = (signed f side).value.apply point :=
  congrArg (embed (signed f)).value.apply (include_reads f side point)

theorem read_injective {d : Nat} : Function.Injective (@(read f).value.apply d) := by
  intro first next same
  exact ((alignment f).backward_forward first).symm.trans
    ((congrArg (alignment f).backward.apply (SignatureNativeSignedRestriction.embed_injective _ same)).trans
      ((alignment f).backward_forward next))

/-- Name one ambient triple whose signed restrictions are prescribed. -/
def nameCube {d : Nat} (point : (triples f.whole).family.total.At d) (seen : AtSigns (signed f) point) :
    (middle f).whole.family.total.At d :=
  (alignment f).backward.apply (SignatureNativeSignedRestriction.take (signed f) point seen)

theorem read_nameCube {d : Nat} (point : (triples f.whole).family.total.At d) (seen : AtSigns (signed f) point) :
    (read f).value.apply (nameCube f point seen) = point :=
  congrArg (embed (signed f)).value.apply ((alignment f).forward_backward _)

theorem nameCube_over {d : Nat} (point : (triples f.whole).family.total.At d) (seen : AtSigns (signed f) point) :
    (nameCube f point seen).1 = point.1 :=
  ((read f).over (nameCube f point seen)).symm.trans (congrArg Sigma.fst (read_nameCube f point seen))

/-- Restrict any projection whose two endpoint computations hold
    literally to the signed carrier and reapply the exact alignment. -/
private def toLine {Z : Line ends} (map : Arrow (triples f.whole) Z.whole)
    (commutes : ∀ (side : Bool) {d : Nat} (point : (ends side).family.total.At d),
      map.value.apply ((signed f side).value.apply point) = (Z.include side).value.apply point) :
    Move ends (middle f) Z where
  whole := (chart f).thenFamily ((embed (signed f)).thenFamily map)
  signed side := Map.equal_of_apply_eq fun point =>
    (congrArg (fun value => map.value.apply ((embed (signed f)).value.apply value)) (include_reads f side point)).trans
      (commutes side point)

def left : Move ends (middle f) X := toLine f (first f.whole) (first_signed f)

def right : Move ends (middle f) Y := toLine f (last f.whole) (last_signed f)

theorem read_first : (read f).thenFamily (first f.whole) = (left f).whole := rfl

theorem read_last : (read f).thenFamily (last f.whole) = (right f).whole := rfl

private theorem move_atSigns {R : Line ends} (arrow : Arrow R.whole (triples f.whole))
    (reads : ∀ side {d} (point : (ends side).family.total.At d),
      arrow.value.apply ((R.include side).value.apply point) = (signed f side).value.apply point)
    {d : Nat} (point : R.whole.family.total.At d) : AtSigns (signed f) (arrow.value.apply point) := by
  intro e sub side active
  let value := R.whole.family.total.restrict point sub
  have visible : (signFace A side).Holds value.1 :=
    (congrArg (fun base => (signFace A side).Holds ((Cylinder A).restrict base sub)) (arrow.over point)).mp active
  let named := (signedNamed value.1 side visible).symm
  let chosen := (lineLift R side).lift value.1.1 value named
  exact ⟨chosen, (reads side chosen).symm.trans
    ((congrArg arrow.value.apply ((lineLift R side).lift_value _ _ _)).trans (arrow.value.natural point sub).symm)⟩

private theorem graph_atSigns {d : Nat} (point : X.whole.family.total.At d) :
    AtSigns (signed f) ((graph f.whole).value.apply point) :=
  move_atSigns f (graph f.whole) (fun _ {_} _ => rfl) point

private def rawGraph := factor (signed f) (graph f.whole) (graph_atSigns f)

private def unchart : Arrow (basic f) (middle f).whole :=
  ⟨(alignment f).backward, fun point =>
    ((chart f).over ((alignment f).backward.apply point)).symm.trans
      (congrArg (basic f).family.projection.apply ((alignment f).forward_backward point))⟩

section Name

variable {R : Line ends} (arrow : Arrow R.whole (triples f.whole))
  (reads : ∀ side {d} (point : (ends side).family.total.At d),
    arrow.value.apply ((R.include side).value.apply point) = (signed f side).value.apply point)

private abbrev named := factor (signed f) arrow (move_atSigns f arrow reads)

/-- A map into the actual triples whose signed restrictions are the
    prescribed constant paths is a strict map into the signed factor. -/
def nameMove : Move ends R (middle f) where
  whole := (named f arrow reads).thenFamily (unchart f)
  signed side := Map.equal_of_apply_eq fun point => by
    let before := (named f arrow reads).value.apply ((R.include side).value.apply point)
    let after := ((middle f).include side).value.apply point
    have same : before = (insert (signed f) side).value.apply point :=
      SignatureNativeSignedRestriction.embed_injective _ (reads side point)
    exact (congrArg (alignment f).backward.apply (same.trans (include_reads f side point).symm)).trans
      ((alignment f).backward_forward after)

theorem nameMove_reads : (nameMove f arrow reads).whole.thenFamily (read f) = arrow :=
  FamilyMap.equal_of_value_eq fun point => congrArg (embed (signed f)).value.apply
    ((alignment f).forward_backward ((named f arrow reads).value.apply point))

theorem nameMove_left : ((category ends).thenDo (nameMove f arrow reads) (left f)).whole = arrow.thenFamily (first f.whole) :=
  FamilyMap.equal_of_value_eq fun point => congrArg
    (fun value => (first f.whole).value.apply ((embed (signed f)).value.apply value))
    ((alignment f).forward_backward ((named f arrow reads).value.apply point))

theorem nameMove_right : ((category ends).thenDo (nameMove f arrow reads) (right f)).whole = arrow.thenFamily (last f.whole) :=
  FamilyMap.equal_of_value_eq fun point => congrArg
    (fun value => (last f.whole).value.apply ((embed (signed f)).value.apply value))
    ((alignment f).forward_backward ((named f arrow reads).value.apply point))

end Name

def graphMove : Move ends X (middle f) where
  whole := (rawGraph f).thenFamily (unchart f)
  signed side := Map.equal_of_apply_eq fun point => by
    let before := (alignment f).backward.apply ((rawGraph f).value.apply ((X.include side).value.apply point))
    let after := ((middle f).include side).value.apply point
    have reads : (alignment f).forward.apply before = (alignment f).forward.apply after :=
      ((alignment f).forward_backward ((rawGraph f).value.apply ((X.include side).value.apply point))).trans
        ((SignatureNativeSignedRestriction.embed_injective _ rfl).trans (include_reads f side point).symm)
    exact ((alignment f).backward_forward before).symm.trans
      ((congrArg (alignment f).backward.apply reads).trans ((alignment f).backward_forward after))

theorem graphMove_reads : (graphMove f).whole.thenFamily (read f) = graph f.whole :=
  FamilyMap.equal_of_value_eq fun point => congrArg (embed (signed f)).value.apply
    ((alignment f).forward_backward ((rawGraph f).value.apply point))

private theorem graph_toLine {Z : Line ends} (map : Arrow (triples f.whole) Z.whole)
    (commutes : ∀ (side : Bool) {d : Nat} (point : (ends side).family.total.At d),
      map.value.apply ((signed f side).value.apply point) = (Z.include side).value.apply point) :
    (graphMove f).whole.thenFamily (toLine f map commutes).whole = (graph f.whole).thenFamily map := by
  apply FamilyMap.equal_of_value_eq
  intro d point
  exact congrArg (fun value => map.value.apply ((embed (signed f)).value.apply value))
    ((alignment f).forward_backward ((rawGraph f).value.apply point))

theorem graph_left : (category ends).thenDo (graphMove f) (left f) = (category ends).id X :=
  Move.ext ends ((graph_toLine f (first f.whole) (first_signed f)).trans (graph_first f.whole))

theorem graph_right : (category ends).thenDo (graphMove f) (right f) = f :=
  Move.ext ends ((graph_toLine f (last f.whole) (last_signed f)).trans (graph_last f.whole))

private def alignedUniform {Z : Line ends} (map : Arrow (triples f.whole) Z.whole)
    (commutes : ∀ (side : Bool) {d : Nat} (point : (ends side).family.total.At d),
      map.value.apply ((signed f side).value.apply point) = (Z.include side).value.apply point)
    (uniform : UniformFillers (over := map.value) Cofibrations.original) :
    UniformFillers (over := (toLine f map commutes).whole.value) Cofibrations.original :=
  UniformFillers.retract (larger := ((embed (signed f)).thenFamily map).value)
    { intoDomain := (alignment f).forward
      backDomain := (alignment f).backward
      intoBase := Map.identityMap _
      backBase := Map.identityMap _
      intoSquare := fun _ => rfl
      backSquare := fun point => congrArg (fun value => map.value.apply ((embed (signed f)).value.apply value))
        ((alignment f).forward_backward point)
      domainCancel := (alignment f).backward_forward
      baseCancel := fun _ => rfl }
    (uniformProjection (signed f) map commutes uniform)

theorem left_marked : Marked (left f).whole :=
  ⟨alignedUniform f (first f.whole) (first_signed f) (firstUniform f.whole)⟩

/-- The actual ambient uniform projections become two original marked
    arrows in the strict fixed-signed category. -/
def markedFactor (uniform : UniformFillers (over := (last f.whole).value) Cofibrations.original) :
    MarkedFactor (C := category ends) (fun {Z W} (map : Move ends Z W) => Marked map.whole) f :=
  ⟨middle f, graphMove f, left f, right f, graph_left f, graph_right f,
    left_marked f,
    ⟨alignedUniform f (last f.whole) (last_signed f) uniform⟩⟩

def inverse (uniform : UniformFillers (over := (last f.whole).value) Cofibrations.original) :
    Inverse ((includeMaps (D := category ends) (fun {Z W} (map : Move ends Z W) => Marked map.whole)).map f) :=
  (markedFactor f uniform).inverse

/-- A CCHM extension of the actual ambient homotopy fibres suffices for
    inversion while strictly fixing both original signed endpoints. -/
def inverseOfFibreExtension
    (extension : Data.FibreExtension (data := Data.fullFibreData f.whole) (cof := Cofibrations.original)) :
    Inverse ((includeMaps (D := category ends) (fun {Z W} (map : Move ends Z W) => Marked map.whole)).map f) :=
  inverse f (SignatureNativeMappingPathFibreExtension.lastUniform f.whole extension)

end
end NatCubical.Glue.Sections.SignatureNativeSignedMappingPathFactor
