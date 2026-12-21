import CubicalSignatureNativeRelativeClockSections
import CubicalSignatureNativePiClockComparison

namespace NatCubical.Glue.Sections.SignatureNativeSignedClockFilling

open SignatureIdentityCompiler (Context)
open SignatureNativePathInputRule (Clock)
open SignatureNativePrefixSignedClockSystems (single_holds)
open SignatureNativeCodeLinePullbacks (Cylinder endpointMap)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open SignatureNativePiClockComparison (evaluate evaluate_signed clockLower clocked argumentClock lowerDrop lowerDropLift
  SignedChoiceAgreement signedRequest)
open SignatureNativeGuardedCellFilling (faceContext inclusion)
open SignatureNativeRelativeClockSections (Patch Prescribed signedFace argumentSection argumentSection_signed argumentSection_graph)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open CubicalMaps (Iso)
open BrownMappingPaths (paths endpoint applyPaths)
open DependentProduct (ArgumentSection matchingArgument)

universe u
noncomputable section

variable {A D : Context.{u}} {U : Fibrant.{u+1,u} A} {V : Fibrant.{u+1,u} D}
  (base : Map A (paths D)) (lower : Map U.family.total (paths V.family.total))
  (lowerBase : lower.thenMap (applyPaths V.family.projection) = U.family.projection.thenMap base)

abbrev Requests := V.family.projection.pullback (evaluate base)

/-- The actual clock of an argument matching request. -/
def clock : Map (Requests (V := V) base) Clock.{u} :=
  ⟨fun request => ⟨request.val.1.2⟩, fun _ _ => rfl⟩

/-- The original signed comparison and its original selected argument. -/
structure SignedData (side : Bool) where
  baseMap : Map A D
  comparison : FamilyMap U.family.projection V.family.projection baseMap
  baseRead : base.thenMap (endpoint D side) = baseMap
  lowerRead : lower.thenMap (endpoint V.family.total side) = comparison.value
  choice : ArgumentSection comparison

variable {base lower}

namespace SignedData

variable {side : Bool} (sign : SignedData base lower side)

private abbrev SignedFace (base : Map A (paths D)) (side : Bool) := faceContext (signedFace (clock (V := V) base) side)

private theorem reads_clock {d : Nat} (point : (SignedFace (V := V) base side).At d) :
    point.val.val.1 = (endpointMap A side).apply point.val.val.1.1 :=
  Prod.ext rfl ((single_holds side ((clock (V := V) base).apply point.val)).mp point.property)

/-- Read the original local argument request from the signed clock face. -/
def read : Map (SignedFace (V := V) base side) (V.family.projection.pullback sign.baseMap) where
  apply point := ⟨(point.val.val.1.1, point.val.val.2), point.val.property.trans
    ((congrArg (evaluate base).apply (reads_clock point)).trans
      (congrArg (fun map => map.apply point.val.val.1.1) ((evaluate_signed base side).trans sign.baseRead)))⟩
  natural _ _ := Subtype.ext rfl

/-- Name the same signed request on the original full clock matching face. -/
def name : Map (V.family.projection.pullback sign.baseMap) (SignedFace (V := V) base side) where
  apply point := ⟨signedRequest base side sign.baseRead point.val.1 point.val.2 point.property,
    (single_holds.{u} side ⟨(endpointMap A side |>.apply point.val.1).2⟩).mpr rfl⟩
  natural point sub := Subtype.ext (Subtype.ext (Prod.ext ((endpointMap A side).natural point.val.1 sub) rfl))

theorem name_read {d : Nat} (point : (SignedFace (V := V) base side).At d) :
    sign.name.apply (sign.read.apply point) = point :=
  Subtype.ext (Subtype.ext (Prod.ext (reads_clock point).symm rfl))

theorem read_name {d : Nat} (point : (V.family.projection.pullback sign.baseMap).At d) :
    sign.read.apply (sign.name.apply point) = point := rfl

/-- The original request is the entire signed face of the clock request. -/
def chart : Iso (V.family.projection.pullback sign.baseMap) (SignedFace (V := V) base side) :=
  ⟨sign.name, sign.read, sign.read_name, sign.name_read⟩

private def parameter : Map (SignedFace (V := V) base side) (Cylinder A) :=
  (inclusion _).thenMap (V.family.projection.pullbackProjection (evaluate base))

private abbrev value := sign.read.thenMap sign.choice.choose

private theorem value_over {d : Nat} (point : (SignedFace (V := V) base side).At d) :
    U.family.projection.apply (sign.value.apply point) = ((parameter (V := V) (base := base) (side := side)).apply point).1 :=
  sign.choice.parameter (sign.read.apply point)

private def chooseClock : Map (SignedFace (V := V) base side) (clocked U).family.total :=
  liftMap (lowerDropLift U) (parameter (V := V) (base := base) (side := side)) sign.value sign.value_over

private theorem choose_parameter {d : Nat} (point : (SignedFace (V := V) base side).At d) :
    (clocked U).family.projection.apply (sign.chooseClock.apply point) = point.val.val.1 :=
  (lowerDropLift U).lift_parameter _ _ (sign.value_over point)

theorem choose_drop {d : Nat} (point : (SignedFace (V := V) base side).At d) :
    (lowerDrop U).value.apply (sign.chooseClock.apply point) = sign.choice.choose.apply (sign.read.apply point) :=
  (lowerDropLift U).lift_value _ _ (sign.value_over point)

/-- A selected argument for the original signed comparison is an actual
    patch of the whole clock matching map. -/
def patch : Patch (matchingArgument (clockLower base lower lowerBase)) (signedFace (clock (V := V) base) side) where
  pick := sign.chooseClock
  over := Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext (sign.choose_parameter point) (by
    change (evaluate lower).apply ((argumentClock U).apply (sign.chooseClock.apply point)) = point.val.val.2
    have named : (argumentClock U).apply (sign.chooseClock.apply point) =
        (endpointMap U.family.total side).apply (sign.choice.choose.apply (sign.read.apply point)) :=
      Prod.ext (sign.choose_drop point)
        ((congrArg Prod.snd (sign.choose_parameter point)).trans (congrArg Prod.snd (reads_clock point)))
    exact (congrArg (evaluate lower).apply named).trans
      ((congrArg (fun map => map.apply (sign.choice.choose.apply (sign.read.apply point)))
        ((evaluate_signed lower side).trans sign.lowerRead)).trans (sign.choice.argument (sign.read.apply point)))))

end SignedData

variable (signs : ∀ s, SignedData base lower s)
  {graph : SignatureNativeRelativeClockSections.Face (Requests (V := V) base)}
  (graphPatch : Patch (matchingArgument (clockLower base lower lowerBase)) graph)
  (compatible : ∀ s, ((signs s).patch lowerBase).Agrees graphPatch)

def prescribed : Prescribed (matchingArgument (clockLower base lower lowerBase)) (clock (V := V) base) graph :=
  ⟨fun s => (signs s).patch lowerBase, graphPatch, compatible⟩

variable (uniform : UniformFillers (over := matchingArgument (clockLower base lower lowerBase)) Cofibrations.original)

/-- Select actual clock arguments while preserving the original signed
    choices and specified stationary graph. -/
def sectionChoice : ArgumentSection (clockLower base lower lowerBase) :=
  argumentSection (clockLower base lower lowerBase) (clock (V := V) base)
    (prescribed lowerBase signs graphPatch compatible) uniform

theorem graph_reads :
    (inclusion graph).thenMap (sectionChoice lowerBase signs graphPatch compatible uniform).choose = graphPatch.pick :=
  argumentSection_graph (clockLower base lower lowerBase) (clock (V := V) base)
    (prescribed lowerBase signs graphPatch compatible) uniform

/-- Uniform filling induces the exact signed choices required by compact
    product transport for both original endpoint comparisons. -/
theorem agrees (s : Bool) :
    SignedChoiceAgreement base lower lowerBase s (signs s).comparison (signs s).baseRead
      (sectionChoice lowerBase signs graphPatch compatible uniform) (signs s).choice := by
  intro d parameter arg fits
  let point := (signs s).name.apply ⟨(parameter, arg), fits⟩
  have picked := congrArg (fun map => map.apply point)
    (argumentSection_signed (clockLower base lower lowerBase) (clock (V := V) base)
      (prescribed lowerBase signs graphPatch compatible) uniform s)
  exact (congrArg (lowerDrop U).value.apply picked).trans ((signs s).choose_drop point)

end
end NatCubical.Glue.Sections.SignatureNativeSignedClockFilling
