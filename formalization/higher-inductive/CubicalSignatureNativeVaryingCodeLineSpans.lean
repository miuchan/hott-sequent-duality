import CubicalSignatureNativeVaryingEndpointSemantics
import CubicalSignatureNativeCodeLineTransportSpans
import CubicalSignatureNativePrefixUniverseVerticalMaps
import CubicalSignatureLocalizationTransformations

namespace NatCubical.Glue.Sections.SignatureNativeVaryingCodeLineSpans

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCylinders (cylinder signed)
open SignatureNativeCodeLinePullbacks (Cylinder endpointMap)
open SignatureNativeCodeLineTransportSpans (clock clock_endpoint)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow category forget)
open SignatureNativePrefixUniverseVerticalMaps (write write_marked)
open SignatureNativeMixedCodeLineExtension (Marked)
open SignatureNativeCheckedEndpointMatchingUniform (Preserves)
open SignatureNativeCodeLineGeometry (cylinderMap)
open SignatureNativeLinePathSpans (name trajectory trajectory_name ext atEnd_value)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths endpoint)
open BrownDenominators (UniformFillers)
open RoofLocalization (Functor Inverse Transformation)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} {ends : Bool → Endpoint S}

abbrev totalObject (X : Model ends) : SignatureNativePrefixUniverseModels.Model S :=
  ⟨X.old, SignatureNativeLinePathSpans.model (clock (S.space X.old)) X.native.family⟩

theorem clock_change {A D : Context.{u}} (base : Map A D) {d : Nat} (point : A.At d) :
    (cylinderMap base).apply ((clock A).line point) = (clock D).line (base.apply point) :=
  Prod.ext (base.natural point CubeSub.weaken).symm rfl

private theorem map_base {X Y : Model ends} (f : Arrow X Y) {d : Nat} (point : (totalObject X).total.At d) :
    (f.native.value.value.apply ((trajectory (clock (S.space X.old)) X.native.family).apply point)).1 =
      (clock (S.space Y.old)).line ((S.change f.native.old).apply point.1) :=
  (f.native.value.over _).trans (clock_change (S.change f.native.old) point.1)

/-- A map of varying code lines acts on the entire lifted cube, using
    its actual earlier model map on the parameter. No endpoint filler
    or comparison of chosen transport algorithms is used. -/
def totalMap {X Y : Model ends} (f : Arrow X Y) :
    SignatureNativePrefixUniverseModels.Arrow (totalObject X) (totalObject Y) where
  old := f.native.old
  value := ⟨⟨fun point => name (clock (S.space Y.old)) Y.native.family
    ((S.change f.native.old).apply point.1)
    (f.native.value.value.apply ((trajectory (clock (S.space X.old)) X.native.family).apply point))
    (map_base f point),
    fun point sub => by
      apply SignatureNativeLinePathSpans.ext (clock (S.space Y.old)) Y.native.family
      · exact (S.change f.native.old).natural point.1 sub
      · let source := trajectory (clock (S.space X.old)) X.native.family
        let target := trajectory (clock (S.space Y.old)) Y.native.family
        exact (target.natural _ sub).symm.trans
          ((congrArg (fun cube => (paths Y.native.total).restrict cube sub)
            (trajectory_name _ _ _ _ (map_base f point))).trans
            ((f.native.value.value.natural (source.apply point) sub.lift).trans
              ((congrArg f.native.value.value.apply (source.natural point sub)).trans
                (trajectory_name _ _ _ _ (map_base f ((totalObject X).total.restrict point sub))).symm)))⟩, fun _ => rfl⟩

theorem totalMap_trajectory {X Y : Model ends} (f : Arrow X Y) {d : Nat} (point : (totalObject X).total.At d) :
    (trajectory (clock (S.space Y.old)) Y.native.family).apply ((totalMap f).value.value.apply point) =
      f.native.value.value.apply ((trajectory (clock (S.space X.old)) X.native.family).apply point) :=
  trajectory_name _ _ _ _ (map_base f point)

def totalFunctor (ends : Bool → Endpoint S) :
    Functor (category ends) (SignatureNativePrefixUniverseModels.category S) where
  obj := totalObject
  map := totalMap
  map_id X := SignatureNativePrefixUniverseModels.Arrow.ext rfl (Map.equal_of_apply_eq fun point => by
    apply SignatureNativeLinePathSpans.ext (clock (S.space X.old)) X.native.family
    · exact congrArg (fun f => f.apply point.1) (S.change_id X.old)
    · exact totalMap_trajectory ((category ends).id X) point)
  map_comp {_ _ Z} f g := SignatureNativePrefixUniverseModels.Arrow.ext rfl (Map.equal_of_apply_eq fun point => by
    apply SignatureNativeLinePathSpans.ext (clock (S.space Z.old)) Z.native.family
    · exact congrArg (fun m => m.apply point.1) (S.change_comp f.native.old g.native.old)
    · exact (totalMap_trajectory (f.thenMap g) point).trans
        ((congrArg g.native.value.value.apply (totalMap_trajectory f point).symm).trans
          (totalMap_trajectory g ((totalMap f).value.value.apply point)).symm))

section EndpointReads

variable {A K : Context.{u}} (line : NaturalTypeLine A K) (family : Fibrant.{u+1,u} K)
variable (side : Bool) {parameter : Map A K} (same : line.endMap side = parameter)
variable {chosen : Fibrant.{u+1,u} A} (exactFamily : family.reindex parameter = chosen)

private def readEndpoint : FamilyMap (SignatureNativeLinePathSpans.model line family).family.projection
    chosen.family.projection (Map.identityMap A) := by
  cases same
  cases exactFamily
  exact SignatureNativeLinePathSpans.atEnd line family side

private theorem readEndpoint_uniform : Nonempty (UniformFillers
    (over := (readEndpoint line family side same exactFamily).value) Cofibrations.original) := by
  cases same
  cases exactFamily
  exact ⟨SignatureNativeLinePathSpans.uniform line family side⟩

private theorem readEndpoint_value {d : Nat} (point : (SignatureNativeLinePathSpans.model line family).family.total.At d) :
    (cast (congrArg (fun F : Fibrant.{u+1,u} A => FamilyMap F.family.projection family.family.projection parameter)
      exactFamily) (family.family.reindexFamilyMap parameter)).value.apply
        ((readEndpoint line family side same exactFamily).value.apply point) =
      (endpoint family.family.total side).apply ((trajectory line family).apply point) := by
  cases same
  cases exactFamily
  exact atEnd_value line family side point

end EndpointReads

private abbrev sameClock (X : Model ends) (side : Bool) :
    (clock (S.space X.old)).endMap side = (signed S side).map X.old :=
  clock_endpoint (S.space X.old) side

private def endMap (X : Model ends) (side : Bool) : FamilyMap (totalObject X).projection
    ((ends side).family X.old).family.projection (Map.identityMap (S.space X.old)) :=
  readEndpoint (clock (S.space X.old)) X.native.family side (sameClock X side) (X.atEnd side)

private theorem endMap_over (X : Model ends) (side : Bool) {d : Nat} (point : (totalObject X).total.At d) :
    (X.includeEnd side).value.apply ((endMap X side).value.apply point) =
      (endpoint X.native.total side).apply ((trajectory (clock (S.space X.old)) X.native.family).apply point) :=
  readEndpoint_value (clock (S.space X.old)) X.native.family side (sameClock X side) (X.atEnd side) point

/-- Both signed projections use the exact original endpoint families,
    including their chosen Kan operations. -/
def endpointArrow (X : Model ends) (side : Bool) :
    SignatureNativePrefixUniverseModels.Arrow (totalObject X) ((ends side).asModel X.old) :=
  write X.old (endMap X side)

/-- Endpoint evaluation reads the signed face of the same whole
    trajectory, with the original chosen endpoint identification. -/
theorem endpointArrow_trajectory (X : Model ends) (side : Bool) {d : Nat}
    (point : (totalObject X).total.At d) :
    (X.includeEnd side).value.apply ((endpointArrow X side).value.value.apply point) =
      (endpoint X.native.total side).apply ((trajectory (clock (S.space X.old)) X.native.family).apply point) :=
  endMap_over X side point

private theorem endpointCommutes {X Y : Model ends} (f : Arrow X Y) (side : Bool) :
    (totalMap f).thenMap (endpointArrow Y side) =
      (endpointArrow X side).thenMap ((ends side).asFunctor.map f.native.old) := by
  let left := (totalMap f).thenMap (endpointArrow Y side)
  let right := (endpointArrow X side).thenMap ((ends side).asFunctor.map f.native.old)
  have old : left.old = right.old := (P.models.then_id f.native.old).trans (P.models.id_then f.native.old).symm
  apply SignatureNativePrefixUniverseModels.Arrow.ext old
  · apply Map.equal_of_apply_eq
    intro d point
    apply (Y.includeEnd_lift side).ext
    · exact (left.value.over point).trans
        ((congrArg (fun a => (S.change a).apply point.1) old).trans (right.value.over point).symm)
    let lifted := ((totalMap f).value.value).apply point
    calc
      _ = (endpoint Y.native.total side).apply ((trajectory (clock (S.space Y.old)) Y.native.family).apply lifted) :=
        endMap_over Y side lifted
      _ = (endpoint Y.native.total side).apply
          (f.native.value.value.apply ((trajectory (clock (S.space X.old)) X.native.family).apply point)) :=
        congrArg (endpoint Y.native.total side).apply (totalMap_trajectory f point)
      _ = f.native.value.value.apply ((endpoint X.native.total side).apply ((trajectory (clock (S.space X.old)) X.native.family).apply point)) :=
        f.native.value.value.natural ((trajectory (clock (S.space X.old)) X.native.family).apply point) (CubeSub.close side)
      _ = f.native.value.value.apply ((X.includeEnd side).value.apply ((endMap X side).value.apply point)) :=
        congrArg f.native.value.value.apply (endMap_over X side point).symm
      _ = _ := congrArg (fun map : Map ((ends side).family X.old).family.total Y.native.total =>
        map.apply ((endMap X side).value.apply point)) (f.atEnd side)

def endpointFunctor (ends : Bool → Endpoint S) (side : Bool) :
    Functor (category ends) (SignatureNativePrefixUniverseModels.category S) :=
  (forget ends).comp ((ends side).asFunctor)

def endpointTransformation (side : Bool) :
    Transformation (totalFunctor ends) (endpointFunctor ends side) :=
  ⟨fun X => endpointArrow X side, fun f => endpointCommutes f side⟩

/-- Each projection is a marked arrow of the actual prefix universe,
    even though both endpoint families vary with the prior model. -/
theorem endpointMarked (X : Model ends) (side : Bool) : (P.adjoinUniverse S).Marked (endpointArrow X side) :=
  (write_marked X.old (endMap X side)).mpr
    (readEndpoint_uniform (clock (S.space X.old)) X.native.family side (sameClock X side) (X.atEnd side))

open GuardedCarrierReflection (composeInverse)
open GuardedCarrierReflection.Localization (descend includeMaps inverts transformation)

private abbrev LineModels := category ends
private abbrev UniverseModels := (P.adjoinUniverse S).models
private abbrev lineMarks {X Y : Model ends} (f : Arrow X Y) := Marked P ends f
private abbrev universeMarks {X Y : (UniverseModels (S := S)).Obj}
    (f : (UniverseModels (S := S)).Hom X Y) := (P.adjoinUniverse S).Marked f
private abbrev LocalizedLines := GuardedCarrierReflection.Localization.category (D := LineModels (ends := ends)) lineMarks
private abbrev LocalizedUniverses := GuardedCarrierReflection.Localization.category (D := UniverseModels (S := S)) universeMarks
private abbrev toUniverse := includeMaps (D := UniverseModels (S := S)) universeMarks

variable (relative : ∀ side, Preserves (P := P) (ends side))

private def endpointInverse (X : Model ends) (side : Bool) :
    Inverse ((toUniverse (S := S)).map (endpointArrow X side)) :=
  inverts (D := UniverseModels (S := S)) universeMarks _ (endpointMarked X side)

include relative in
private theorem marksEndpoint {X Y : Model ends} (f : Arrow X Y) (mark : lineMarks f) (side : Bool) :
    universeMarks ((endpointFunctor ends side).map f) :=
  ⟨mark.1, relative side f.native.old mark.1⟩

private theorem localizedSquare {X Y : Model ends} (f : Arrow X Y) (side : Bool) :
    (LocalizedUniverses (S := S)).thenDo ((toUniverse (S := S)).map (totalMap f))
      ((toUniverse (S := S)).map (endpointArrow Y side)) =
    (LocalizedUniverses (S := S)).thenDo ((toUniverse (S := S)).map (endpointArrow X side))
      ((toUniverse (S := S)).map ((endpointFunctor ends side).map f)) := by
  let Q := toUniverse (S := S)
  exact (Q.map_comp _ _).symm.trans ((congrArg Q.map (endpointCommutes f side)).trans (Q.map_comp _ _))

private def inverseSpanMap {X Y : Model ends} (f : Arrow X Y) (mark : lineMarks f) :
    Inverse ((toUniverse (S := S)).map (totalMap f)) :=
  GuardedCarrierReflection.InvertibleSquare.top (localizedSquare f false)
    (endpointInverse X false) (endpointInverse Y false)
    (inverts (D := UniverseModels (S := S)) universeMarks _ (marksEndpoint relative f mark false))

/-- The common whole lift descends to the original marked code-line
    localization. Inversion of a marked line arrow follows from its
    exact commuting square with a marked endpoint. -/
def localizedSpan : Functor (LocalizedLines (ends := ends)) (LocalizedUniverses (S := S)) :=
  descend lineMarks ((totalFunctor ends).comp (toUniverse (S := S))) (fun {_ _} f mark => inverseSpanMap relative f mark)

/-- Localize the original endpoint evaluation, not a separate category
    of freely chosen transports. -/
def localizedEndpoint (side : Bool) :
    Functor (LocalizedLines (ends := ends)) (LocalizedUniverses (S := S)) :=
  descend lineMarks ((endpointFunctor ends side).comp (toUniverse (S := S))) (fun f mark =>
    inverts (D := UniverseModels (S := S)) universeMarks _ (marksEndpoint relative f mark side))

def localizedProjection (side : Bool) :
    Transformation (localizedSpan relative) (localizedEndpoint relative side) :=
  transformation (C := LineModels (ends := ends)) lineMarks
    (F := localizedSpan relative) (G := localizedEndpoint relative side)
    (fun X => (toUniverse (S := S)).map (endpointArrow X side))
    (fun f => localizedSquare f side)

/-- The two original endpoint evaluations over the varying prefix
    become naturally isomorphic in the ordinary marked localization.
    This comparison retains the actual whole line and its two
    endpoint projections. -/
def endpointComparison :
    Transformation (localizedEndpoint relative false) (localizedEndpoint relative true) :=
  GuardedCarrierReflection.LocalizedEquivalence.compose
    (GuardedCarrierReflection.LocalizedEquivalence.reverse (localizedProjection relative false)
      (fun X => endpointInverse X false))
    (localizedProjection relative true)

def endpointComparisonInverse (X : Model ends) :
    Inverse ((endpointComparison relative).component X) := by
  let left := endpointInverse X false
  let right := endpointInverse X true
  exact composeInverse ⟨(localizedProjection relative false).component X, left.inv_forward, left.forward_inv⟩ right

end
end NatCubical.Glue.Sections.SignatureNativeVaryingCodeLineSpans
