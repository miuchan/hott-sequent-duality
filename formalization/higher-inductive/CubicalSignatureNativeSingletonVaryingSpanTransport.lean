import CubicalSignatureNativeVaryingTransportComma
import CubicalSignatureNativePrefixCodeLineSingletonRoofs
import CubicalSignatureNativeVaryingTransportRoutes

namespace NatCubical.Glue.Sections.SignatureNativeSingletonVaryingSpanTransport

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixCodeLineSingletonRoofs (EndpointSingletons lift lift_marked)
open SignatureNativePrefixCodeLineSingletonTerminal (atObjectSingleton)
open SignatureNativePrefixMemberIdentityTerminal (SingletonAlong)
open SignatureNativeVaryingReedySpans (JointSpan transport)
open SignatureNativeVaryingSpanFixedComparison (readSpan)
open SignatureNativeVaryingSignedSpanCategory (Move)
open SignatureNativeLinePathSpans (trajectory name)
open SignatureNativeCodeLineTransportSpans (clock)
open SignatureNativePrefixUniverseModels (matchingTarget matchingMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open RoofLocalization (Functor Transformation)
open RoofNerves
open GuardedCarrierReflection
open GuardedCarrierReflection.Localization (includeMaps descend inverts transformation)

universe u

noncomputable section

variable {B : Context.{u}} (P : Prefix B) {S : Shape P.paths} (ends : Bool → Endpoint S)
  (fibres : EndpointSingletons P ends)

private abbrev spans := SignatureNativeVaryingReedySpans.category ends
private abbrev line := lift P ends fibres

abbrev canonical : Functor P.models (spans P ends) := (line P ends fibres).comp (transport ends)

def forget : Functor (spans P ends) P.models :=
  (SignatureNativeVaryingReedySpans.forget ends).comp (SignatureNativeVaryingSignedSpanCategory.forget ends)

theorem canonical_marked {X Y : P.models.Obj} (move : P.models.Hom X Y) (mark : P.Marked move) :
    SignatureNativeVaryingSignedSpanCategory.Marked ends ((canonical P ends fibres).map move) :=
  SignatureNativeVaryingSignedSpanCategory.transport_marked ends _ (lift_marked P ends fibres move mark)

private abbrev whole (X : P.models.Obj) := atObjectSingleton X (fibres X)

/-- Transport of the canonical singleton line has exactly one complete
    trajectory over each original arity probe. -/
def canonicalSingleton (X : P.models.Obj) :
    SingletonAlong ((canonical P ends fibres).obj X).span.middle.projection (Map.identityMap (S.space X)) where
  chosen point :=
    ⟨name (clock (S.space X)) ((line P ends fibres).obj X).native.family point
      ((whole P ends fibres X).sectionMap.apply ((clock (S.space X)).line point)) ((whole P ends fibres X).chosen _).property, rfl⟩
  thin {d} point a b := by
    change a.1 = point → b.1 = point → a = b
    intro first next
    let V := (line P ends fibres).obj X
    apply SignatureNativeLinePathSpans.ext (clock (S.space X)) V.native.family (first.trans next.symm)
    apply (whole P ends fibres X).thin ((clock (S.space X)).line point)
    · exact congrArg (clock (S.space X)).line first
    · exact congrArg (clock (S.space X)).line next

private def singletonUniform {E I : Context.{u}} {w : Map E I}
    (data : SingletonAlong w (Map.identityMap I)) : UniformFillers (over := w) Cofibrations.original :=
  UniformFillers.retract (larger := Map.identityMap I) {
    intoDomain := w
    backDomain := data.sectionMap
    intoBase := Map.identityMap I
    backBase := Map.identityMap I
    intoSquare _ := rfl
    backSquare point := (data.chosen point).property
    domainCancel point := data.thin (w.apply point) (data.chosen (w.apply point)).property rfl
    baseCancel _ := rfl } (UniformFillers.identity I Cofibrations.original)

private def spanUniform (X : JointSpan ends) :
    UniformFillers (over := X.span.middle.projection) Cofibrations.original := by
  let fixed := readSpan ends X.span
  have square : (fixed.leg false).value.thenMap ((ends false).family X.span.middle.old).family.projection =
      X.span.middle.projection := Map.equal_of_apply_eq (fixed.leg false).over
  exact square ▸ (Classical.choice (fixed.cover false)).compose (singletonUniform (fibres X.span.middle.old false))

private def into {X : JointSpan ends} {Y : P.models.Obj} (move : P.models.Hom X.span.middle.old Y) :
    (spans P ends).Hom X ((canonical P ends fibres).obj Y) where
  middle := ⟨move, ⟨(X.span.middle.projection.thenMap (S.change move)).thenMap
    (canonicalSingleton P ends fibres Y).sectionMap,
    fun point => ((canonicalSingleton P ends fibres Y).chosen ((S.change move).apply point.1)).property⟩⟩
  signed side := by
    let Z := (canonical P ends fibres).obj Y
    let f := (ends side).asFunctor
    let L := (SignatureNativePrefixUniverseModels.category S).thenDo
      (⟨move, ⟨(X.span.middle.projection.thenMap (S.change move)).thenMap
        (canonicalSingleton P ends fibres Y).sectionMap,
        fun point => ((canonicalSingleton P ends fibres Y).chosen ((S.change move).apply point.1)).property⟩⟩ :
        SignatureNativePrefixUniverseModels.Arrow X.span.middle Z.span.middle) (Z.span.leg side)
    let R := (SignatureNativePrefixUniverseModels.category S).thenDo (X.span.leg side) (f.map move)
    have old : L.old = R.old :=
      (congrArg (P.models.thenDo move) (Z.span.overId side)).trans ((P.models.then_id move).trans
        ((P.models.id_then move).symm.trans (congrArg (fun earlier => P.models.thenDo earlier move)
          (X.span.overId side).symm)))
    exact SignatureNativePrefixUniverseModels.Arrow.ext old (Map.equal_of_apply_eq fun point =>
      (fibres Y side).thin ((S.change L.old).apply point.1) (L.value.over point)
        ((R.value.over point).trans (congrArg (fun f => (S.change f).apply point.1) old.symm)))

private theorem into_ext {X : JointSpan ends} {Y : P.models.Obj}
    {first next : (spans P ends).Hom X ((canonical P ends fibres).obj Y)}
    (old : first.middle.old = next.middle.old) : first = next :=
  Move.ext ends (SignatureNativePrefixUniverseModels.Arrow.ext old (Map.equal_of_apply_eq fun point =>
    (canonicalSingleton P ends fibres Y).thin ((S.change first.middle.old).apply point.1) (first.middle.value.over point)
      ((next.middle.value.over point).trans (congrArg (fun move => (S.change move).apply point.1) old.symm))))

private def into_matching {X : JointSpan ends} {Y : P.models.Obj} (move : P.models.Hom X.span.middle.old Y) :
    UniformFillers (over := matchingMap (into P ends fibres move).middle) Cofibrations.original := by
  let model := (canonical P ends fibres).obj Y
  let arrow := (into P ends fibres move).middle
  let singleton := canonicalSingleton P ends fibres Y
  let sectionMap : Map (S.space X.span.middle.old) (matchingTarget arrow) :=
    ⟨fun point => ⟨(singleton.sectionMap.apply ((S.change move).apply point), point),
      (singleton.chosen ((S.change move).apply point)).property.symm⟩,
      fun point sub => Subtype.ext (Prod.ext (((S.change move).thenMap singleton.sectionMap).natural point sub) rfl)⟩
  let right : Map (matchingTarget arrow) (S.space X.span.middle.old) :=
    (S.change move).pullbackForget model.span.middle.projection
  have cancel : ∀ {d} (point : (matchingTarget arrow).At d), sectionMap.apply (right.apply point) = point :=
    fun point => Subtype.ext (Prod.ext (singleton.thin _ (singleton.chosen _).property point.property.symm) rfl)
  have fills : UniformFillers (over := sectionMap) Cofibrations.original :=
    UniformFillers.retract (larger := Map.identityMap (matchingTarget arrow)) {
      intoDomain := sectionMap
      backDomain := right
      intoBase := Map.identityMap _
      backBase := Map.identityMap _
      intoSquare _ := rfl
      backSquare := cancel
      domainCancel _ := rfl
      baseCancel _ := rfl } (UniformFillers.identity _ Cofibrations.original)
  exact (spanUniform P ends fibres X).compose fills

/-- The actual signed-span models have a vertical marked collapse
    into transports of the canonical lines, natural on arbitrary
    varying native maps. -/
def collapse :
    Transformation (Nerve.identity (spans P ends)) ((forget P ends).comp (canonical P ends fibres)) where
  component X := into P ends fibres (P.models.id X.span.middle.old)
  natural f := into_ext P ends fibres ((P.models.then_id f.middle.old).trans (P.models.id_then f.middle.old).symm)

theorem collapse_marked (X : JointSpan ends) :
    SignatureNativeVaryingSignedSpanCategory.Marked ends ((collapse P ends fibres).component X) :=
  ⟨P.identityMarked X.span.middle.old, ⟨into_matching P ends fibres _⟩⟩

/-- Recover a canonical signed line by keeping the actual earlier model
    of the jointly fibrant varying span. -/
def backward : Functor (spans P ends) (SignatureNativePrefixCodeLineModels.category ends) :=
  (forget P ends).comp (line P ends fibres)

abbrev LineMarked {X Y : SignatureNativePrefixCodeLineModels.Model ends}
    (move : SignatureNativePrefixCodeLineModels.Arrow X Y) :=
  SignatureNativeMixedCodeLineExtension.Marked P ends move

abbrev SpanMarked {X Y : JointSpan ends} (move : (spans P ends).Hom X Y) :=
  SignatureNativeVaryingSignedSpanCategory.Marked ends move

theorem backward_marked {X Y : JointSpan ends} (move : (spans P ends).Hom X Y)
    (mark : SpanMarked P ends move) : LineMarked P ends ((backward P ends fibres).map move) :=
  lift_marked P ends fibres move.middle.old mark.1

/-- In the original line category, the round trip is exactly the
    previously checked marked collapse onto the singleton line. -/
def lineComparison : Transformation (Nerve.identity (SignatureNativePrefixCodeLineModels.category ends))
    ((transport ends).comp (backward P ends fibres)) :=
  SignatureNativePrefixCodeLineSingletonRoofs.collapse P ends fibres

theorem lineComparison_marked (X : SignatureNativePrefixCodeLineModels.Model ends) :
    LineMarked P ends ((lineComparison P ends fibres).component X) :=
  SignatureNativePrefixCodeLineSingletonRoofs.collapse_marked P ends fibres X

abbrev spanComparison : Transformation (Nerve.identity (spans P ends))
    ((backward P ends fibres).comp (transport ends)) :=
  collapse P ends fibres

private abbrev lines := SignatureNativePrefixCodeLineModels.category ends
private abbrev localizedLines := SignatureNativeVaryingSignedSpanCategory.LocalizedLines ends
private abbrev localizedSpans := SignatureNativeVaryingReedySpans.Localized ends
private abbrev toLine := includeMaps (D := lines P ends) (LineMarked P ends)
private abbrev toSpan := includeMaps (D := spans P ends) (SpanMarked P ends)

def localizedBackward : Functor (localizedSpans P ends) (localizedLines P ends) :=
  descend (SpanMarked P ends) ((backward P ends fibres).comp (toLine P ends))
    (fun f mark => inverts (D := lines P ends) (LineMarked P ends) _ (backward_marked P ends fibres f mark))

private abbrev forward := SignatureNativeVaryingReedySpans.localizedTransport ends

def localizedLineComparison :
    Transformation (Nerve.identity (localizedLines P ends)) ((forward P ends).comp (localizedBackward P ends fibres)) :=
  transformation (C := lines P ends) (E := localizedLines P ends) (LineMarked P ends)
    (F := Nerve.identity _) (G := (forward P ends).comp (localizedBackward P ends fibres))
    (fun X => (toLine P ends).map ((lineComparison P ends fibres).component X)) fun f =>
      ((toLine P ends).map_comp f ((lineComparison P ends fibres).component _)).symm.trans
        ((congrArg (toLine P ends).map ((lineComparison P ends fibres).natural f)).trans
          ((toLine P ends).map_comp ((lineComparison P ends fibres).component _) _))

def localizedSpanComparison :
    Transformation (Nerve.identity (localizedSpans P ends)) ((localizedBackward P ends fibres).comp (forward P ends)) :=
  transformation (SpanMarked P ends)
    (fun X => (toSpan P ends).map ((collapse P ends fibres).component X)) fun f =>
      ((toSpan P ends).map_comp f ((collapse P ends fibres).component _)).symm.trans
        ((congrArg (toSpan P ends).map ((collapse P ends fibres).natural f)).trans
          ((toSpan P ends).map_comp ((collapse P ends fibres).component _) _))

private def lineInverse (X : SignatureNativePrefixCodeLineModels.Model ends) :
    RoofLocalization.Inverse ((localizedLineComparison P ends fibres).component X) :=
  inverts (D := lines P ends) (LineMarked P ends) _ (lineComparison_marked P ends fibres X)

private def spanInverse (X : JointSpan ends) :
    RoofLocalization.Inverse ((localizedSpanComparison P ends fibres).component X) :=
  inverts (D := spans P ends) (SpanMarked P ends) _ (collapse_marked P ends fibres X)

/-- Original marked ordinary localizations are equivalent for all
    singleton endpoint diagrams over arbitrary native previous prefixes.
    Both inverse comparisons come from actual marked transformations. -/
def equivalence :
    LocalizedEquivalence.Data (localizedLines P ends) (localizedSpans P ends) where
  forward := forward P ends
  backward := localizedBackward P ends fibres
  unit := localizedLineComparison P ends fibres
  counit := LocalizedEquivalence.reverse (localizedSpanComparison P ends fibres) (spanInverse P ends fibres)
  unitInverse := lineInverse P ends fibres
  counitInverse X := ⟨(localizedSpanComparison P ends fibres).component X,
    (spanInverse P ends fibres X).inv_forward, (spanInverse P ends fibres X).forward_inv⟩

end
end NatCubical.Glue.Sections.SignatureNativeSingletonVaryingSpanTransport
