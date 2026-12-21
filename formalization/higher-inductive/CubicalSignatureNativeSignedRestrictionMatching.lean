import CubicalSignatureNativeSignedRestrictionUniform
import CubicalSignatureNativeSignedMappingPathFactor

namespace NatCubical.Glue.Sections.SignatureNativeSignedRestrictionMatching

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeCodeLinePullbacks (Cylinder endpointMap)
open SignatureNativeFixedCodeLineTransport (Line Move)
open SignatureNativeUniverseRoofs (Model Arrow pullbackModel pullbackUniform toLeft toRight chosenPullback)
open SignatureNativeSignedRestriction
  (Inclusions AtSigns display embed lineLift signedNamed uniformProjection)
open SignatureNativePrefixCodeLineKanRealignment (signFace)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)

universe u

noncomputable section

variable {A : Context.{u}} {ends : Bool → Model A}

/-- Recognition and exact naming of the small signed subcarrier of
one original ambient family. -/
structure Chart (X : Line ends) (ambient : Model (Cylinder A)) where
  boundaries : Inclusions ambient ends
  read : Arrow X.whole ambient
  read_signed : ∀ side {d : Nat} (p : (ends side).family.total.At d),
    read.value.apply ((X.include side).value.apply p) = (boundaries side).value.apply p
  injective : ∀ {d : Nat}, Function.Injective (@read.value.apply d)
  name : ∀ {d : Nat} (p : ambient.family.total.At d), AtSigns boundaries p → X.whole.family.total.At d
  name_reads : ∀ {d : Nat} (p : ambient.family.total.At d) (fits : AtSigns boundaries p),
    read.value.apply (name p fits) = p

namespace Chart

variable {X : Line ends} {ambient : Model (Cylinder A)} (chart : Chart X ambient)

theorem read_visible {d : Nat} (p : X.whole.family.total.At d) : AtSigns chart.boundaries (chart.read.value.apply p) := by
  intro e sub side active
  let q := X.whole.family.total.restrict p sub
  have visible : (signFace A side).Holds q.1 :=
    (congrArg (fun base => (signFace A side).Holds ((Cylinder A).restrict base sub)) (chart.read.over p)).mp active
  let chosen := (lineLift X side).lift q.1.1 q (signedNamed q.1 side visible).symm
  exact ⟨chosen, (chart.read_signed side chosen).symm.trans
    ((congrArg chart.read.value.apply ((lineLift X side).lift_value _ _ _)).trans
      (chart.read.value.natural p sub).symm)⟩

variable {W : Line ends} (value : Arrow W.whole ambient)
  (boundary : ∀ side {d : Nat} (p : (ends side).family.total.At d),
    value.value.apply ((W.include side).value.apply p) = (chart.boundaries side).value.apply p)

include boundary in
private theorem visible {d : Nat} (p : W.whole.family.total.At d) :
    AtSigns chart.boundaries (value.value.apply p) := by
  intro e sub side active
  let q := W.whole.family.total.restrict p sub
  have onSign : (signFace A side).Holds q.1 :=
    (congrArg (fun base => (signFace A side).Holds ((Cylinder A).restrict base sub)) (value.over p)).mp active
  let chosen := (lineLift W side).lift q.1.1 q (signedNamed q.1 side onSign).symm
  exact ⟨chosen, (boundary side chosen).symm.trans
    ((congrArg value.value.apply ((lineLift W side).lift_value _ _ _)).trans (value.value.natural p sub).symm)⟩

private abbrev named {d : Nat} (p : W.whole.family.total.At d) :=
  chart.name (value.value.apply p) (visible chart value boundary p)

/-- A comparison sending both original signs to the corresponding
ambient charts names a strict signed map. -/
def nameMove : Move ends W X where
  whole := ⟨⟨named chart value boundary, fun p sub => by
      apply chart.injective
      exact (chart.read.value.natural _ sub).symm.trans
        ((congrArg (ambient.family.total.restrict · sub) (chart.name_reads _ _)).trans
          ((value.value.natural p sub).trans (chart.name_reads _ _).symm))⟩, fun p =>
      ((chart.read.over _).symm.trans (congrArg Sigma.fst (chart.name_reads _ _))).trans (value.over p)⟩
  signed side := Map.equal_of_apply_eq fun p => chart.injective
    ((chart.name_reads _ _).trans ((boundary side p).trans (chart.read_signed side p).symm))

theorem nameMove_reads : (nameMove chart value boundary).whole.thenFamily chart.read = value :=
  FamilyMap.equal_of_value_eq fun _ => chart.name_reads _ _

def mappingPath {X Y : Line ends} (f : Move ends X Y) :
    Chart (SignatureNativeSignedMappingPathFactor.middle f) (SignatureNativeUniverseMappingPaths.triples f.whole) where
  boundaries := SignatureNativeSignedMappingPathFactor.signed f
  read := SignatureNativeSignedMappingPathFactor.read f
  read_signed := SignatureNativeSignedMappingPathFactor.read_signed f
  injective := fun equal => SignatureNativeSignedMappingPathFactor.read_injective f equal
  name := SignatureNativeSignedMappingPathFactor.nameCube f
  name_reads := SignatureNativeSignedMappingPathFactor.read_nameCube f

end Chart

variable {X Y : Line ends} {F G : Model (Cylinder A)}
  (sourceChart : Chart X F) (into : Chart Y G)
  (map : Arrow F G) (full : UniformFillers (over := map.value) Cofibrations.original)
  (signedMap : Move ends X Y) (square : sourceChart.read.thenFamily map = signedMap.whole.thenFamily into.read)

private abbrev cone := chosenPullback into.read map full
private abbrev left := toLeft into.read map full
private abbrev right := toRight into.read map full

include square in
private theorem at_signs (side : Bool) {d : Nat} (p : (ends side).family.total.At d) :
    map.value.apply ((sourceChart.boundaries side).value.apply p) = into.read.value.apply ((Y.include side).value.apply p) :=
  (congrArg map.value.apply (sourceChart.read_signed side p).symm).trans
    ((congrArg (fun arrow => arrow.value.apply ((X.include side).value.apply p)) square).trans
      (congrArg into.read.value.apply (congrArg (fun arrow => arrow.apply p) (signedMap.signed side))))

private def literalSign (side : Bool) :
    Map (ends side).family.total (SignatureNativeUniverseRoofs.literal into.read map) where
  apply p := ⟨((Y.include side).value.apply p, (sourceChart.boundaries side).value.apply p), at_signs sourceChart into map signedMap square side p⟩
  natural p sub := Subtype.ext (Prod.ext ((Y.include side).value.natural p sub) ((sourceChart.boundaries side).value.natural p sub))

private def pairedSign (side : Bool) : FamilyMap (ends side).family.projection
    (pullbackModel into.read map full).family.projection (endpointMap A side) where
  value := (literalSign sourceChart into map signedMap square side).thenMap (SignatureNativeUniverseRoofs.unpack into.read map)
  over p := (Y.include side).over p

private theorem pairedSign_left (side : Bool) {d : Nat} (p : (ends side).family.total.At d) :
    (left into map full).value.apply ((pairedSign sourceChart into map full signedMap square side).value.apply p) =
      (Y.include side).value.apply p :=
  congrArg (fun q : (SignatureNativeUniverseRoofs.literal into.read map).At d => q.val.1)
    (SignatureNativeUniverseRoofs.pack_unpack into.read map ((literalSign sourceChart into map signedMap square side).apply p))

private theorem pairedSign_right (side : Bool) {d : Nat} (p : (ends side).family.total.At d) :
    (right into map full).value.apply ((pairedSign sourceChart into map full signedMap square side).value.apply p) =
      (sourceChart.boundaries side).value.apply p :=
  congrArg (fun q : (SignatureNativeUniverseRoofs.literal into.read map).At d => q.val.2)
    (SignatureNativeUniverseRoofs.pack_unpack into.read map ((literalSign sourceChart into map signedMap square side).apply p))

private abbrev named := (cone into map full).lift signedMap.whole sourceChart.read square.symm

private theorem named_left {d : Nat} (p : X.whole.family.total.At d) :
    (left into map full).value.apply ((named sourceChart into map full signedMap square).value.apply p) =
      signedMap.whole.value.apply p :=
  congrArg (fun f => f.value.apply p) ((cone into map full).lift_left signedMap.whole sourceChart.read square.symm)

private theorem named_right {d : Nat} (p : X.whole.family.total.At d) :
    (right into map full).value.apply ((named sourceChart into map full signedMap square).value.apply p) =
      sourceChart.read.value.apply p :=
  congrArg (fun f => f.value.apply p) ((cone into map full).lift_right signedMap.whole sourceChart.read square.symm)

private theorem paired_ext {d : Nat} {p q : (pullbackModel into.read map full).family.total.At d}
    (first : (left into map full).value.apply p = (left into map full).value.apply q)
    (next : (right into map full).value.apply p = (right into map full).value.apply q) : p = q :=
  Function.LeftInverse.injective (SignatureNativeUniverseRoofs.unpack_pack into.read map)
    (Subtype.ext (Prod.ext first next))

private theorem named_signed (side : Bool) {d : Nat} (p : (ends side).family.total.At d) :
    (named sourceChart into map full signedMap square).value.apply ((X.include side).value.apply p) =
      (pairedSign sourceChart into map full signedMap square side).value.apply p := by
  apply paired_ext into map full
  · exact (named_left sourceChart into map full signedMap square _).trans
      ((congrArg (fun m => m.apply p) (signedMap.signed side)).trans
        (pairedSign_left sourceChart into map full signedMap square side p).symm)
  · exact (named_right sourceChart into map full signedMap square _).trans
      ((sourceChart.read_signed side p).trans (pairedSign_right sourceChart into map full signedMap square side p).symm)

private theorem named_atSigns {d : Nat} (p : X.whole.family.total.At d) :
    AtSigns (pairedSign sourceChart into map full signedMap square) ((named sourceChart into map full signedMap square).value.apply p) := by
  intro e sub side active
  let g := named sourceChart into map full signedMap square
  let q := X.whole.family.total.restrict p sub
  have visible : (signFace A side).Holds q.1 :=
    (congrArg (fun base => (signFace A side).Holds ((Cylinder A).restrict base sub)) (g.over p)).mp active
  let eta := (lineLift X side).lift q.1.1 q (signedNamed q.1 side visible).symm
  exact ⟨eta, (named_signed sourceChart into map full signedMap square side eta).symm.trans
    ((congrArg g.value.apply ((lineLift X side).lift_value _ _ _)).trans (g.value.natural p sub).symm)⟩

private abbrev enter := SignatureNativeSignedRestriction.factor (pairedSign sourceChart into map full signedMap square)
  (named sourceChart into map full signedMap square) (named_atSigns sourceChart into map full signedMap square)

private abbrev lower := (embed (pairedSign sourceChart into map full signedMap square)).thenFamily (left into map full)
private abbrev raw := (embed (pairedSign sourceChart into map full signedMap square)).thenFamily (right into map full)

private theorem projected_atSigns {d : Nat} (p : (display (pairedSign sourceChart into map full signedMap square)).total.At d) :
    AtSigns sourceChart.boundaries ((raw sourceChart into map full signedMap square).value.apply p) := by
  intro e sub side active
  let raw := raw sourceChart into map full signedMap square
  have rawBase : (raw.value.apply p).1 = p.1 := raw.over p
  have visible : (signFace A side).Holds ((Cylinder A).restrict p.1 sub) :=
    (congrArg (fun base => (signFace A side).Holds ((Cylinder A).restrict base sub)) rawBase).mp active
  obtain ⟨q, agrees⟩ := p.2.property sub side visible
  exact ⟨q, (pairedSign_right sourceChart into map full signedMap square side q).symm.trans
    ((congrArg (right into map full).value.apply agrees).trans ((raw.value.natural p sub).symm))⟩

private def exit : Map (display (pairedSign sourceChart into map full signedMap square)).total X.whole.family.total where
  apply p := sourceChart.name ((raw sourceChart into map full signedMap square).value.apply p)
    (projected_atSigns sourceChart into map full signedMap square p)
  natural p sub := by
    apply sourceChart.injective
    let f := (raw sourceChart into map full signedMap square).value
    exact (sourceChart.read.value.natural _ sub).symm.trans
      ((congrArg (F.family.total.restrict · sub) (sourceChart.name_reads _ _)).trans
        ((f.natural p sub).trans (sourceChart.name_reads _ _).symm))

private theorem exit_reads {d : Nat} (p : (display (pairedSign sourceChart into map full signedMap square)).total.At d) :
    sourceChart.read.value.apply ((exit sourceChart into map full signedMap square).apply p) =
      (raw sourceChart into map full signedMap square).value.apply p :=
  sourceChart.name_reads _ _

private theorem exit_over {d : Nat} (p : (display (pairedSign sourceChart into map full signedMap square)).total.At d) :
    signedMap.whole.value.apply ((exit sourceChart into map full signedMap square).apply p) =
      (lower sourceChart into map full signedMap square).value.apply p := by
  apply into.injective
  exact (congrArg (fun f => f.value.apply ((exit sourceChart into map full signedMap square).apply p)) square).symm.trans
    ((congrArg map.value.apply (exit_reads sourceChart into map full signedMap square p)).trans
      ((embed (pairedSign sourceChart into map full signedMap square)).value.apply p).2.agrees)

/-- Restrict uniformity through two exact signed carrier charts.
The ambient action may move the whole path, while the original
fixed-profile endpoint data are preserved by the actual signed map. -/
def uniform : UniformFillers (over := signedMap.whole.value) Cofibrations.original :=
  UniformFillers.retract (larger := (lower sourceChart into map full signedMap square).value) {
    intoDomain := (enter sourceChart into map full signedMap square).value
    backDomain := exit sourceChart into map full signedMap square
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare := named_left sourceChart into map full signedMap square
    backSquare := exit_over sourceChart into map full signedMap square
    domainCancel p := sourceChart.injective
      ((exit_reads sourceChart into map full signedMap square _).trans (named_right sourceChart into map full signedMap square p))
    baseCancel _ := rfl }
    (uniformProjection (pairedSign sourceChart into map full signedMap square) (left into map full)
      (pairedSign_left sourceChart into map full signedMap square) (pullbackUniform into.read map full))

end
end NatCubical.Glue.Sections.SignatureNativeSignedRestrictionMatching
