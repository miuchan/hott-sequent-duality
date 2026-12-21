import CubicalSignatureNativeCodeLinePullbacks
import CubicalSignatureNativeLinePathSpans
import CubicalSignatureNativeCodeLineTransportSpans
import CubicalSignatureNativeUniverseCotensorContraction
import CubicalPresheafPathBaseChangeCoherence

namespace NatCubical.Glue.Sections.SignatureNativeCodeLineClockSpan

open BoundSides (CubeSub)
open ConstructorIdentityIntegration (NamedLine)
open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Arrow Model Marked)
open SignatureNativeCodeLinePullbacks (Cylinder endpointMap reindexArrow reindexArrow_apply_project)
open SignatureAlgebraMapCubes (forget)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Inverse)

universe u

noncomputable section

variable (B : Context.{u})

abbrev intervalDrop : Map (Cylinder B) B := forget B 1

private abbrev clockName {d : Nat} (time : (representable 1).At d) : (representable 1).At (d+1) :=
  (cubeMap (SignatureNativeUniverseCotensorContraction.clock 1)).apply (NamedLine.liftName time)

/-- The actual base line at `(b,t)` increases the new clock from zero
    to one, reading `(b,t ∧ s)` at every generalized substitution. -/
def clockContraction : NaturalTypeLine (Cylinder B) (Cylinder B) where
  line point := (B.restrict point.1 CubeSub.weaken, clockName point.2)
  natural point sub := Prod.ext (restrict_weaken_lift B point.1 sub)
    (((cubeMap (SignatureNativeUniverseCotensorContraction.clock 1)).natural (NamedLine.liftName point.2) sub.lift).trans
      (congrArg (cubeMap (SignatureNativeUniverseCotensorContraction.clock 1)).apply (NamedLine.liftName_restrict point.2 sub)))

private theorem clockName_endpoint {d : Nat} (time : (representable 1).At d) (side : Bool) :
    (representable 1).restrict (clockName time) (CubeSub.close side) =
      (cubeMap ((SignatureNativeUniverseCotensorContraction.clock 1).thenDo (CubeSub.close side))).apply time :=
  (((cubeMap (SignatureNativeUniverseCotensorContraction.clock 1)).natural (NamedLine.liftName time) (CubeSub.close side)).trans
    (congrArg (cubeMap (SignatureNativeUniverseCotensorContraction.clock 1)).apply (NamedLine.liftName_endpoint time side))).trans
      (congrArg (fun chart : Map (representable 1) (representable 1) => chart.apply time)
        (cubeMap_compose (SignatureNativeUniverseCotensorContraction.clock 1) (CubeSub.close side)).symm)

theorem clock_end_false : (clockContraction B).endMap false = (intervalDrop B).thenMap (endpointMap B false) := by
  apply Map.equal_of_apply_eq
  intro d point
  apply Prod.ext (restrict_weaken_close B point.1 false)
  have zero : CubeEquivalent ((SignatureNativeUniverseCotensorContraction.clock 1).thenDo (CubeSub.close false))
      (fun _ => .bottom : CubeSub 1 1) := SignatureNativeUniverseCotensorContraction.clock_lower 1
  exact (clockName_endpoint point.2 false).trans
    ((congrArg (fun chart : Map (representable 1) (representable 1) => chart.apply point.2) (cubeMap_congruent zero)).trans
      (by induction point.2 using Quot.ind; rfl))

theorem clock_end_true : (clockContraction B).endMap true = Map.identityMap (Cylinder B) := by
  apply Map.equal_of_apply_eq
  intro d point
  apply Prod.ext (restrict_weaken_close B point.1 true)
  exact (clockName_endpoint point.2 true).trans
    ((congrArg (fun chart : Map (representable 1) (representable 1) => chart.apply point.2)
      (cubeMap_congruent (SignatureNativeUniverseCotensorContraction.clock_upper 1))).trans
      (congrArg (fun chart : Map (representable 1) (representable 1) => chart.apply point.2) (cubeMap_identity 1)))

/-- At the original upper end, the moving clock is the whole original interval. -/
theorem line_at_upper {d : Nat} (point : B.At d) :
    (clockContraction B).line ((endpointMap B true).apply point) =
      (SignatureNativeCodeLineTransportSpans.clock B).line point := by
  apply Prod.ext
  · rfl
  · apply Quot.sound
    intro name valuation
    rfl

/-- At the original lower end, the entire moving line is constant. -/
theorem line_at_lower {d : Nat} (point : B.At d) :
    (clockContraction B).line ((endpointMap B false).apply point) =
      (Cylinder B).restrict ((endpointMap B false).apply point) CubeSub.weaken := by
  apply Prod.ext
  · rfl
  · apply Quot.sound
    intro name valuation
    rfl

variable {B} (family : Model (Cylinder B))

abbrev model := SignatureNativeLinePathSpans.model (clockContraction B) family

abbrev projection (side : Bool) : Arrow (model family) ((clockContraction B).endType family side) :=
  SignatureNativeLinePathSpans.projection (clockContraction B) family side

theorem projection_marked (side : Bool) : Marked (projection family side) :=
  SignatureNativeLinePathSpans.marked (clockContraction B) family side

abbrev lowerType := (family.reindex (endpointMap B false)).reindex (intervalDrop B)

theorem lowerType_exact : (clockContraction B).endType family false = lowerType family :=
  (congrArg family.reindex (clock_end_false B)).trans
    (family.reindex_compose (endpointMap B false) (intervalDrop B)).symm

theorem upperType_exact : (clockContraction B).endType family true = family :=
  (congrArg family.reindex (clock_end_true B)).trans family.reindex_identity

variable {family} {target : Model (Cylinder B)} (arrow : Arrow family target)

abbrev map : Arrow (model family) (model target) := SignatureNativeLinePathSpans.map (clockContraction B) arrow

/-- Both actual marked legs commute strictly with the original map
    after restricting its underlying family to the corresponding end. -/
theorem projection_natural (side : Bool) :
    (map arrow).thenFamily (projection target side) =
      (projection family side).thenFamily (reindexArrow ((clockContraction B).endMap side) arrow) := by
  apply FamilyMap.equal_of_value_eq
  intro d point
  apply ((clockContraction B).endLift target side).ext
  · exact (((map arrow).thenFamily (projection target side)).over point).trans
      (((projection family side).thenFamily (reindexArrow ((clockContraction B).endMap side) arrow)).over point).symm
  · exact (SignatureNativeLinePathSpans.map_endpoint_value (clockContraction B) arrow side point).trans
      (reindexArrow_apply_project ((clockContraction B).endMap side) arrow ((projection family side).value.apply point)).symm

section NormalEndModels

private def retagBase {P K : Context.{u}} {X : Model P} {Y : Model K} {p q : Map P K}
    (same : p = q) (chart : FamilyMap X.family.projection Y.family.projection p) :
    FamilyMap X.family.projection Y.family.projection q :=
  ⟨chart.value, fun point => (chart.over point).trans (congrArg (fun base => base.apply (X.family.projection.apply point)) same)⟩

private def retagLift {P K : Context.{u}} {X : Model P} {Y : Model K} {p q : Map P K}
    (same : p = q) (chart : FamilyMap X.family.projection Y.family.projection p) (lift : chart.Lift) :
    (retagBase (X := X) (Y := Y) same chart).Lift := by
  cases same
  exact lift

private theorem retagPreserves {P K : Context.{u}} {X : Model P} {Y : Model K} {p q : Map P K}
    (same : p = q) (chart : FamilyMap X.family.projection Y.family.projection p) (preserves : chart.Preserves X.kan Y.kan) :
    (retagBase (X := X) (Y := Y) same chart).Preserves X.kan Y.kan := by
  cases same
  exact preserves

variable (family : Model (Cylinder B))

private def lowerChart : FamilyMap (lowerType family).family.projection family.family.projection ((clockContraction B).endMap false) :=
  retagBase (X := lowerType family) (Y := family) (clock_end_false B).symm
    (((family.reindex (endpointMap B false)).family.reindexFamilyMap (intervalDrop B)).thenFamily
      (family.family.reindexFamilyMap (endpointMap B false)))

private def lowerLift : (lowerChart family).Lift := by
  let p := intervalDrop B
  let zero := endpointMap B false
  let prior := family.reindex zero
  exact retagLift (X := lowerType family) (Y := family) (clock_end_false B).symm
    ((prior.family.reindexFamilyMap p).thenFamily (family.family.reindexFamilyMap zero))
    ((prior.family.reindexLift p).thenLift (family.family.reindexLift zero))

private def upperChart : FamilyMap family.family.projection family.family.projection ((clockContraction B).endMap true) :=
  retagBase (X := family) (Y := family) (clock_end_true B).symm (FamilyMap.identityFamily family.family.projection)

private def upperLift : (upperChart family).Lift :=
  retagLift (X := family) (Y := family) (clock_end_true B).symm _ (FamilyMap.identityLift family.family.projection)

/-- The canonical two-stage chart and the actual lower endpoint have the
    same chosen Kan operations under their Cartesian comparison. -/
def lowerIso : FibrantIso (lowerType family) ((clockContraction B).endType family false) :=
  Fibrant.reindexIso (lowerChart family) (lowerLift family)
    (retagPreserves (X := lowerType family) (Y := family) (clock_end_false B).symm _
      (FamilyMap.Preserves.thenFamily ((family.reindex (endpointMap B false)).reindex_preserves (intervalDrop B))
        (family.reindex_preserves (endpointMap B false))))

def upperIso : FibrantIso family ((clockContraction B).endType family true) :=
  Fibrant.reindexIso (upperChart family) (upperLift family)
    (retagPreserves (X := family) (Y := family) (clock_end_true B).symm _ (FamilyMap.identity_preserves family.kan))

def lowerProjection : Arrow (model family) (lowerType family) :=
  (projection family false).thenFamily (lowerIso family).backward

def upperProjection : Arrow (model family) family :=
  (projection family true).thenFamily (upperIso family).backward

theorem lowerProjection_read {d : Nat} (point : (model family).family.total.At d) :
    (lowerChart family).value.apply ((lowerProjection family).value.apply point) =
      ((clockContraction B).endInclude family false).value.apply ((projection family false).value.apply point) :=
  (lowerLift family).lift_value _ _ _

theorem upperProjection_read {d : Nat} (point : (model family).family.total.At d) :
    (upperProjection family).value.apply point =
      ((clockContraction B).endInclude family true).value.apply ((projection family true).value.apply point) :=
  (upperLift family).lift_value _ _ _

private def invertIso {K : Context.{u}} {X Y : Model K} (iso : FibrantIso X Y) :
    Inverse (E := SignatureNativeUniverseRoofs.category K) iso.backward :=
  ⟨iso.forward, FamilyMap.equal_of_value_eq iso.forward_backward, FamilyMap.equal_of_value_eq iso.backward_forward⟩

theorem lowerProjection_marked : Marked (lowerProjection family) :=
  Marked.thenMap (projection_marked family false) (Marked.ofInverse (invertIso (lowerIso family)))

theorem upperProjection_marked : Marked (upperProjection family) :=
  Marked.thenMap (projection_marked family true) (Marked.ofInverse (invertIso (upperIso family)))

end NormalEndModels

abbrev lowerMap : Arrow (lowerType family) (lowerType target) :=
  reindexArrow (intervalDrop B) (reindexArrow (endpointMap B false) arrow)

private theorem lowerMap_read {d : Nat} (point : (lowerType family).family.total.At d) :
    (lowerChart target).value.apply ((lowerMap arrow).value.apply point) = arrow.value.apply ((lowerChart family).value.apply point) := by
  let p := intervalDrop B
  let zero := endpointMap B false
  let left := (family.reindex zero).family.reindexFamilyMap p
  let mark := congrArg (target.family.reindexFamilyMap zero).value.apply (reindexArrow_apply_project p (reindexArrow zero arrow) point)
  exact mark.trans (reindexArrow_apply_project zero arrow (left.value.apply point))

theorem lowerProjection_natural : (map arrow).thenFamily (lowerProjection target) =
    (lowerProjection family).thenFamily (lowerMap arrow) := by
  apply FamilyMap.equal_of_value_eq
  intro d point
  apply (lowerLift target).ext
  · exact (((map arrow).thenFamily (lowerProjection target)).over point).trans
      (((lowerProjection family).thenFamily (lowerMap arrow)).over point).symm
  · exact (lowerProjection_read target ((map arrow).value.apply point)).trans
      ((SignatureNativeLinePathSpans.map_endpoint_value (clockContraction B) arrow false point).trans
        ((congrArg arrow.value.apply (lowerProjection_read family point).symm).trans
          (lowerMap_read arrow ((lowerProjection family).value.apply point)).symm))

theorem upperProjection_natural : (map arrow).thenFamily (upperProjection target) =
    (upperProjection family).thenFamily arrow := by
  apply FamilyMap.equal_of_value_eq
  intro d point
  exact (upperProjection_read target ((map arrow).value.apply point)).trans
    ((SignatureNativeLinePathSpans.map_endpoint_value (clockContraction B) arrow true point).trans
      (congrArg arrow.value.apply (upperProjection_read family point).symm))

section UpperRestriction

open SignatureNativeLinePathSpans (substitute reindexSpan reindexSpanInverse)

private theorem naturalLine_ext {P K : Context.{u}} {first next : NaturalTypeLine P K}
    (same : @first.line = @next.line) : first = next := by
  cases first
  cases next
  cases same
  rfl

theorem upper_line (B : Context.{u}) :
    substitute (clockContraction B) (endpointMap B true) = SignatureNativeCodeLineTransportSpans.clock B :=
  naturalLine_ext (funext fun _ => funext fun point => line_at_upper B point)

/-- At the upper endpoint the moving span is the genuine closed-interval path span,
    with every retained path read at the same full base line. -/
def upperSpanComparison (family : Model (Cylinder B)) :
    (forward : Arrow ((model family).reindex (endpointMap B true))
      (SignatureNativeLinePathSpans.model (SignatureNativeCodeLineTransportSpans.clock B) family)) ×
    Inverse (E := SignatureNativeUniverseRoofs.category B) forward := by
  let pack (line : NaturalTypeLine B (Cylinder B)) :=
    (forward : Arrow ((model family).reindex (endpointMap B true)) (SignatureNativeLinePathSpans.model line family)) ×
    Inverse (E := SignatureNativeUniverseRoofs.category B) forward
  let base := endpointMap B true
  have compared : pack (substitute (clockContraction B) base) :=
    ⟨reindexSpan (clockContraction B) family base, reindexSpanInverse (clockContraction B) family base⟩
  exact (upper_line B) ▸ compared

end UpperRestriction

end
end NatCubical.Glue.Sections.SignatureNativeCodeLineClockSpan
