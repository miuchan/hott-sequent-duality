import CubicalSignatureNativeSignedSpanGlueData
import CubicalSignatureNativeMarkedSpanSections

namespace NatCubical.Glue.Sections.SignatureNativeSignedSpanGlueTrajectory

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeCodeLinePullbacks (Cylinder endpointMap)
open SignatureNativeCodeLineClockSpan (intervalDrop)
open SignatureNativeCodeLineTransportSpans (clock clock_endpoint)
open SignatureNativeUniverseRoofs (Model)
open SignatureNativeFixedCodeLineTransport (EndpointSpan)
open SignatureNativeMarkedSpanSections (sections crossing crossing_end)
open SignatureNativeSignedSpanGlueData
  (data face sign sign_value sign_restrict endpoint sign_endpoint partProjection forward_value forward_base)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths (paths)

universe u

noncomputable section

variable {A : Context.{u}} {ends : Bool → Model A} (span : EndpointSpan ends)

private abbrev D := data ends span (sections span)
private abbrev input := span.apex.family.total
private abbrev interval (point : (input span).At d) := (clock A).line (span.apex.family.projection.apply point)
private abbrev drop := span.apex.family.reindexFamilyMap (intervalDrop A)
private abbrev pull := span.apex.family.reindexLift (intervalDrop A)

private def basePoint {d : Nat} (point : (input span).At d) : (D span).Base.At (d+1) :=
  (pull span).lift (interval span point) ((crossing span).line point) ((crossing span).lineAt point)

private theorem base_position {d : Nat} (point : (input span).At d) :
    (D span).baseOver.apply (basePoint span point) = interval span point :=
  (pull span).lift_parameter _ _ _

private theorem base_reads {d : Nat} (point : (input span).At d) :
    (drop span).value.apply (basePoint span point) = (crossing span).line point :=
  (pull span).lift_value _ _ _

private theorem interval_natural {d e : Nat} (point : (input span).At d) (sub : CubeSub d e) :
    (Cylinder A).restrict (interval span point) sub.lift = interval span ((input span).restrict point sub) :=
  ((clock A).natural (span.apex.family.projection.apply point) sub).trans
    (congrArg (clock A).line (span.apex.family.projection.natural point sub))

private theorem base_natural {d e : Nat} (point : (input span).At d) (sub : CubeSub d e) :
    (D span).Base.restrict (basePoint span point) sub.lift = basePoint span ((input span).restrict point sub) := by
  apply (pull span).ext
  · exact ((D span).baseOver.natural (basePoint span point) sub.lift).symm.trans
      ((congrArg (fun cube => (Cylinder A).restrict cube sub.lift) (base_position span point)).trans
        ((interval_natural span point sub).trans (base_position span ((input span).restrict point sub)).symm))
  · exact ((drop span).value.natural (basePoint span point) sub.lift).symm.trans
      ((congrArg ((input span).restrict · sub.lift) (base_reads span point)).trans
        (((crossing span).natural point sub).trans (base_reads span ((input span).restrict point sub)).symm))

private abbrev tag {d e : Nat} (point : (input span).At d) (sub : CubeSub (d+1) e)
    (active : (face A).holds ((Cylinder A).restrict (interval span point) sub)) : Bool :=
  sign A ⟨(Cylinder A).restrict (interval span point) sub, active⟩

private def tagged {d : Nat} (side : Bool) (point : (input span).At d) : (D span).Part.At d :=
  ⟨side, (span.leg side).value.apply point⟩

private theorem tagged_eq {d : Nat} {s t : Bool} {x y : (input span).At d}
    (side : s = t) (point : x = y) : tagged span s x = tagged span t y := by
  cases side
  cases point
  rfl

private def partAt {d e : Nat} (point : (input span).At d) (sub : CubeSub (d+1) e)
    (active : (face A).holds ((Cylinder A).restrict (interval span point) sub)) : (D span).Part.At e :=
  tagged span (tag span point sub active) ((input span).restrict point (exteriorMap sub))

private theorem tagged_natural {d e : Nat} (side : Bool) (point : (input span).At d) (sub : CubeSub d e) :
    (D span).Part.restrict (tagged span side point) sub = tagged span side ((input span).restrict point sub) :=
  congrArg (Sigma.mk side) ((span.leg side).value.natural point sub)

private theorem tag_compose {d e k : Nat} (point : (input span).At d) (sub : CubeSub (d+1) e) (next : CubeSub e k)
    (active : (face A).holds ((Cylinder A).restrict (interval span point) sub))
    (continued : (face A).holds ((Cylinder A).restrict (interval span point) (sub.thenDo next))) :
    tag span point (sub.thenDo next) continued = tag span point sub active :=
  (congrArg (sign A) (Subtype.ext ((Cylinder A).compose (interval span point) sub next).symm)).trans
    (sign_restrict A ⟨_, active⟩ next)

private theorem part_natural {d e k : Nat} (point : (input span).At d) (sub : CubeSub (d+1) e) (next : CubeSub e k)
    (active : (face A).holds ((Cylinder A).restrict (interval span point) sub))
    (continued : (face A).holds ((Cylinder A).restrict (interval span point) (sub.thenDo next))) :
    (D span).Part.restrict (partAt span point sub active) next = partAt span point (sub.thenDo next) continued :=
  (tagged_natural span _ _ next).trans
    (tagged_eq span (tag_compose span point sub next active continued).symm
      (((input span).compose point (exteriorMap sub) next).trans
        (congrArg ((input span).restrict point) (cube_compose CubeSub.weaken sub next))))

private theorem part_congruent {d e : Nat} (point : (input span).At d) {first next : CubeSub (d+1) e}
    (same : CubeEquivalent first next) (active : (face A).holds ((Cylinder A).restrict (interval span point) first))
    (after : (face A).holds ((Cylinder A).restrict (interval span point) next)) :
    partAt span point first active = partAt span point next after :=
  tagged_eq span (congrArg (sign A) (Subtype.ext ((Cylinder A).congruent (interval span point) same)))
    ((input span).congruent point (same.before CubeSub.weaken))

private def clockProjection : Map (Cylinder A) (representable 1) := ⟨Prod.snd, fun _ _ => rfl⟩

private theorem sign_factor {d e : Nat} (point : (input span).At d) (sub : CubeSub (d+1) e)
    (active : (face A).holds ((Cylinder A).restrict (interval span point) sub)) :
    CubeEquivalent ((CubeSub.close (tag span point sub active)).thenDo (exteriorMap sub)) sub := by
  let atFace := ((Cylinder A).restrict (interval span point) sub)
  let side := tag span point sub active
  have visible := (SignatureNativePrefixCodeLineKanRealignment.signFace_iff A side atFace).mpr
    (sign_value A ⟨atFace, active⟩)
  have clockName : (clockProjection (A := A)).apply atFace = Quot.mk _ (fun _ : Fin 1 => sub 0) := rfl
  have exactSign := (CofibrantParameterFace.ofExtent_holds_name (Extent.newest 0 side)
    (Extent.newest_allowed 0 side) (clockProjection (A := A)) atFace (fun _ : Fin 1 => sub 0) clockName).mp visible
  exact Extent.factor_newest side sub ((Extent.newest_holds side sub).mpr ((Extent.newest_holds side _).mp exactSign))

private theorem clockFace {d : Nat} (point : (input span).At d) (side : Bool) :
    (Cylinder A).restrict (interval span point) (CubeSub.close side) =
      (endpointMap A side).apply (span.apex.family.projection.apply point) :=
  congrArg (fun map => map.apply (span.apex.family.projection.apply point)) (clock_endpoint A side)

private theorem part_agrees {d e : Nat} (point : (input span).At d) (sub : CubeSub (d+1) e)
    (active : (face A).holds ((Cylinder A).restrict (interval span point) sub)) :
    (D span).forward.apply (partAt span point sub active) = (D span).Base.restrict (basePoint span point) sub := by
  let side := tag span point sub active
  let origin := (input span).restrict point (exteriorMap sub)
  let part := partAt span point sub active
  apply (pull span).ext
  · refine (forward_base ends span (sections span) part).trans ?_
    have index : ((ends side).family.projection.apply ((span.leg side).value.apply origin)) =
        (A.restrict (A.restrict (span.apex.family.projection.apply point) CubeSub.weaken) sub) :=
      ((span.leg side).over origin).trans
        (((span.apex.family.projection.natural point (exteriorMap sub))).symm.trans
          (A.compose (span.apex.family.projection.apply point) CubeSub.weaken sub).symm)
    exact (Prod.ext index (sign_value A ⟨_, active⟩).symm).trans
      ((congrArg (fun cube => (Cylinder A).restrict cube sub) (base_position span point)).symm.trans
        ((D span).baseOver.natural (basePoint span point) sub))
  · refine (forward_value ends span (sections span) part).trans ?_
    have endpoint := congrArg (fun map => map.value.apply point) (crossing_end span side)
    have factor := (input span).congruent ((crossing span).line point) (sign_factor span point sub active)
    exact (((sections span side).value.natural ((span.leg side).value.apply point) (exteriorMap sub)).trans
      (congrArg (sections span side).value.apply ((span.leg side).value.natural point (exteriorMap sub)))).symm.trans
      ((congrArg ((input span).restrict · (exteriorMap sub)) endpoint.symm).trans
        (((input span).compose ((crossing span).line point) (CubeSub.close side) (exteriorMap sub)).trans
          (factor.trans ((congrArg ((input span).restrict · sub) (base_reads span point)).symm.trans
            ((drop span).value.natural (basePoint span point) sub)))))

private def atPoint {d : Nat} (point : (input span).At d) : (D span).Value (interval span point) where
  base := basePoint span point
  base_at := base_position span point
  pieces := partAt span point
  natural := part_natural span point
  congruent := part_congruent span point
  agrees := part_agrees span point

/-- The original span apex maps to entire Glue trajectories, with
    exactly its two actual marked legs at the signed ends. -/
def trajectory : Map (input span) (paths (D span).glued) where
  apply point := ⟨interval span point, atPoint span point⟩
  natural point sub := by
    let names := interval_natural span point sub
    refine Sigma.ext names (Data.Value.heq_components names (base_natural span point sub) ?_)
    intro k next first after
    have clocks : (Cylinder A).restrict (interval span point) (sub.lift.thenDo next) =
        (Cylinder A).restrict (interval span ((input span).restrict point sub)) next :=
      ((Cylinder A).compose (interval span point) sub.lift next).symm.trans (congrArg ((Cylinder A).restrict · next) names)
    exact tagged_eq span (congrArg (sign A) (Subtype.ext clocks))
      ((congrArg ((input span).restrict point) (exteriorMap_lift sub next)).trans
        ((input span).compose point sub (exteriorMap next)).symm)

def atSigned (side : Bool) {d : Nat} (point : (ends side).family.total.At d) : (D span).glued.At d :=
  ⟨(endpointMap A side).apply point.1, (D span).fromPart ⟨⟨side, point⟩, rfl⟩⟩

private theorem on_end {d : Nat} (side : Bool) (point : (input span).At d) :
    (face A).holds ((Cylinder A).restrict (interval span point) (CubeSub.close side)) := by
  rw [clockFace span point side]
  exact ((endpoint A side).apply (span.apex.family.projection.apply point)).property

private theorem part_end {d : Nat} (side : Bool) (point : (input span).At d) :
    partAt span point (CubeSub.close side) (on_end span side point) = tagged span side point := by
  have same : tag span point (CubeSub.close side) (on_end span side point) = side :=
    (congrArg (sign A) (Subtype.ext (clockFace span point side))).trans (sign_endpoint A side (span.apex.family.projection.apply point))
  exact tagged_eq span same
    ((congrArg ((input span).restrict point) (weaken_close d side)).trans ((input span).identity point))

theorem trajectory_base {d : Nat} (point : (input span).At d) :
    ((trajectory span).apply point).1 = (clock A).line (span.apex.family.projection.apply point) := rfl

/-- Forgetting the Glue pieces reads the entire selected apex crossing. -/
theorem trajectory_unglue {d : Nat} (point : (input span).At d) :
    (drop span).value.apply ((D span).unglue.apply ((trajectory span).apply point)) = (crossing span).line point :=
  base_reads span point

theorem trajectory_end (side : Bool) {d : Nat} (point : (input span).At d) :
    (D span).glued.restrict ((trajectory span).apply point) (CubeSub.close side) =
      atSigned span side ((span.leg side).value.apply point) := by
  let endValue := ((span.leg side).value.apply point)
  have baseEq : (Cylinder A).restrict (interval span point) (CubeSub.close side) = (endpointMap A side).apply endValue.1 :=
    (clockFace span point side).trans (congrArg (endpointMap A side).apply ((span.leg side).over point).symm)
  refine Sigma.ext baseEq (Data.Value.heq_components baseEq ?_ ?_)
  · exact (part_agrees span point (CubeSub.close side) (on_end span side point)).symm.trans
      (congrArg (D span).forward.apply (part_end span side point))
  · intro e sub before after
    exact (part_natural span point (CubeSub.close side) sub (on_end span side point) before).symm.trans
      (congrArg ((D span).Part.restrict · sub) (part_end span side point))

end
end NatCubical.Glue.Sections.SignatureNativeSignedSpanGlueTrajectory
