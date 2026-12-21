import CubicalSignatureKaposiKovacsDisplayedRules

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedEndpointAdjustment

open BoundSides (CubeSub)
open SignatureKaposiKovacsDisplayedRules

universe u v w z

section CubicalAdjustment

variable {A : Presheaf.{v}} (display : Fibrant.{v,w} A)

/-- A path lift together with two endpoint paths in the appropriate
fixed fibres. The comparison dimension is independent of the path. -/
structure EndpointMove (d : Nat) where
  picture : A.At (d+1)
  cap : display.family.total.At (d+1)
  capAt : display.family.projection.apply cap = picture
  walls : Bool → display.family.total.At (d+1)
  wallAt : ∀ side, display.family.projection.apply (walls side) =
    A.restrict (A.restrict picture (CubeSub.close side)) CubeSub.weaken
  starts : ∀ side, display.family.total.restrict (walls side) (CubeSub.close false) =
    display.family.total.restrict cap (CubeSub.close side)

namespace EndpointMove

variable {display} {d : Nat} (change : EndpointMove display d)

def extent (d : Nat) : Extent (d+1) :=
  (Extent.newest d false).union (Extent.newest d true)

def side : Wall display.family.total (extent d) :=
  @Wall.union _ _ _ _ (Wall.atNewest (change.walls false) false) (Wall.atNewest (change.walls true) true)
    (fun {_} sub => Extent.newestDecidable false sub)
    (fun sub left right => (Extent.newest_disjoint sub left right).elim)

theorem side_false {e : Nat} (sub : CubeSub (d+1) e) (active : (Extent.newest d false).holds sub) :
    change.side.value sub (.inl active) =
      display.family.total.restrict (change.walls false) (exteriorMap sub).lift := by
  letI {e} (next : CubeSub (d+1) e) := Extent.newestDecidable false next
  exact Wall.union_left (Wall.atNewest (change.walls false) false) (Wall.atNewest (change.walls true) true)
    (fun sub left right => (Extent.newest_disjoint sub left right).elim) sub active

theorem side_true {e : Nat} (sub : CubeSub (d+1) e) (active : (Extent.newest d true).holds sub) :
    change.side.value sub (.inr active) =
      display.family.total.restrict (change.walls true) (exteriorMap sub).lift := by
  letI {e} (next : CubeSub (d+1) e) := Extent.newestDecidable false next
  exact Wall.union_right (Wall.atNewest (change.walls false) false) (Wall.atNewest (change.walls true) true)
    (fun sub left right => (Extent.newest_disjoint sub left right).elim) sub active

private theorem side_at {e : Nat} (side : Bool) (sub : CubeSub (d+1) e)
    (onFace : (Extent.newest d side).holds sub) :
    display.family.projection.apply (display.family.total.restrict (change.walls side) (exteriorMap sub).lift) =
      A.restrict (A.restrict change.picture CubeSub.weaken) sub.lift := by
  rw [← display.family.projection.natural, change.wallAt]
  calc
    _ = A.restrict (A.restrict (A.restrict change.picture (CubeSub.close side)) (exteriorMap sub)) CubeSub.weaken :=
      restrict_weaken_lift A _ _
    _ = A.restrict (A.restrict change.picture sub) CubeSub.weaken :=
      congrArg (fun value => A.restrict value CubeSub.weaken)
        ((A.compose change.picture (CubeSub.close side) (exteriorMap sub)).trans
          (A.congruent change.picture (Extent.factor_newest side sub onFace)))
    _ = _ := (restrict_weaken_lift A change.picture sub).symm

private theorem side_starts {e : Nat} (side : Bool) (sub : CubeSub (d+1) e)
    (onFace : (Extent.newest d side).holds sub) :
    display.family.total.restrict (display.family.total.restrict (change.walls side) (exteriorMap sub).lift)
      (CubeSub.close false) = display.family.total.restrict change.cap sub := by
  rw [← Box.end_restrict, change.starts, display.family.total.compose]
  exact display.family.total.congruent change.cap (Extent.factor_newest side sub onFace)

def box : Box display.family.projection (d+1) where
  parameter := A.restrict change.picture CubeSub.weaken
  extent := extent d
  cap := change.cap
  side := change.side
  capAt := change.capAt.trans (restrict_weaken_close A change.picture false).symm
  sideAt sub active := by
    rcases active with left | right
    · rw [change.side_false sub left]
      exact change.side_at false sub left
    · rw [change.side_true sub right]
      exact change.side_at true sub right
  lower sub active := by
    change display.family.total.restrict (change.side.value sub active) (CubeSub.close false) = _
    rcases active with left | right
    · rw [change.side_false sub left]
      exact change.side_starts false sub left
    · rw [change.side_true sub right]
      exact change.side_starts true sub right

theorem allowed (d : Nat) : Cofibrations.original.allows (extent d) :=
  Cofibrations.original.union (Extent.newest_allowed d false) (Extent.newest_allowed d true)

def fill : display.family.total.At ((d+1)+1) :=
  display.kan.cchmFilling.fill change.box (allowed d)

theorem fill_at : display.family.projection.apply change.fill = A.restrict change.picture CubeSub.weaken :=
  display.kan.cchmFilling.atParameter change.box (allowed d)

theorem fill_cap : display.family.total.restrict change.fill (CubeSub.close false) = change.cap :=
  display.kan.cchmFilling.lower change.box (allowed d)

theorem fill_wall (side : Bool) :
    display.family.total.restrict change.fill (CubeSub.close side).lift = change.walls side := by
  cases side with
  | false =>
    let active := Extent.newest_close_active d false
    have wall := display.kan.cchmFilling.onSide change.box (allowed d) (CubeSub.close false) (.inl active)
    refine wall.trans ((change.side_false _ active).trans ?_)
    change display.family.total.restrict (change.walls false) (CubeSub.identity : CubeSub d d).lift = _
    rw [cube_lift_identity, display.family.total.identity]
  | true =>
    let active := Extent.newest_close_active d true
    have wall := display.kan.cchmFilling.onSide change.box (allowed d) (CubeSub.close true) (.inr active)
    refine wall.trans ((change.side_true _ active).trans ?_)
    change display.family.total.restrict (change.walls true) (CubeSub.identity : CubeSub d d).lift = _
    rw [cube_lift_identity, display.family.total.identity]

def adjust : display.family.total.At (d+1) :=
  display.family.total.restrict change.fill (CubeSub.close true)

theorem adjust_at : display.family.projection.apply change.adjust = change.picture :=
  (display.family.projection.natural change.fill _).symm.trans
    ((congrArg (fun axis => A.restrict axis (CubeSub.close true)) change.fill_at).trans
      (restrict_weaken_close A change.picture true))

theorem adjust_face (side : Bool) :
    display.family.total.restrict change.adjust (CubeSub.close side) =
      display.family.total.restrict (change.walls side) (CubeSub.close true) :=
  (Box.end_restrict change.fill (CubeSub.close side) true).trans
    (congrArg (fun value => display.family.total.restrict value (CubeSub.close true)) (change.fill_wall side))

def pull {e : Nat} (sub : CubeSub d e) : EndpointMove display e where
  picture := A.restrict change.picture sub.lift
  cap := display.family.total.restrict change.cap sub.lift
  capAt := (display.family.projection.natural _ _).symm.trans
    (congrArg (fun value => A.restrict value sub.lift) change.capAt)
  walls side := display.family.total.restrict (change.walls side) sub.lift
  wallAt side := by
    rw [← display.family.projection.natural, change.wallAt, restrict_weaken_lift, Box.end_restrict]
  starts side := by
    rw [← Box.end_restrict, change.starts, Box.end_restrict]

/-- The whole adjustment box, including both supplied paths, is the
literal pullback of the old box. -/
theorem box_pull {e : Nat} (sub : CubeSub d e) :
    change.box.pull sub.lift = (change.pull sub).box := by
  apply Box.ext_components
  · exact restrict_weaken_lift A change.picture sub.lift
  · apply Extent.ext_holds
    intro f next
    exact or_congr ((Extent.newest_holds _ _).trans (Extent.newest_holds _ _).symm)
      ((Extent.newest_holds _ _).trans (Extent.newest_holds _ _).symm)
  · rfl
  · intro f next before after
    rcases before with zero | one
    · have active : (Extent.newest e false).holds next :=
        (Extent.newest_holds false next).mpr ((Extent.newest_holds false (sub.lift.thenDo next)).mp zero)
      change change.side.value (sub.lift.thenDo next) (.inl zero) = (change.pull sub).side.value next after
      rw [change.side_false _ zero, (change.pull sub).side_false next active]
      change display.family.total.restrict (change.walls false) (exteriorMap (sub.lift.thenDo next)).lift =
        display.family.total.restrict (display.family.total.restrict (change.walls false) sub.lift) (exteriorMap next).lift
      rw [display.family.total.compose, CubeSub.lift_compose, exteriorMap_lift]
    · have active : (Extent.newest e true).holds next :=
        (Extent.newest_holds true next).mpr ((Extent.newest_holds true (sub.lift.thenDo next)).mp one)
      change change.side.value (sub.lift.thenDo next) (.inr one) = (change.pull sub).side.value next after
      rw [change.side_true _ one, (change.pull sub).side_true next active]
      change display.family.total.restrict (change.walls true) (exteriorMap (sub.lift.thenDo next)).lift =
        display.family.total.restrict (display.family.total.restrict (change.walls true) sub.lift) (exteriorMap next).lift
      rw [display.family.total.compose, CubeSub.lift_compose, exteriorMap_lift]

theorem fill_natural {e : Nat} (sub : CubeSub d e) :
    display.family.total.restrict change.fill sub.lift.lift = (change.pull sub).fill :=
  (display.kan.cchmFilling.natural change.box (allowed d) sub.lift).trans
    (display.kan.cchmFilling.fill_equal (change.box_pull sub) _ _)

theorem adjust_natural {e : Nat} (sub : CubeSub d e) :
    display.family.total.restrict change.adjust sub.lift = (change.pull sub).adjust := by
  unfold adjust
  rw [Box.end_restrict, change.fill_natural]

theorem extensional {first next : EndpointMove display d} (pictures : first.picture = next.picture)
    (caps : first.cap = next.cap) (walls : ∀ side, first.walls side = next.walls side) : first = next := by
  cases first
  cases next
  simp only [EndpointMove.mk.injEq]
  exact ⟨pictures, caps, funext walls⟩

end EndpointMove

end CubicalAdjustment

section SectionCoherence

variable {Γ : Presheaf.{u}} {A : Presheaf.{v}} {B : Presheaf.{z}} {over : Map A B}
  (line : PathLine Γ over) (display : Fibrant.{v,w} A)
  (ends : Endpoints line display) (sigma : Section display)

/-- Each section endpoint compares its actual section image to the
chosen displayed value in the same fixed algebraic fibre. -/
def endpointPath (side : Bool) : PathLine Γ display.family.projection where
  line parameter := A.restrict ((line.endpoint side).apply parameter) CubeSub.weaken
  natural parameter sub := (restrict_weaken_lift A ((line.endpoint side).apply parameter) sub).trans
    (congrArg (fun entry => A.restrict entry CubeSub.weaken) ((line.endpoint side).natural parameter sub))
  endpoint
    | false => (line.endpoint side).thenMap sigma.value
    | true => ends.lift side
  endpoint_at endSide parameter := by
    cases endSide
    · exact (sigma.projects ((line.endpoint side).apply parameter)).trans (restrict_weaken_close A _ false).symm
    · exact (ends.projects side parameter).trans (restrict_weaken_close A _ true).symm

/-- Actual sections of the two displayed endpoint path types, allowing
the chosen displayed endpoints to differ from the section images. -/
structure SectionEnds where
  path : ∀ side, Map Γ (endpointPath line display ends sigma side).displayed.total
  parameter : ∀ {d : Nat} side (entry : Γ.At d), ((path side).apply entry).1 = entry

namespace SectionEnds

variable {line display ends sigma} (boundary : SectionEnds line display ends sigma)

def cube {d : Nat} (side : Bool) (entry : Γ.At d) : display.family.total.At (d+1) :=
  ((boundary.path side).apply entry).2.value

theorem cube_at {d : Nat} (side : Bool) (entry : Γ.At d) :
    display.family.projection.apply (boundary.cube side entry) =
      A.restrict ((line.endpoint side).apply entry) CubeSub.weaken :=
  (((boundary.path side).apply entry).2.atLine).trans
    (congrArg (fun value => A.restrict ((line.endpoint side).apply value) CubeSub.weaken)
      (boundary.parameter side entry))

theorem cube_lower {d : Nat} (side : Bool) (entry : Γ.At d) :
    display.family.total.restrict (boundary.cube side entry) (CubeSub.close false) =
      sigma.value.apply ((line.endpoint side).apply entry) :=
  (((boundary.path side).apply entry).2.endpoint false).trans
    (congrArg (fun value => sigma.value.apply ((line.endpoint side).apply value)) (boundary.parameter side entry))

theorem cube_upper {d : Nat} (side : Bool) (entry : Γ.At d) :
    display.family.total.restrict (boundary.cube side entry) (CubeSub.close true) =
      (ends.lift side).apply entry :=
  (((boundary.path side).apply entry).2.endpoint true).trans
    (congrArg (ends.lift side).apply (boundary.parameter side entry))

theorem cube_natural {d e : Nat} (side : Bool) (entry : Γ.At d) (sub : CubeSub d e) :
    display.family.total.restrict (boundary.cube side entry) sub.lift =
      boundary.cube side (Γ.restrict entry sub) :=
  congrArg (fun path : (endpointPath line display ends sigma side).displayed.total.At e => path.2.value)
    ((boundary.path side).natural entry sub)

def adjustment {d : Nat} (proof : line.displayed.total.At d) : EndpointMove display d where
  picture := proof.2.value
  cap := (sigma.liftMember line proof).value
  capAt := (sigma.liftMember line proof).atLine
  walls side := boundary.cube side proof.1
  wallAt side := (boundary.cube_at side proof.1).trans
    (congrArg (fun value => A.restrict value CubeSub.weaken) (proof.2.endpoint side).symm)
  starts side := (boundary.cube_lower side proof.1).trans ((sigma.liftMember line proof).endpoint side).symm

theorem adjustment_pull {d e : Nat} (proof : line.displayed.total.At d) (sub : CubeSub d e) :
    (boundary.adjustment proof).pull sub = boundary.adjustment (line.displayed.total.restrict proof sub) :=
  EndpointMove.extensional rfl (sigma.value.natural proof.2.value sub.lift)
    (fun side => boundary.cube_natural side proof.1 sub)

/-- The section acts on the original whole path and is then adjusted
by the specified endpoint coherences to the chosen displayed ends. -/
def adjustedMember {d : Nat} (proof : line.displayed.total.At d) :
    (overLine line display ends).Member proof where
  value := (boundary.adjustment proof).adjust
  atLine := (boundary.adjustment proof).adjust_at
  endpoint side := ((boundary.adjustment proof).adjust_face side).trans (boundary.cube_upper side proof.1)

theorem adjusted_natural {d e : Nat} (proof : line.displayed.total.At d) (sub : CubeSub d e) :
    display.family.total.restrict (boundary.adjustedMember proof).value sub.lift =
      (boundary.adjustedMember (line.displayed.total.restrict proof sub)).value :=
  ((boundary.adjustment proof).adjust_natural sub).trans (congrArg EndpointMove.adjust (boundary.adjustment_pull proof sub))

def adjustedProof : Map line.displayed.total (displayedIdentity line display ends).family.total where
  apply proof := ⟨proof, boundary.adjustedMember proof⟩
  natural proof sub := Sigma.ext rfl (PathLine.Member.heq_value rfl (boundary.adjusted_natural proof sub))

/-- The section coherence fibre compares the adjusted section image
with the given displayed proof, over the same whole algebraic proof. -/
def coherenceLine : PathLine (displayedIdentity line display ends).family.total
    (displayedIdentity line display ends).family.projection where
  line proof := line.displayed.total.restrict proof.1 CubeSub.weaken
  natural proof sub := restrict_weaken_lift line.displayed.total proof.1 sub
  endpoint
    | false => (displayedIdentity line display ends).family.projection.thenMap boundary.adjustedProof
    | true => Map.identityMap _
  endpoint_at side proof := by
    cases side <;> exact (restrict_weaken_close line.displayed.total proof.1 _).symm

def coherence : Fibrant (displayedIdentity line display ends).family.total :=
  boundary.coherenceLine.fibrant (displayedIdentity line display ends).kan

theorem coherence_lower {d : Nat} (proof : (displayedIdentity line display ends).family.total.At d)
    (coherent : boundary.coherenceLine.Member proof) :
    (displayedIdentity line display ends).family.total.restrict coherent.value (CubeSub.close false) =
      boundary.adjustedProof.apply proof.1 :=
  coherent.endpoint false

theorem coherence_upper {d : Nat} (proof : (displayedIdentity line display ends).family.total.At d)
    (coherent : boundary.coherenceLine.Member proof) :
    (displayedIdentity line display ends).family.total.restrict coherent.value (CubeSub.close true) = proof :=
  coherent.endpoint true

def coherence_reflexive {d : Nat} (proof : line.displayed.total.At d) :
    boundary.coherenceLine.Member (boundary.adjustedProof.apply proof) where
  value := (displayedIdentity line display ends).family.total.restrict (boundary.adjustedProof.apply proof) CubeSub.weaken
  atLine := rfl
  endpoint side := by
    cases side <;> exact restrict_weaken_close _ _ _

/-- Assemble the canonical coherence for the adjusted image into a
single natural section, over the original whole proof. -/
def coherentImage : Map line.displayed.total boundary.coherence.family.total where
  apply proof := ⟨boundary.adjustedProof.apply proof, boundary.coherence_reflexive proof⟩
  natural proof sub := by
    let compared := boundary.adjustedProof.natural proof sub
    apply Sigma.ext compared
    apply PathLine.Member.heq_value compared
    exact (restrict_weaken_lift _ (boundary.adjustedProof.apply proof) sub).trans
      (congrArg (fun value => (displayedIdentity line display ends).family.total.restrict value CubeSub.weaken) compared)

theorem coherentImage_over {d : Nat} (proof : line.displayed.total.At d) :
    ((boundary.coherentImage.apply proof).1).1 = proof := rfl

/-- The chosen Kan interpretation of section coherence survives general
parameter substitution with the original adjusted section image. -/
def coherence_substitution {Δ : Presheaf} (change : Map Δ (displayedIdentity line display ends).family.total) :
    FibrantIso ((boundary.coherenceLine.precompose change).fibrant (displayedIdentity line display ends).kan)
      (boundary.coherence.reindex change) :=
  boundary.coherenceLine.precomposeIso change _

end SectionEnds

end SectionCoherence

section TransportReadback

variable {Γ : Presheaf.{u}} {A : Presheaf.{v}} {B : Presheaf.{z}} {over : Map A B}
  (line : PathLine Γ over) (display : Fibrant.{v,w} A)
  (ends : Endpoints line display)

private theorem lowerAt {d : Nat} (proof : line.displayed.total.At d) :
    display.family.projection.apply ((ends.lift false).apply proof.1) =
      A.restrict proof.2.value (CubeSub.close false) :=
  (ends.projects false proof.1).trans (proof.2.endpoint false).symm

private def fromMove {d : Nat} (proof : line.displayed.total.At d)
    (comparison : (Transport.transportLine line (ends := ends)).Member proof) : EndpointMove display d where
  picture := proof.2.value
  cap := display.kan.lineForwardFill proof.2.value ((ends.lift false).apply proof.1) (lowerAt line display ends proof)
  capAt := display.kan.lineForwardFill_at _ _ _
  walls side := if side then comparison.value else
    display.family.total.restrict ((ends.lift false).apply proof.1) CubeSub.weaken
  wallAt side := by
    cases side
    · exact (display.family.projection.natural _ _).symm.trans
        (congrArg (fun value => A.restrict value CubeSub.weaken) (lowerAt line display ends proof))
    · exact comparison.atLine.trans
        (congrArg (fun value => A.restrict value CubeSub.weaken) (proof.2.endpoint true).symm)
  starts side := by
    cases side
    · exact (restrict_weaken_close display.family.total _ false).trans (display.kan.lineForwardFill_lower _ _ _).symm
    · exact (comparison.endpoint false).trans (display.kan.lineForwardFill_upper _ _ _).symm

private theorem fromMove_pull {d e : Nat} (proof : line.displayed.total.At d)
    (comparison : (Transport.transportLine line (ends := ends)).Member proof) (sub : CubeSub d e) :
    (fromMove line display ends proof comparison).pull sub =
      fromMove line display ends (line.displayed.total.restrict proof sub) (comparison.restrict sub) := by
  refine EndpointMove.extensional rfl ?_ ?_
  · let next := line.displayed.total.restrict proof sub
    have equal := (ends.lift false).natural proof.1 sub
    have checked := lowerAt line display ends next
    have transformed := (congrArg display.family.projection.apply equal).trans checked
    exact (display.kan.lineForwardFill_natural proof.2.value ((ends.lift false).apply proof.1)
      (lowerAt line display ends proof) sub transformed).trans
      (display.kan.lineForwardFill_cap_congr _ equal transformed checked)
  · intro side
    cases side
    · exact (restrict_weaken_lift display.family.total ((ends.lift false).apply proof.1) sub).trans
        (congrArg (fun value => display.family.total.restrict value CubeSub.weaken) ((ends.lift false).natural proof.1 sub))
    · rfl

/-- Read a transport equality back as a displayed path. Keep the
chosen lower end fixed and move the upper end along the supplied
transport equation; the original algebraic proof is unchanged. -/
def fromTransportMember {d : Nat} (proof : line.displayed.total.At d)
    (comparison : (Transport.transportLine line (ends := ends)).Member proof) :
    (overLine line display ends).Member proof where
  value := (fromMove line display ends proof comparison).adjust
  atLine := (fromMove line display ends proof comparison).adjust_at
  endpoint side := ((fromMove line display ends proof comparison).adjust_face side).trans (by
    cases side
    · exact restrict_weaken_close display.family.total _ true
    · exact comparison.endpoint true)

theorem fromTransportMember_natural {d e : Nat} (proof : line.displayed.total.At d)
    (comparison : (Transport.transportLine line (ends := ends)).Member proof) (sub : CubeSub d e) :
    display.family.total.restrict (fromTransportMember line display ends proof comparison).value sub.lift =
      (fromTransportMember line display ends (line.displayed.total.restrict proof sub) (comparison.restrict sub)).value :=
  ((fromMove line display ends proof comparison).adjust_natural sub).trans
    (congrArg EndpointMove.adjust (fromMove_pull line display ends proof comparison sub))

/-- The two transport presentations have maps in both directions over
the same proof context. This map is the transport-to-path direction. -/
def fromTransportEquation :
    Map (Transport.transportIdentity line (ends := ends)).family.total
      (displayedIdentity line display ends).family.total where
  apply proof := ⟨proof.1, fromTransportMember line display ends proof.1 proof.2⟩
  natural proof sub := Sigma.ext rfl (PathLine.Member.heq_value rfl
    (fromTransportMember_natural line display ends proof.1 proof.2 sub))

theorem fromTransportEquation_over {d : Nat} (proof : (Transport.transportIdentity line (ends := ends)).family.total.At d) :
    ((fromTransportEquation line display ends).apply proof).1 = proof.1 := rfl

end TransportReadback

end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedEndpointAdjustment
