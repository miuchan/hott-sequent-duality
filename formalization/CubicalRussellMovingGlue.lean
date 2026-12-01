import CubicalRussellMovingUa
import CubicalHomotopyParameter
import CubicalRussellEquivPathPatch

namespace NatCubical.Glue.Sections

open BoundSides (CubeSub Dimension)

namespace RelativeMapHomotopy

variable {source target : Presheaf.{u}} {context : Presheaf.{v}} {a : Map source context} {b : Map target context}
variable (hom : RelativeMapHomotopy a b)

/-- Evaluate an actual relative homotopy at a generalized interval name. -/
def atPosition {e : Nat} (value : source.At e) (time : (representable 1).At e) : target.At e :=
  Quot.lift (fun sub => target.restrict (hom.line value) (substituteNewest (sub 0)))
    (fun _ _ same => target.congruent _ (substituteNewest_equiv (same 0))) time

theorem atPosition_parameter {e : Nat} (member : source.At e) (time : (representable 1).At e) :
    b.apply (hom.atPosition member time) = a.apply member := by
  induction time using Quot.ind with
  | mk name =>
    change b.apply (target.restrict (hom.line member) (substituteNewest (name 0))) = _
    rw [← b.natural, hom.lineAt, context.compose]
    exact context.identity _

theorem atPosition_natural {e f : Nat} (member : source.At e) (time : (representable 1).At e) (sub : CubeSub e f) :
    target.restrict (hom.atPosition member time) sub =
      hom.atPosition (source.restrict member sub) ((representable 1).restrict time sub) := by
  induction time using Quot.ind with
  | mk name =>
    change target.restrict (target.restrict (hom.line member) (substituteNewest (name 0))) sub =
      target.restrict (hom.line (source.restrict member sub)) (substituteNewest ((name 0).subst sub))
    rw [target.compose, substituteNewest_restrict, ← target.compose, hom.natural]

def endpointPosition (e : Nat) (side : Bool) : (representable 1).At e :=
  Quot.mk _ (fun _ => if side then .top else .bottom)

theorem atPosition_endpoint {e : Nat} (member : source.At e) (side : Bool) :
    hom.atPosition member (endpointPosition e side) = (hom.atEnd side).value.apply member := by
  cases side <;> rfl

end RelativeMapHomotopy

namespace Russell.MovingUa

universe u

variable {d : Nat} (A B : RussellCode.{u} d)
variable (path : (pathOfCodes A B).Member (genericCube d))

abbrev movingExtent (d : Nat) : Extent ((d+1)+1) :=
  (uaExtent d).cylinder

abbrev movingContext (d : Nat) := (movingExtent d).asFace.context

def parameterDrop (d : Nat) : Map (movingContext d) (uaContext d) :=
  (uaExtent d).restrictMap CubeSub.weaken

def position (d : Nat) : Map (movingContext d) (representable 1) :=
  (movingExtent d).includeFace.thenMap (cubeMap (fun _ => .literal 0 true))

theorem position_at_end {e : Nat} (side : Bool) (point : (uaContext d).At e) :
    (position d).apply (((uaExtent d).endMap side).apply point) = RelativeMapHomotopy.endpointPosition e side := by
  rcases point with ⟨name, active⟩
  induction name using Quot.ind with
  | mk sub =>
    cases side <;> rfl

theorem parameterDrop_end (side : Bool) :
    ((uaExtent d).endMap side).thenMap (parameterDrop d) = Map.identityMap (uaContext d) := by
  apply Map.equal_of_apply_eq
  intro e point
  rcases point with ⟨name, active⟩
  induction name using Quot.ind with
  | mk sub => exact Subtype.ext (congrArg (Quot.mk _) (exteriorMap_close side sub))

abbrev movingBase := (uaBase B).reindex (uaExterior (d+1))
abbrev movingPart := (uaPart A B).reindex (parameterDrop d)
abbrev movingTarget := (targetPart B).reindex (parameterDrop d)

abbrev movingPartProjection := (uaPart A B).family.reindexFamilyMap (parameterDrop d)
abbrev movingTargetProjection := (targetPart B).family.reindexFamilyMap (parameterDrop d)
abbrev movingTargetLift := (targetPart B).family.reindexLift (parameterDrop d)

private theorem target_square :
    (movingBase B).reindex (movingExtent d).includeFace = movingTarget B :=
  ((uaBase B).reindex_compose (uaExterior (d+1)) (movingExtent d).includeFace).trans
    ((congrArg (uaBase B).reindex ((uaExtent d).include_restrictMap CubeSub.weaken).symm).trans
      (((uaBase B).reindex_compose (uaExtent d).includeFace (parameterDrop d)).symm.trans
        (congrArg (fun family : Fibrant.{0,u} (uaContext d) => family.reindex (parameterDrop d)) (B.reindex_compose (uaExterior d) (uaExtent d).includeFace))))

def movingTargetToBase : FamilyMap (movingTarget B).family.projection (movingBase B).family.projection
    (movingExtent d).includeFace :=
  (movingBase B).family.realizedMap (movingExtent d).includeFace (congrArg Fibrant.family (target_square B))

def movingTargetToBaseLift : (movingTargetToBase B).Lift :=
  (movingBase B).family.realizedLift (movingExtent d).includeFace (congrArg Fibrant.family (target_square B))

theorem movingTargetToBase_preserves :
    (movingTargetToBase B).Preserves (movingTarget B).kan (movingBase B).kan :=
  (movingBase B).realized_preserves (movingExtent d).includeFace (target_square B).symm

private def evalTerm {e : Nat} (member : (movingPart A B).family.total.At e) : (targetPart B).family.total.At e :=
  (homotopy A B path).atPosition ((movingPartProjection A B).value.apply member) ((position d).apply member.1)

private theorem evalTerm_parameter {e : Nat} (member : (movingPart A B).family.total.At e) :
    (evalTerm A B path member).1 = (parameterDrop d).apply member.1 :=
  ((homotopy A B path).atPosition_parameter ((movingPartProjection A B).value.apply member) _).trans
    ((movingPartProjection A B).over member)

private theorem evalTerm_natural {e f : Nat} (member : (movingPart A B).family.total.At e) (sub : CubeSub e f) :
    (targetPart B).family.total.restrict (evalTerm A B path member) sub =
      evalTerm A B path ((movingPart A B).family.total.restrict member sub) := by
  let next := (movingPart A B).family.total.restrict member sub
  exact ((homotopy A B path).atPosition_natural ((movingPartProjection A B).value.apply member) _ sub).trans
    ((congrArg (fun item => (homotopy A B path).atPosition item ((representable 1).restrict ((position d).apply member.1) sub))
      ((movingPartProjection A B).value.natural member sub)).trans
        (congrArg ((homotopy A B path).atPosition ((movingPartProjection A B).value.apply next))
          ((position d).natural member.1 sub)))

private def liftedEval {e : Nat} (member : (movingPart A B).family.total.At e) : (movingTarget B).family.total.At e :=
  (movingTargetLift B).lift member.1 (evalTerm A B path member) (evalTerm_parameter A B path member)

theorem eval_projects {e : Nat} (member : (movingPart A B).family.total.At e) :
    (movingTargetProjection B).value.apply (liftedEval A B path member) = evalTerm A B path member :=
  (movingTargetLift B).lift_value member.1 (evalTerm A B path member) (evalTerm_parameter A B path member)

def evaluation : Map (movingPart A B).family.total (movingTarget B).family.total where
  apply := liftedEval A B path
  natural member sub := by
    apply (movingTargetLift B).ext
    · rfl
    · exact ((movingTargetProjection B).value.natural (liftedEval A B path member) sub).symm.trans
        ((congrArg (fun item => (targetPart B).family.total.restrict item sub) (eval_projects A B path member)).trans
          ((evalTerm_natural A B path member sub).trans
            (eval_projects A B path ((movingPart A B).family.total.restrict member sub)).symm))

def movingForward : Map (movingPart A B).family.total (movingBase B).family.total :=
  (evaluation A B path).thenMap (movingTargetToBase B).value

theorem movingForward_over {e : Nat} (member : (movingPart A B).family.total.At e) :
    ((movingForward A B path).apply member).1 = member.1.val :=
  (movingTargetToBase B).over (liftedEval A B path member)

def movingInput : DisplayedGlueInput.{u} (representable ((d+1)+1)) where
  face := (movingExtent d).asFace
  base := movingBase B
  part := movingPart A B
  forward := movingForward A B path
  over := movingForward_over A B path
  test := (movingExtent d).faceTest (fun sub => @instDecidableOr _ _
    (Extent.newestDecidable false (exteriorMap sub)) (Extent.newestDecidable true (exteriorMap sub)))
  presented := (movingExtent d).original_presentation
    (Cofibrations.original.pull (Cofibrations.original.union (Extent.newest_allowed d false)
      (Extent.newest_allowed d true)) CubeSub.weaken)

section ClosedFaces

private def originalTest (sub : CubeSub (d+1) e) : Decidable ((uaExtent d).holds sub) :=
  @instDecidableOr _ _ (Extent.newestDecidable false sub) (Extent.newestDecidable true sub)

private theorem originalAllowed : Cofibrations.original.allows (uaExtent d) :=
  Cofibrations.original.union (Extent.newest_allowed d false) (Extent.newest_allowed d true)

def closedPart (side : Bool) : Fibrant.{0,u} (uaContext d) :=
  if side then path.value.reindex (uaExtent d).includeFace else uaPart A B

def closedForward (side : Bool) : Map (closedPart A B path side).family.total (uaBase B).family.total := by
  cases side
  · exact uaPatchedForward A B (leftMap A B path)
  · exact (JoinLine.equivalence A B path).restrictedForward (uaExtent d).asFace

theorem closedForward_over (side : Bool) {e : Nat} (value : (closedPart A B path side).family.total.At e) :
    ((closedForward A B path side).apply value).1 = value.1.val := by
  cases side
  · exact uaPatchedForward_over A B (leftMap A B path) value
  · exact (JoinLine.equivalence A B path).restrictedForward_over (uaExtent d).asFace value

def closedInput (side : Bool) : DisplayedGlueInput.{u} (representable (d+1)) where
  face := (uaExtent d).asFace
  base := uaBase B
  part := closedPart A B path side
  forward := closedForward A B path side
  over := closedForward_over A B path side
  test := uaTest d
  presented := (uaExtent d).original_presentation originalAllowed

def closedExtension (side : Bool) :
    Data.FibreExtension (data := (closedInput A B path side).glueData) (cof := Cofibrations.original) := by
  cases side
  · exact uaPatchedExtension A B (leftMap A B path) (pathToEquivalence A B path).fibreExtension
  · exact (JoinLine.equivalence A B path).restrictedExtension (uaExtent d).asFace

def closedCode (side : Bool) : RussellCode.{u} (d+1) :=
  (closedInput A B path side).normalizedGlueCode (closedExtension A B path side)

theorem closedCode_zero :
    closedCode A B path false =
      (uaPathOfEquivalence A B (leftMap A B path) (pathToEquivalence A B path).fibreExtension).value := rfl

theorem closedCode_one :
    closedCode A B path true = StrictJoinSquare.directBottomCode A B path := by
  rfl

private theorem closedPart_eq (side : Bool) : uaPart A B = closedPart A B path side := by
  cases side
  · rfl
  · exact (part_eq A B path).symm

private theorem movingPart_end (side : Bool) :
    (movingPart A B).reindex ((uaExtent d).endMap side) = closedPart A B path side :=
  ((uaPart A B).reindex_compose (parameterDrop d) ((uaExtent d).endMap side)).trans
    ((congrArg (uaPart A B).reindex (parameterDrop_end side)).trans
      ((uaPart A B).reindex_identity.trans (closedPart_eq A B path side)))

def closedPartMap (side : Bool) :
    FamilyMap (closedPart A B path side).family.projection (movingPart A B).family.projection ((uaExtent d).endMap side) :=
  (movingPart A B).family.realizedMap ((uaExtent d).endMap side) (congrArg Fibrant.family (movingPart_end A B path side))

theorem closedPartMap_preserves (side : Bool) :
    (closedPartMap A B path side).Preserves (closedPart A B path side).kan (movingPart A B).kan :=
  (movingPart A B).realized_preserves ((uaExtent d).endMap side) (movingPart_end A B path side).symm

def closedPartLift (side : Bool) : (closedPartMap A B path side).Lift :=
  (movingPart A B).family.realizedLift ((uaExtent d).endMap side) (congrArg Fibrant.family (movingPart_end A B path side))

private theorem closedBase_end (side : Bool) :
    (movingBase B).reindex (cubeMap (CubeSub.close side)) = uaBase B := by
  have drop : (cubeMap (CubeSub.close side : CubeSub ((d+1)+1) (d+1))).thenMap (uaExterior (d+1)) =
      Map.identityMap (representable (d+1)) :=
    (cubeMap_compose CubeSub.weaken (CubeSub.close side)).symm.trans
      ((congrArg cubeMap (weaken_close (d+1) side)).trans (cubeMap_identity (d+1)))
  exact ((uaBase B).reindex_compose (uaExterior (d+1)) (cubeMap (CubeSub.close side))).trans
    ((congrArg (uaBase B).reindex drop).trans (uaBase B).reindex_identity)

def closedBaseMap (side : Bool) :
    FamilyMap (uaBase B).family.projection (movingBase B).family.projection (cubeMap (CubeSub.close side)) :=
  (movingBase B).family.realizedMap (cubeMap (CubeSub.close side)) (congrArg Fibrant.family (closedBase_end B side))

theorem closedBaseMap_preserves (side : Bool) :
    (closedBaseMap B side).Preserves (uaBase B).kan (movingBase B).kan :=
  (movingBase B).realized_preserves (cubeMap (CubeSub.close side)) (closedBase_end B side).symm

def closedBaseLift (side : Bool) : (closedBaseMap B side).Lift :=
  (movingBase B).family.realizedLift (cubeMap (CubeSub.close side)) (congrArg Fibrant.family (closedBase_end B side))

private theorem cylinder_reflects (side : Bool) {e : Nat} (site : (representable (d+1)).At e) :
    (uaExtent d).asFace.holds site ↔ (movingExtent d).asFace.holds ((cubeMap (CubeSub.close side)).apply site) := by
  induction site using Quot.ind with
  | mk actual =>
    change (uaExtent d).holds actual ↔ (uaExtent d).holds (exteriorMap ((CubeSub.close side).thenDo actual))
    rw [exteriorMap_close]

private def closedPartComparison (side : Bool) :
    FamilyMap (closedInput A B path side).glueData.partOver (movingInput A B path).glueData.partOver
      (cubeMap (CubeSub.close side)) where
  value := (closedPartMap A B path side).value
  over member := congrArg Subtype.val ((closedPartMap A B path side).over member)

private def closedSite (side : Bool) {e : Nat} (site : (representable (d+1)).At e)
    (member : (movingPart A B).family.total.At e)
    (named : member.1.val = (cubeMap (CubeSub.close side)).apply site) : (uaContext d).At e :=
  ⟨site, (cylinder_reflects side site).mpr (named ▸ member.1.property)⟩

private theorem closedNamed (side : Bool) {e : Nat} (site : (representable (d+1)).At e)
    (member : (movingPart A B).family.total.At e)
    (named : member.1.val = (cubeMap (CubeSub.close side)).apply site) :
    member.1 = ((uaExtent d).endMap side).apply (closedSite A B side site member named) :=
  Subtype.ext named

def closedPartComparisonLift (side : Bool) : (closedPartComparison A B path side).Lift where
  lift site member named :=
    (closedPartLift A B path side).lift (closedSite A B side site member named) member
      (closedNamed A B side site member named)
  lift_parameter site member named := congrArg Subtype.val ((closedPartLift A B path side).lift_parameter
    (closedSite A B side site member named) member (closedNamed A B side site member named))
  lift_value site member named := (closedPartLift A B path side).lift_value
    (closedSite A B side site member named) member (closedNamed A B side site member named)
  ext sites values := (closedPartLift A B path side).ext (Subtype.ext sites) values

abbrev projectMovingBase := (uaBase B).family.reindexFamilyMap (uaExterior (d+1))

private theorem target_base_projection {e : Nat} (member : (movingTarget B).family.total.At e) :
    (projectMovingBase B).value.apply ((movingTargetToBase B).value.apply member) =
      (targetPartToBase B).value.apply ((movingTargetProjection B).value.apply member) := by
  let targetMap := movingTargetToBase B
  let old := (movingTargetProjection B).value.apply member
  let current := targetMap.value.apply member
  have factor : (uaExterior (d+1)).apply member.1.val = ((parameterDrop d).apply member.1).val :=
    (congrArg (fun map => map.apply member.1) ((uaExtent d).include_restrictMap CubeSub.weaken)).symm
  refine Sigma.ext ?_ ?_
  · exact (congrArg (uaExterior (d+1)).apply (targetMap.over member)).trans
      (factor.trans ((targetPartToBase B).over old).symm)
  · exact ((movingBase B).family.realizedMap_value (movingExtent d).includeFace
      (congrArg Fibrant.family (target_square B)) member).trans
      ((uaBase B).family.realizedMap_value (uaExtent d).includeFace
        (congrArg Fibrant.family (B.reindex_compose (uaExterior d) (uaExtent d).includeFace)) old).symm

private theorem closed_base_projects (side : Bool) {e : Nat} (member : (uaBase B).family.total.At e) :
    (projectMovingBase B).value.apply ((closedBaseMap B side).value.apply member) = member := by
  have drop : (cubeMap (CubeSub.close side : CubeSub ((d+1)+1) (d+1))).thenMap (uaExterior (d+1)) =
      Map.identityMap (representable (d+1)) :=
    (cubeMap_compose CubeSub.weaken (CubeSub.close side)).symm.trans
      ((congrArg cubeMap (weaken_close (d+1) side)).trans (cubeMap_identity (d+1)))
  refine Sigma.ext ?_ ?_
  · exact (congrArg (uaExterior (d+1)).apply ((closedBaseMap B side).over member)).trans
      (congrArg (fun map => map.apply member.1) drop)
  · exact (movingBase B).family.realizedMap_value (cubeMap (CubeSub.close side))
      (congrArg Fibrant.family (closedBase_end B side)) member

private theorem closed_part_parameter (side : Bool) {e : Nat} (member : (closedPart A B path side).family.total.At e) :
    ((movingPartProjection A B).value.apply ((closedPartMap A B path side).value.apply member)).1 = member.1 :=
  (congrArg (parameterDrop d).apply ((closedPartMap A B path side).over member)).trans
    (congrArg (fun map => map.apply member.1) (parameterDrop_end side))

private theorem closed_start_projects {e : Nat} (member : (uaPart A B).family.total.At e) :
    (movingPartProjection A B).value.apply ((closedPartMap A B path false).value.apply member) = member :=
  Sigma.ext (closed_part_parameter A B path false member)
    ((movingPart A B).family.realizedMap_value ((uaExtent d).endMap false)
      (congrArg Fibrant.family (movingPart_end A B path false)) member)

private theorem closed_finish_projects {e : Nat}
    (member : (path.value.reindex (uaExtent d).includeFace).family.total.At e) :
    (toConnectedPart A B path).value.apply
      ((movingPartProjection A B).value.apply ((closedPartMap A B path true).value.apply member)) = member := by
  let before := (movingPartProjection A B).value.apply ((closedPartMap A B path true).value.apply member)
  exact Sigma.ext (((toConnectedPart A B path).over before).trans (closed_part_parameter A B path true member))
    ((toConnectedPart_members A B path before).trans
      ((movingPart A B).family.realizedMap_value ((uaExtent d).endMap true)
        (congrArg Fibrant.family (movingPart_end A B path true)) member))

private theorem end_positions (side : Bool) {e : Nat} (member : (closedPart A B path side).family.total.At e) :
    (position d).apply ((closedPartMap A B path side).value.apply member).1 =
      RelativeMapHomotopy.endpointPosition e side :=
  (congrArg (position d).apply ((closedPartMap A B path side).over member)).trans (position_at_end side member.1)

set_option maxHeartbeats 1000000 in
theorem forward_on_end (side : Bool) {e : Nat} (member : (closedPart A B path side).family.total.At e) :
    (closedBaseMap B side).value.apply ((closedForward A B path side).apply member) =
      (movingForward A B path).apply ((closedPartMap A B path side).value.apply member) := by
  let source := (closedPartMap A B path side).value.apply member
  let base := (closedForward A B path side).apply member
  let current := (evaluation A B path).apply source
  let prior := (movingPartProjection A B).value.apply source
  have positionAt : evalTerm A B path source = ((homotopy A B path).atEnd side).value.apply prior :=
    (congrArg ((homotopy A B path).atPosition prior) (end_positions A B path side member)).trans
      ((homotopy A B path).atPosition_endpoint prior side)
  have oldName : ((closedBaseMap B side).value.apply base).1 = source.1.val :=
    ((closedBaseMap B side).over base).trans
      ((congrArg (cubeMap (CubeSub.close side)).apply (closedForward_over A B path side member)).trans
        (congrArg Subtype.val ((closedPartMap A B path side).over member)).symm)
  have latest : (projectMovingBase B).value.apply ((movingForward A B path).apply source) =
      (targetPartToBase B).value.apply (((homotopy A B path).atEnd side).value.apply prior) :=
    (target_base_projection B current).trans
      (congrArg (targetPartToBase B).value.apply ((eval_projects A B path source).trans positionAt))
  apply ((uaBase B).family.reindexLift (uaExterior (d+1))).ext
  · exact oldName.trans (movingForward_over A B path source).symm
  · refine (closed_base_projects B side base).trans (Eq.symm ?_)
    refine latest.trans ?_
    cases side
    · exact (start_eq A B path prior).trans
        (congrArg (uaPatchedForward A B (leftMap A B path)).apply (closed_start_projects A B path member))
    · exact (finish_eq A B path prior).trans
        (congrArg ((JoinLine.equivalence A B path).restrictedForward (uaExtent d).asFace).apply
          (closed_finish_projects A B path member))

/-- The real endpoint and moving Glue data form exact pullbacks of both
    the base and the partial source. The forward maps commute exactly. -/
def endpointComparison (side : Bool) :
    Data.GlueComparison (closedInput A B path side).glueData (movingInput A B path).glueData (cubeMap (CubeSub.close side)) where
  face := cylinder_reflects side
  base := closedBaseMap B side
  part := closedPartComparison A B path side
  forward := forward_on_end A B path side

def endpointComparison_lift (side : Bool) : (endpointComparison A B path side).familyMap.Lift :=
  (endpointComparison A B path side).familyLift (closedBaseLift B side) (closedPartComparisonLift A B path side)


theorem closedPartMap_member (side : Bool) {e : Nat} (member : (closedPart A B path side).family.total.At e) :
    HEq ((closedPartMap A B path side).value.apply member).2 member.2 :=
  (movingPart A B).family.realizedMap_value ((uaExtent d).endMap side)
    (congrArg Fibrant.family (movingPart_end A B path side)) member


theorem endpointPart_preserves (side : Bool) :
    (endpointComparison A B path side).partAlongFace.Preserves
      (closedInput A B path side).part.kan (movingInput A B path).part.kan :=
  closedPartMap_preserves A B path side


end ClosedFaces


def movingCode (extension : Data.FibreExtension (data := (movingInput A B path).glueData)
    (cof := Cofibrations.original)) : RussellCode.{u} ((d+1)+1) :=
  (movingInput A B path).normalizedGlueCode extension

section VerticalFace

variable (extension : Data.FibreExtension (data := (movingInput A B path).glueData) (cof := Cofibrations.original))

private abbrev cut (side : Bool) := (CubeSub.close side : CubeSub (d+1) d).lift

private theorem vertical_active (side : Bool) {e : Nat} (sub : CubeSub (d+1) e) :
    (movingExtent d).holds ((cut side).thenDo sub) := by
  have active : (Extent.newest d side).holds (exteriorMap ((cut side).thenDo sub)) := by
    cases side <;> rfl
  cases side
  · exact Or.inl active
  · exact Or.inr active

private def verticalMap (side : Bool) : Map (representable (d+1)) (movingContext d) where
  apply parameter := ⟨(cubeMap (cut side)).apply parameter, by
    induction parameter using Quot.ind with
    | mk sub => exact vertical_active side sub⟩
  natural parameter sub := Subtype.ext ((cubeMap (cut side)).natural parameter sub)

private theorem vertical_drop (side : Bool) :
    (verticalMap side).thenMap (parameterDrop d) = (uaExterior d).thenMap (uaEndpointMap d side) := by
  have geometry : (cubeMap (cut side)).thenMap (uaExterior (d+1)) =
      (uaExterior d).thenMap (cubeMap (CubeSub.close side)) :=
    (cubeMap_compose CubeSub.weaken (cut side)).symm.trans
      ((congrArg cubeMap (weaken_lift (CubeSub.close side : CubeSub (d+1) d))).trans
        (cubeMap_compose (CubeSub.close side) CubeSub.weaken))
  apply Map.equal_of_apply_eq
  intro e parameter
  exact Subtype.ext (congrArg (fun map => map.apply parameter) geometry)

/-- The marked endpoint code stays constant through the entire moving
    Glue homotopy, for every admissible choice of the moving extension. -/
theorem movingCode_i (side : Bool) :
    russellUniverse.restrict (movingCode A B path extension) ((CubeSub.close side : CubeSub (d+1) d).lift) =
      (if side then B else A).reindex (uaExterior d) := by
  let glue := movingInput A B path
  let code := movingCode A B path extension
  let vertical := verticalMap (d := d) side
  have names : vertical.thenMap glue.includeFace = cubeMap (cut side) :=
    Map.equal_of_apply_eq (fun _ => rfl)
  exact (congrArg code.reindex names.symm).trans
    ((code.reindex_compose glue.includeFace vertical).symm.trans
      ((congrArg (fun type : Fibrant.{0,u} (movingContext d) => type.reindex vertical)
        (glue.normalizedGlueCode_reindex_face extension)).trans
        (((uaPart A B).reindex_compose (parameterDrop d) vertical).trans
          ((congrArg (uaPart A B).reindex (vertical_drop side)).trans
            (((uaPart A B).reindex_compose (uaEndpointMap d side) (uaExterior d)).symm.trans
              (congrArg (fun code : RussellCode.{u} d => code.reindex (uaExterior d)) (uaPart_endpoint A B side)))))))

end VerticalFace


section ActiveEndpoint

variable (extension : Data.FibreExtension (data := (movingInput A B path).glueData) (cof := Cofibrations.original))

private def closedChart {e : Nat} (sub : CubeSub (d+1) e) (active : (uaExtent d).holds sub) :
    Map (representable e) (uaContext d) where
  apply parameter := ⟨(cubeMap sub).apply parameter, by
    induction parameter using Quot.ind with
    | mk rest => exact (uaExtent d).stable active rest⟩
  natural name further := Subtype.ext ((cubeMap sub).natural name further)

/-- After either time face, the moving and separately constructed
    closed Glue codes agree literally on every active exterior cube. -/
theorem movingCode_end_active (side : Bool) {e : Nat} (sub : CubeSub (d+1) e)
    (visible : (uaExtent d).holds sub) :
    russellUniverse.restrict (russellUniverse.restrict (movingCode A B path extension) (CubeSub.close side)) sub =
      russellUniverse.restrict (closedCode A B path side) sub := by
  let chart := closedChart sub visible
  let endChart := (uaExtent d).endMap side
  let whole := chart.thenMap endChart
  let moving := movingInput A B path
  let closed := closedInput A B path side
  let startCode := movingCode A B path extension
  let endCode := closedCode A B path side
  have chartClosed : chart.thenMap closed.includeFace = cubeMap sub :=
    Map.equal_of_apply_eq (fun _ => rfl)
  have chartMoving : whole.thenMap moving.includeFace = (cubeMap sub).thenMap (cubeMap (CubeSub.close side)) :=
    Map.equal_of_apply_eq (fun _ => rfl)
  have first : russellUniverse.restrict (russellUniverse.restrict startCode (CubeSub.close side)) sub =
      (closedPart A B path side).reindex chart := by
    exact (startCode.reindex_compose (cubeMap (CubeSub.close side)) (cubeMap sub)).trans
      ((congrArg startCode.reindex chartMoving.symm).trans
        ((startCode.reindex_compose moving.includeFace whole).symm.trans
          ((congrArg (fun family : Fibrant.{0,u} (movingContext d) => family.reindex whole)
            (moving.normalizedGlueCode_reindex_face extension)).trans
            (((movingPart A B).reindex_compose endChart chart).symm.trans
              (congrArg (fun type : Fibrant.{0,u} (uaContext d) => type.reindex chart)
                (movingPart_end A B path side))))))
  have second : russellUniverse.restrict endCode sub = (closedPart A B path side).reindex chart :=
    (congrArg endCode.reindex chartClosed.symm).trans ((endCode.reindex_compose closed.includeFace chart).symm.trans
      (congrArg (fun family : Fibrant.{0,u} (uaContext d) => family.reindex chart)
        (closed.normalizedGlueCode_reindex_face (closedExtension A B path side))))
  exact first.trans second.symm

end ActiveEndpoint

end Russell.MovingUa

end NatCubical.Glue.Sections
