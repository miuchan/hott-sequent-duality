import CubicalRussellMovingGlue
import CubicalGlueExtensionPullback

namespace NatCubical.Glue.Sections

open BoundSides (CubeSub)

universe u

namespace Displayed

variable {old new : Presheaf.{0}} (type : Displayed.{0,u} old) (change : Map new old)

def toPullback :
    FamilyMap (type.reindex change).projection (type.projection.pullbackProjection change) (Map.identityMap new) where
  value := {
    apply := fun member => ⟨(member.1, (type.reindexFamilyMap change).value.apply member), rfl⟩
    natural := fun member sub => Subtype.ext (Prod.ext rfl ((type.reindexFamilyMap change).value.natural member sub))
  }
  over _ := rfl

def toPullbackLift : (type.toPullback change).Lift where
  lift parameter member named :=
    (type.reindexLift change).lift parameter member.val.2 (member.property.trans (congrArg change.apply named))
  lift_parameter _parameter member named :=
    (type.reindexLift change).lift_parameter _ _ (member.property.trans (congrArg change.apply named))
  lift_value _parameter member named := Subtype.ext (Prod.ext named.symm
    ((type.reindexLift change).lift_value _ _ (member.property.trans (congrArg change.apply named))))
  ext same names := (type.reindexLift change).ext same (congrArg (fun raw => raw.val.2) names)

end Displayed

namespace Russell.MovingUa

variable {d : Nat} (A B : RussellCode.{u} d)
variable (path : (pathOfCodes A B).Member (genericCube d))

private def startPartMap :
    FamilyMap (uaPart A B).family.projection (closedInput A B path false).glueData.partOver
      (uaExtent d).includeFace where
  value := Map.identityMap (uaPart A B).family.total
  over _ := rfl

private def startPartLift : (startPartMap A B path).Lift where
  lift _ member _ := member
  lift_parameter _ _ named := Subtype.ext named
  lift_value _ _ _ := rfl
  ext _ members := members

private def startComparison :
    Data.GlueComparison ((homotopy A B path).fibreData false) (closedInput A B path false).glueData
      (uaExtent d).includeFace where
  face parameter := ⟨fun _ => parameter.property, fun _ => True.intro⟩
  base := targetPartToBase B
  part := startPartMap A B path
  forward value := start_eq A B path value

def startExtension :
    Data.FibreExtension (data := (homotopy A B path).fibreData false) (cof := Cofibrations.original) :=
  (startComparison A B path).liftExtension (targetPartLift B) (startPartLift A B path) (closedExtension A B path false)

def movingRelativeMap :
    FamilyMap (movingPart A B).family.projection (movingTarget B).family.projection (Map.identityMap (movingContext d)) :=
  ⟨evaluation A B path, fun _ => rfl⟩

abbrev movingRelativeData := Data.fullFibreData (movingRelativeMap A B path)

private def displayedComparison :
    Data.GlueComparison (movingRelativeData A B path)
      (((homotopy A B path).alongPosition (parameterDrop d) (position d)).fibreData true)
      (Map.identityMap (movingContext d)) where
  face _ := Iff.rfl
  base := (targetPart B).family.toPullback (parameterDrop d)
  part := (uaPart A B).family.toPullback (parameterDrop d)
  forward member := by
    apply Subtype.ext
    apply Prod.ext
    · exact (restrict_weaken_close (movingContext d) member.1 true).symm
    · refine (eval_projects A B path member).trans ?_
      exact ((homotopy A B path).alongPosition_finish (parameterDrop d) (position d)
        (((uaPart A B).family.toPullback (parameterDrop d)).value.apply member)).symm

/-- A moving equivalence on the actual displayed interval family. The
    fibre extension is inherited from the relative homotopy construction
    through exact component presentations. -/
def movingRelativeExtension :
    Data.FibreExtension (data := movingRelativeData A B path) (cof := Cofibrations.original) :=
  (displayedComparison A B path).liftExtension ((targetPart B).family.toPullbackLift (parameterDrop d))
    ((uaPart A B).family.toPullbackLift (parameterDrop d))
    ((homotopy A B path).extensionAtPosition (parameterDrop d) (position d) (targetPart B).kan
      (startExtension A B path))

section AmbientExtension

set_option maxHeartbeats 1500000

private abbrev embed := movingTargetToBase B
private abbrev liftTarget := movingTargetToBaseLift B
private abbrev face := (movingExtent d).asFace

private def localize {e : Nat} (base : (movingBase B).family.total.At e) (active : (face (d := d)).holds base.1) :
    (movingTarget B).family.total.At e :=
  (liftTarget B).lift ⟨base.1, active⟩ base rfl

private theorem localize_parameter {e : Nat} (base : (movingBase B).family.total.At e)
    (active : (face (d := d)).holds base.1) :
    (localize B base active).1 = ⟨base.1, active⟩ :=
  (liftTarget B).lift_parameter ⟨base.1, active⟩ base rfl

private theorem localize_value {e : Nat} (base : (movingBase B).family.total.At e)
    (active : (face (d := d)).holds base.1) :
    (embed B).value.apply (localize B base active) = base :=
  (liftTarget B).lift_value ⟨base.1, active⟩ base rfl

private theorem localize_embed {e : Nat} (member : (movingTarget B).family.total.At e)
    (active : (face (d := d)).holds ((embed B).value.apply member).1) :
    localize B ((embed B).value.apply member) active = member := by
  apply (liftTarget B).ext
  · exact (localize_parameter B _ active).trans (Subtype.ext ((embed B).over member))
  · exact localize_value B _ active

private theorem localize_eq {e : Nat} {first next : (movingBase B).family.total.At e}
    (same : first = next) (before : (face (d := d)).holds first.1) (after : (face (d := d)).holds next.1) :
    localize B first before = localize B next after := by
  subst next
  rfl

private theorem localize_natural {e f : Nat} (member : (movingBase B).family.total.At e)
    (active : (face (d := d)).holds member.1) (sub : CubeSub e f)
    (after : (face (d := d)).holds ((movingBase B).family.total.restrict member sub).1) :
    (movingTarget B).family.total.restrict (localize B member active) sub =
      localize B ((movingBase B).family.total.restrict member sub) after := by
  apply (liftTarget B).ext
  · exact (congrArg (fun site => (movingContext d).restrict site sub) (localize_parameter B member active)).trans
      (localize_parameter B _ after).symm
  · exact ((embed B).value.natural (localize B member active) sub).symm.trans
      ((congrArg (fun point => (movingBase B).family.total.restrict point sub) (localize_value B member active)).trans
        (localize_value B _ after).symm)

variable {e : Nat} {base : (movingBase B).family.total.At e}
variable {extent : Extent e}
variable (boundary : Data.FibreBoundary (data := (movingInput A B path).glueData) base extent)
variable (active : (face (d := d)).holds base.1)

include active in
private theorem pathActive {f : Nat} (sub : CubeSub e f) (visible : extent.holds sub) :
    (face (d := d)).holds (boundary.path.value sub visible).1 := by
  have named : (boundary.path.value sub visible).1 = (representable ((d+1)+1)).restrict base.1 (sub.thenDo CubeSub.weaken) :=
    boundary.pathAt sub visible
  exact named.symm ▸ (face (d := d)).stable active (sub.thenDo CubeSub.weaken)

private def localWall : Wall (movingTarget B).family.total extent where
  value sub visible := localize B (boundary.path.value sub visible) (pathActive A B path boundary active sub visible)
  natural sub next visible after := by
    let before := pathActive A B path boundary active sub visible
    let thenActive := (face (d := d)).stable before next.lift
    let resultActive := pathActive A B path boundary active (sub.thenDo next) after
    exact (localize_natural B (boundary.path.value sub visible) before next.lift thenActive).trans
      (localize_eq B (boundary.path.natural sub next visible after) thenActive resultActive)
  congruent same visible after := by
    rename_i f first next
    exact localize_eq B (boundary.path.congruent same visible after)
      (pathActive A B path boundary active first visible) (pathActive A B path boundary active next after)

private def localBoundary :
    Data.FibreBoundary (data := movingRelativeData A B path) (localize B base active) extent where
  piece := boundary.piece
  path := localWall A B path boundary active
  pathAt sub visible := by
    let source := boundary.path.value sub visible
    refine Subtype.ext ?_
    exact (congrArg Subtype.val (localize_parameter B source (pathActive A B path boundary active sub visible))).trans
      ((boundary.pathAt sub visible).trans (congrArg (fun name => (representable ((d+1)+1)).restrict name
        (sub.thenDo CubeSub.weaken)) (congrArg Subtype.val (localize_parameter B base active).symm)))
  lower sub visible := by
    let value := boundary.path.value sub visible
    let before := pathActive A B path boundary active sub visible
    let after := (face (d := d)).stable before (CubeSub.close false)
    let moved := (face (d := d)).stable active sub
    exact (localize_natural B value before (CubeSub.close false) after).trans
      ((localize_eq B (boundary.lower sub visible) after moved).trans
        (localize_natural B base active sub moved).symm)
  upper sub visible := by
    let value := boundary.path.value sub visible
    let before := pathActive A B path boundary active sub visible
    let after := (face (d := d)).stable before (CubeSub.close true)
    let chosen := (evaluation A B path).apply (boundary.piece.value sub visible)
    have ready : (face (d := d)).holds ((embed B).value.apply chosen).1 := by
      have same : chosen.1.val = ((embed B).value.apply chosen).1 := ((embed B).over chosen).symm
      exact same ▸ chosen.1.property
    exact (localize_natural B value before (CubeSub.close true) after).trans
      ((localize_eq B (boundary.upper sub visible) after ready).trans (localize_embed B chosen ready))

private theorem localBoundary_pull {f : Nat} (sub : CubeSub e f)
    (after : (face (d := d)).holds ((movingBase B).family.total.restrict base sub).1) :
    HEq ((localBoundary A B path boundary active).pull sub)
      (localBoundary A B path (boundary.pull sub) after) := by
  apply Data.FibreBoundary.heq_fields (localize_natural B base active sub after) rfl
  · intros
    rfl
  · intros
    rfl

variable (allowed : Cofibrations.original.allows extent)

private abbrev localChoice :=
  (movingRelativeExtension A B path).extend (localize B base active) extent True.intro allowed
    (localBoundary A B path boundary active)

private def ambientPoint : Data.FibrePoint (data := (movingInput A B path).glueData) base where
  piece := (localChoice A B path boundary active allowed).piece
  path := (embed B).value.apply (localChoice A B path boundary active allowed).path
  pathAt := by
    let point := localChoice A B path boundary active allowed
    exact ((embed B).over point.path).trans
      ((congrArg Subtype.val point.pathAt).trans
        ((congrArg (fun site => (representable ((d+1)+1)).restrict site CubeSub.weaken)
          (congrArg Subtype.val (localize_parameter B base active)))))
  lower := by
    let point := localChoice A B path boundary active allowed
    exact ((embed B).value.natural point.path (CubeSub.close false)).trans
      ((congrArg (embed B).value.apply point.lower).trans (localize_value B base active))
  upper := by
    let point := localChoice A B path boundary active allowed
    exact ((embed B).value.natural point.path (CubeSub.close true)).trans
      (congrArg (embed B).value.apply point.upper)

/-- Move the extension on the full side context to actual ambient Glue
    data. An active base names that side, so all requested path cubes
    lift uniquely there before the selected extension is applied. -/
def movingExtension :
    Data.FibreExtension (data := (movingInput A B path).glueData) (cof := Cofibrations.original) where
  extend _ _ active allowed boundary := ambientPoint A B path boundary active allowed
  pieceBoundary _ _ active allowed boundary sub visible :=
    (movingRelativeExtension A B path).pieceBoundary _ _ True.intro allowed
      (localBoundary A B path boundary active) sub visible
  pathBoundary _ _ active allowed boundary sub visible := by
    let point := localChoice A B path boundary active allowed
    exact ((embed B).value.natural point.path sub.lift).trans
      ((congrArg (embed B).value.apply ((movingRelativeExtension A B path).pathBoundary _ _ True.intro allowed
        (localBoundary A B path boundary active) sub visible)).trans
          (localize_value B (boundary.path.value sub visible) (pathActive A B path boundary active sub visible)))
  pieceNatural base extent active allowed boundary sub after := by
    let ext := movingRelativeExtension A B path
    let moved := Cofibrations.original.pull allowed sub
    exact (ext.pieceNatural (localize B base active) extent True.intro allowed
      (localBoundary A B path boundary active) sub True.intro).trans
        (ext.piece_congr (localize_natural B base active sub after) rfl
          (localBoundary_pull A B path boundary active sub after) True.intro True.intro moved moved)
  pathNatural base extent active allowed boundary sub after := by
    let ext := movingRelativeExtension A B path
    let moved := Cofibrations.original.pull allowed sub
    let point := localChoice A B path boundary active allowed
    exact ((embed B).value.natural point.path sub.lift).trans
      (congrArg (embed B).value.apply
        ((ext.pathNatural (localize B base active) extent True.intro allowed
          (localBoundary A B path boundary active) sub True.intro).trans
            (ext.path_congr (localize_natural B base active sub after) rfl
              (localBoundary_pull A B path boundary active sub after) True.intro True.intro moved moved)))

end AmbientExtension


end Russell.MovingUa

end NatCubical.Glue.Sections
