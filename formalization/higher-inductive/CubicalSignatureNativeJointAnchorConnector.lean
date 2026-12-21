import CubicalSignatureNativeJointMappingPathFactorization

namespace NatCubical.Glue.Sections.SignatureNativeJointAnchorConnector

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeJointMappingPathFactorization
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths endpoint relativeLower relativeLowerUniform applyPaths)
open BrownMappingPathFibration (RelativeEnds relativeEnds relativeEndsMap relativeEndsKan)
open BrownDenominators (UniformFillers)

set_option backward.isDefEq.respectTransparency false

universe u

noncomputable section

variable {E Q L R A B : Context.{u}} {over : Map E Q}
  {leftOver : Map L A} {rightOver : Map R B} {leftBase : Map Q A} {rightBase : Map Q B}
  (left : FamilyMap over leftOver leftBase) (right : FamilyMap over rightOver rightBase)

abbrev firstPath : FamilyMap ((forget right).thenMap (matchLeft left)) (matchLeft left)
    (Map.identityMap _) :=
  ⟨forget right, fun _ => rfl⟩

/-- A path in the original apex out of the forgotten point, keeping
    both coordinates of the left matching request fixed. -/
abbrev Reach := Apex (firstPath left right)
abbrev reachProjection := forget (firstPath left right)

abbrev oldPoint := (refinedRight (firstPath left right)).value

private abbrev index := ((reachProjection left right).thenMap (forget right)).thenMap over
private abbrev base := (index left right).thenMap rightBase
private abbrev upper := (reachProjection left right).thenMap (refinedRight right).value
private abbrev h := (relativeLower (matchLeft left)).pullbackForget (lowerRequest (firstPath left right))
private abbrev lowPath := (h left right).thenMap (applyPaths right.value)

abbrev stored : Map (Apex right) (paths R) :=
  (relativeLower rightOver).pullbackForget (lowerRequest right)

private abbrev initial := (reachProjection left right).thenMap (stored right)

private theorem fixed_index {d : Nat} (point : (Reach left right).At d) :
    over.apply ((oldPoint left right).apply point) = (index left right).apply point :=
  congrArg (fun p => p.val.2) ((refinedRight (firstPath left right)).over point)

theorem fixed_left {d : Nat} (point : (Reach left right).At d) :
    left.value.apply ((oldPoint left right).apply point) =
      left.value.apply (point.val.1.val.1) :=
  congrArg (fun p => p.val.1) ((refinedRight (firstPath left right)).over point)

private theorem low_over {d : Nat} (point : (Reach left right).At d) :
    rightOver.apply ((lowPath left right).apply point) =
      B.restrict ((base left right).apply point) CubeSub.weaken :=
  (right.over ((h left right).apply point)).trans
    ((congrArg rightBase.apply (congrArg (fun p => p.val.2)
      (congrArg (fun p => p.val.2) point.property))).trans
      (rightBase.natural ((index left right).apply point) CubeSub.weaken).symm)

private theorem upper_over {d : Nat} (point : (Reach left right).At d) :
    rightOver.apply ((upper left right).apply point) = (base left right).apply point :=
  (refinedRight right).over point.val.1

private theorem named_end {d : Nat} (q : B.At d) (side : Bool) :
    B.restrict (B.restrict (B.restrict q CubeSub.weaken) CubeSub.weaken.lift)
      (CubeSub.close side) = B.restrict q CubeSub.weaken :=
  (Box.end_restrict (B.restrict q CubeSub.weaken) CubeSub.weaken side).symm.trans
    (congrArg (fun p => B.restrict p CubeSub.weaken) (restrict_weaken_close B q side))

/-- Prescribe a square of right paths whose lower edge follows the
    original apex motion and whose upper edge is the fixed right image. -/
def request : Map (Reach left right) (paths (relativeEnds rightOver)) where
  apply point := {
    named := B.restrict (B.restrict ((base left right).apply point) CubeSub.weaken) CubeSub.weaken.lift
    point side := if side then R.restrict ((upper left right).apply point) CubeSub.weaken else (lowPath left right).apply point
    atEnd side := by
      cases side
      · exact (low_over left right point).trans (named_end ((base left right).apply point) false).symm
      · exact ((rightOver.natural ((upper left right).apply point) CubeSub.weaken).symm.trans
          (congrArg (fun q => B.restrict q CubeSub.weaken) (upper_over left right point))).trans
          (named_end ((base left right).apply point) true).symm }
  natural point sub := RelativeEnds.ext rightOver
    (by
      change B.restrict (B.restrict (B.restrict ((base left right).apply point) CubeSub.weaken) CubeSub.weaken.lift)
        sub.lift.lift = B.restrict (B.restrict ((base left right).apply ((Reach left right).restrict point sub)) CubeSub.weaken)
          CubeSub.weaken.lift
      rw [B.compose, CubeSub.lift_compose, weaken_lift, ← CubeSub.lift_compose, ← B.compose]
      exact (congrArg (fun p => B.restrict p CubeSub.weaken.lift)
        (restrict_weaken_lift B ((base left right).apply point) sub)).trans
        (congrArg (fun p => B.restrict (B.restrict p CubeSub.weaken) CubeSub.weaken.lift) ((base left right).natural point sub)))
    (funext fun side => by
      cases side
      · exact (lowPath left right).natural point sub
      · exact (restrict_weaken_lift R ((upper left right).apply point) sub).trans
          (congrArg (fun p => R.restrict p CubeSub.weaken) ((upper left right).natural point sub)))

private theorem initial_over {d : Nat} (point : (Reach left right).At d) :
    (relativeEndsMap rightOver).apply ((initial left right).apply point) =
      (relativeEnds rightOver).restrict ((request left right).apply point) (CubeSub.close false) := by
  apply RelativeEnds.ext rightOver
  · exact (congrArg (fun p => p.val.2) point.val.1.property).trans (by
      change B.restrict ((base left right).apply point) CubeSub.weaken =
        B.restrict (B.restrict (B.restrict ((base left right).apply point) CubeSub.weaken) CubeSub.weaken.lift)
          (CubeSub.close false).lift
      rw [B.compose, CubeSub.lift_compose, weaken_close, cube_lift_identity, B.identity])
  · funext side
    cases side
    · have h_lower : E.restrict ((h left right).apply point) (CubeSub.close false) = point.val.1.val.1 :=
        congrArg (fun p => p.val.1) point.property
      exact (congrArg (fun p => p.val.1) point.val.1.property).trans
        ((congrArg right.value.apply h_lower.symm).trans
          (right.value.natural ((h left right).apply point) (CubeSub.close false)).symm)
    · exact (restrict_weaken_close R ((upper left right).apply point) false).symm

def squareStart : Map (Reach left right)
    ((endpoint (relativeEnds rightOver) false).pullback (relativeEndsMap rightOver)) where
  apply point := ⟨((initial left right).apply point, (request left right).apply point), (initial_over left right point).symm⟩
  natural point sub := Subtype.ext (Prod.ext ((initial left right).natural point sub) ((request left right).natural point sub))

/-- The second mapping path extends the stored right path over the
    actual motion of the old left-matching apex. -/
abbrev Connector := (relativeLower (relativeEndsMap rightOver)).pullback (squareStart left right)
abbrev toReach := (relativeLower (relativeEndsMap rightOver)).pullbackProjection (squareStart left right)
abbrev toNormalized := (toReach left right).thenMap (reachProjection left right)

abbrev toOriginal := (toReach left right).thenMap (oldPoint left right)

def toNormalized_uniform (leftUniform : UniformFillers (over := matchLeft left) Cofibrations.original)
    (kan : Kan Cofibrations.original rightOver) :
    UniformFillers (over := toNormalized left right) Cofibrations.original :=
  ((relativeLowerUniform (relativeEndsMap rightOver) (relativeEndsKan rightOver kan)).pullback
    (squareStart left right)).compose (forgetUniform (firstPath left right) leftUniform.kan)

abbrev squareTrack :=
  (relativeLower (relativeEndsMap rightOver)).pullbackForget (squareStart left right)

abbrev finalPath := (squareTrack left right).thenMap (endpoint (paths R) true)

private theorem final_request {d : Nat} (point : (Connector left right).At d) :
    (relativeEndsMap rightOver).apply ((finalPath left right).apply point) =
      (relativeEnds rightOver).restrict ((request left right).apply point.val.1) (CubeSub.close true) :=
  ((relativeEndsMap rightOver).natural point.val.2 (CubeSub.close true)).symm.trans
    (congrArg (fun ends => (relativeEnds rightOver).restrict ends (CubeSub.close true))
      (congrArg (fun p => p.val.2) point.property))

/-- Its final right path compares the two new right composites over
    precisely the earlier parameter of the normalized apex. -/
def compareRight : RelativeMapHomotopy ((toNormalized left right).thenMap ((forget right).thenMap (over.thenMap rightBase))) rightOver where
  line := (finalPath left right).apply
  natural := (finalPath left right).natural
  lineAt point := (congrArg RelativeEnds.named (final_request left right point)).trans (by
    change B.restrict (B.restrict (B.restrict ((base left right).apply point.val.1) CubeSub.weaken) CubeSub.weaken.lift)
      (CubeSub.close true).lift = B.restrict ((base left right).apply point.val.1) CubeSub.weaken
    rw [B.compose, CubeSub.lift_compose, weaken_close, cube_lift_identity, B.identity])

theorem compare_lower : ((compareRight left right).atEnd false).value = (toOriginal left right).thenMap right.value :=
  Map.equal_of_apply_eq fun point =>
    (congrArg (fun pair => pair.point false) (final_request left right point)).trans
      (right.value.natural ((h left right).apply point.val.1) (CubeSub.close true))

theorem compare_upper :
    ((compareRight left right).atEnd true).value = (toNormalized left right).thenMap (refinedRight right).value :=
  Map.equal_of_apply_eq fun point =>
    (congrArg (fun pair => pair.point true) (final_request left right point)).trans
      (restrict_weaken_close R ((upper left right).apply point.val.1) true)


theorem compareLeft :
    (toOriginal left right).thenMap left.value =
      (toNormalized left right).thenMap ((forget right).thenMap left.value) :=
  Map.equal_of_apply_eq fun point => fixed_left left right point.val.1

section Names

variable {N : Context.{u}} (name : Map N E)
private abbrev seeded := name.thenMap (graph right)

variable (norm : RelativeMapHomotopy ((seeded right name).thenMap (joint left right)) (joint left right))
  (starts : (norm.atEnd false).value = seeded right name)

abbrev raised := (norm.atEnd true).value
private abbrev forgotten := (raised left right name norm).thenMap (forget right)
private abbrev leftIndex := leftBase.pullbackForget leftOver

private theorem new_left {d : Nat} (point : N.At d) :
    (matchLeft left).apply ((forgotten left right name norm).apply point) =
      (matchLeft left).apply (name.apply point) :=
  congrArg (fun q => q.val.2) ((norm.atEnd true).over point)

private theorem line_left {d : Nat} (point : N.At d) :
    (matchLeft left).apply ((forget right).apply (norm.line point)) =
      (LeftMatch (leftBase := leftBase) (leftOver := leftOver)).restrict
        ((matchLeft left).apply (name.apply point)) CubeSub.weaken :=
  congrArg (fun q => q.val.2) (norm.lineAt point)

private theorem line_right {d : Nat} (point : N.At d) :
    (refinedRight right).value.apply (norm.line point) =
      R.restrict (right.value.apply (name.apply point)) CubeSub.weaken :=
  (congrArg (fun q => q.val.1.val.1) (norm.lineAt point)).trans
    (congrArg (fun x => R.restrict x CubeSub.weaken)
      (congrArg (fun map : Map E R => map.apply (name.apply point)) (graph_right right)))

private theorem new_right {d : Nat} (point : N.At d) :
    (refinedRight right).value.apply ((raised left right name norm).apply point) =
      right.value.apply (name.apply point) :=
  (congrArg (fun q => q.val.1.val.1) ((norm.atEnd true).over point)).trans
    (congrArg (fun map : Map E R => map.apply (name.apply point)) (graph_right right))

private def retreat : RelativeMapHomotopy (name.thenMap (matchLeft left)) (matchLeft left) where
  line point := (forget right).apply (norm.line point)
  lineAt := line_left left right name norm
  natural point sub := ((forget right).natural (norm.line point) sub.lift).trans
    (congrArg (forget right).apply (norm.natural point sub))

private theorem retreat_zero :
    ((retreat left right name norm).reverse.atEnd false).value = forgotten left right name norm := by
  apply Map.equal_of_apply_eq
  intro d point
  exact (((retreat left right name norm).reverse_end point false).trans
    ((forget right).natural (norm.line point) (CubeSub.close true)))

private theorem retreat_over {d : Nat} (point : N.At d) :
    (matchLeft left).apply ((retreat left right name norm).reverse.line point) =
      (LeftMatch (leftBase := leftBase) (leftOver := leftOver)).restrict
        ((matchLeft left).apply ((forgotten left right name norm).apply point)) CubeSub.weaken :=
  ((retreat left right name norm).reverse.lineAt point).trans
    (congrArg (fun p => (LeftMatch (leftBase := leftBase) (leftOver := leftOver)).restrict p CubeSub.weaken)
      (new_left left right name norm point).symm)

/-- Move the old apex backwards from the new named point to the
    original named point, with the whole left matching request fixed. -/
def reachName : Map N (Reach left right) where
  apply point := ⟨((raised left right name norm).apply point, (retreat left right name norm).reverse.line point),
    Subtype.ext (Prod.ext (congrArg (fun m : Map N E => m.apply point) (retreat_zero left right name norm))
      (retreat_over left right name norm point))⟩
  natural point sub := Subtype.ext (Prod.ext ((raised left right name norm).natural point sub)
    ((retreat left right name norm).reverse.natural point sub))

theorem reachName_new :
    (reachName left right name norm).thenMap (reachProjection left right) = raised left right name norm := rfl

include starts in
theorem reachName_old :
    (reachName left right name norm).thenMap (oldPoint left right) = name := by
  apply Map.equal_of_apply_eq
  intro d point
  have endAt := ((retreat left right name norm).reverse_end point true).trans
    ((forget right).natural (norm.line point) (CubeSub.close false))
  change E.restrict ((retreat left right name norm).reverse.line point) (CubeSub.close true) = name.apply point
  exact endAt.trans ((congrArg (fun m : Map N (Apex right) => (forget right).apply (m.apply point)) starts).trans
    (congrArg (fun m : Map E E => m.apply (name.apply point)) (graph_forget right)))

private def backwardsSweep : Map N (paths (paths R)) where
  apply {d} point := (paths R).restrict ((stored right).apply (norm.line point)) (reverseLineSub d)
  natural point sub :=
    (restrict_reverseLine_lift (paths R) ((stored right).apply (norm.line point)) sub).trans
      (congrArg (fun cube => (paths R).restrict cube (reverseLineSub _))
        (((stored right).natural (norm.line point) sub.lift).trans (congrArg (stored right).apply (norm.natural point sub))))

private theorem backwards_end (side : Bool) :
    (backwardsSweep left right name norm).thenMap (endpoint (paths R) side) =
      ((norm.atEnd (!side)).value).thenMap (stored right) :=
  Map.equal_of_apply_eq fun point =>
    (restrict_reverseLine_close (paths R) ((stored right).apply (norm.line point)) side).trans
      ((stored right).natural (norm.line point) (CubeSub.close (!side)))

private theorem two_weaken_reverse {d : Nat} (q : B.At d) :
    B.restrict (B.restrict (B.restrict q CubeSub.weaken) CubeSub.weaken) (reverseLineSub d).lift =
      B.restrict (B.restrict q CubeSub.weaken) CubeSub.weaken.lift := by
  rw [B.compose, B.compose, B.compose]
  apply congrArg (B.restrict q)
  funext j
  rfl

private theorem backwards_base {d : Nat} (point : N.At d) :
    rightOver.apply ((backwardsSweep left right name norm).apply point) =
      ((request left right).apply ((reachName left right name norm).apply point)).named := by
  have old : over.apply ((forget right).apply (norm.line point)) =
      Q.restrict (over.apply (name.apply point)) CubeSub.weaken :=
    congrArg (fun v => v.val.2) (line_left left right name norm point)
  have now : over.apply ((forgotten left right name norm).apply point) =
      over.apply (name.apply point) :=
    congrArg (fun v => v.val.2) (new_left left right name norm point)
  change rightOver.apply (R.restrict ((stored right).apply (norm.line point)) (reverseLineSub d).lift) =
    B.restrict (B.restrict (rightBase.apply (over.apply ((forgotten left right name norm).apply point))) CubeSub.weaken)
      CubeSub.weaken.lift
  rw [← rightOver.natural, now]
  exact (congrArg (fun v => B.restrict v (reverseLineSub d).lift)
    (congrArg (fun v => v.val.2) (norm.line point).property)).trans
    ((congrArg (fun v => B.restrict (B.restrict v CubeSub.weaken) (reverseLineSub d).lift)
      ((congrArg rightBase.apply old).trans (rightBase.natural (over.apply (name.apply point)) CubeSub.weaken).symm)).trans
      (two_weaken_reverse (rightBase.apply (over.apply (name.apply point)))))

private theorem backwards_request :
    (backwardsSweep left right name norm).thenMap (relativeLower (relativeEndsMap rightOver)) =
      (reachName left right name norm).thenMap (squareStart left right) := by
  apply Map.equal_of_apply_eq
  intro d point
  apply Subtype.ext
  apply Prod.ext
  · exact congrArg (fun m => m.apply point) (backwards_end left right name norm false)
  · apply RelativeEnds.ext rightOver
    · exact backwards_base left right name norm point
    · funext side
      have natural := ((endpoint R side).natural ((stored right).apply (norm.line point)) (reverseLineSub d)).symm
      cases side
      · refine natural.trans ?_
        exact (congrArg (fun v => R.restrict v (reverseLineSub d))
            (congrArg (fun e => e.val.1) (norm.line point).property)).trans
          ((right.value.natural ((forget right).apply (norm.line point)) (reverseLineSub d)))
      · refine natural.trans ?_
        change R.restrict ((refinedRight right).value.apply (norm.line point)) (reverseLineSub d) =
          R.restrict ((refinedRight right).value.apply ((raised left right name norm).apply point)) CubeSub.weaken
        rw [line_right left right name norm, new_right left right name norm, R.compose, reverseLine_weaken]

/-- The reversed normalization square supplies the relation on the
    entire name. Neither of its two extensions needs to be chosen on
    the rest of the connector. -/
def coherentName : Map N (Connector left right) where
  apply point := ⟨((reachName left right name norm).apply point, (backwardsSweep left right name norm).apply point),
    congrArg (fun m => m.apply point) (backwards_request left right name norm)⟩
  natural point sub := Subtype.ext (Prod.ext ((reachName left right name norm).natural point sub)
    ((backwardsSweep left right name norm).natural point sub))

theorem coherentName_new :
    (coherentName left right name norm).thenMap (toNormalized left right) = raised left right name norm := rfl

include starts in
theorem coherentName_old :
    (coherentName left right name norm).thenMap (toOriginal left right) = name :=
  reachName_old left right name norm starts

include starts in
/-- The final right path is strictly constant on the entire name, not
    just homotopic to the constant path on that name. -/
theorem coherentName_still :
    (coherentName left right name norm).thenMap (finalPath left right) =
      (name.thenMap right.value).thenMap (BrownMappingPaths.constant R) :=
  (backwards_end left right name norm true).trans
    (congrArg (fun n => n.thenMap (stored right)) starts)

end Names

end
end NatCubical.Glue.Sections.SignatureNativeJointAnchorConnector
