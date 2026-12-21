import CubicalSignatureNativeGuardedWholeFieldPathMaps
import CubicalSignatureNativeGuardedChoiceProjection
import CubicalSignatureMarkedRoofSourceChange

namespace NatCubical.Glue.Sections.SignatureNativeGuardedTwoSidedPathRefinements

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixEndpointPathNames (Naming)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixGuardedEndpoints (Rule Model Arrow GuardedRoof diagram hypercovers category)
open SignatureNativeGuardedChoiceProjection (Strict evaluate)
open SignatureNativeGuardedChoiceNerve (Object Refinement)
open SignatureNativeGuardedWholeFieldPaths (atEnd ofChoice realize left right choice_left choice_right)
open SignatureNativeGuardedWholeFieldPathMaps (PathArrow Actions constant constant_realize)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle Pullback)
open GuardedHomotopyZigzags (SimplicialZigzag)
open BoundSides (CubeSub)
open RoofLocalization (Functor Transformation)
open RoofNerves

universe u

noncomputable section

variable {B : Context.{u}} {old : Prefix B} {D : Shape old.paths} {entry : Endpoint D} {motion : Motions entry}
  {rule : Rule entry motion} {source target : Model rule} (names : Naming entry motion)
  (base : old.Supported D) (support : EndpointSupport old entry)
  (sourceUpper : old.Marked (old.paths (old.models.id source.old)).right)

private abbrev mark {X Y : Model rule} (f : Arrow X Y) := old.Marked f.old
private abbrev uses := hypercovers (rule := rule) base support
private abbrev sourcePath := diagram names (Arrow.id source)
private abbrev targetPath := diagram names (Arrow.id target)
private abbrev targetLower := old.leftMarked (old.models.id target.old)

variable (original : GuardedRoof source target)

private abbrev leftCone := ((uses base support).baseChange (sourcePath (source := source) names).left original.left original.cover).val

private def leftDone : GuardedRoof source target :=
  let cones := (uses base support).baseChange (sourcePath (source := source) names).left original.left original.cover
  ⟨cones.val.apex, cones.val.left.thenMap (sourcePath (source := source) names).right,
    cones.val.right.thenMap original.right, (uses base support).composition cones.property sourceUpper⟩

private abbrev rightCone := ((uses base support).baseChange (leftDone names base support sourceUpper original).right
  (targetPath (target := target) names).left (targetLower (target := target))).val

/-- Complete both sides by actual guarded marked pullbacks. This moves
    the earlier roof but retains the original guarded apex and both
    complete target field paths in its pullback projections. -/
def completed : GuardedRoof source target :=
  let previous := leftDone names base support sourceUpper original
  let cones := (uses base support).baseChange previous.right (targetPath (target := target) names).left (targetLower (target := target))
  ⟨cones.val.apex, cones.val.left.thenMap previous.left, cones.val.right.thenMap (targetPath (target := target) names).right,
    (uses base support).composition cones.property previous.cover⟩

section Pairing

variable {A : Model rule} (atApex : Arrow A original.apex)
  (atSource : Arrow A (sourcePath (source := source) names).apex)
  (atTarget : Arrow A (targetPath (target := target) names).apex)
  (sourceLower : atSource.thenMap (sourcePath (source := source) names).left = atApex.thenMap original.left)
  (targetFits : atApex.thenMap original.right = atTarget.thenMap (targetPath (target := target) names).left)

private abbrev toLeft := (leftCone names base support original).lift atSource atApex sourceLower

private theorem toLeft_reads_right : (toLeft names base support original atApex atSource sourceLower).thenMap
    (leftDone names base support sourceUpper original).right = atApex.thenMap original.right :=
  ((category rule).assoc _ _ _).symm.trans
    (congrArg (fun f : Arrow A original.apex => f.thenMap original.right)
      ((leftCone names base support original).lift_right _ _ sourceLower))

private abbrev fitsRight := (toLeft_reads_right names base support sourceUpper original atApex atSource sourceLower).trans targetFits

private def toCompleted : Arrow A (completed names base support sourceUpper original).apex :=
  (rightCone names base support sourceUpper original).lift (toLeft names base support original atApex atSource sourceLower)
    atTarget (fitsRight names base support sourceUpper original atApex atSource atTarget sourceLower targetFits)

private theorem reads_left : (toCompleted names base support sourceUpper original atApex atSource atTarget sourceLower targetFits).thenMap
    (completed names base support sourceUpper original).left = atSource.thenMap (sourcePath (source := source) names).right := by
  let q := toLeft names base support original atApex atSource sourceLower
  let r := rightCone names base support sourceUpper original
  let p := leftCone names base support original
  let finish := (sourcePath (source := source) names).right
  have first := r.lift_left q atTarget (fitsRight names base support sourceUpper original atApex atSource atTarget sourceLower targetFits)
  have next := p.lift_left atSource atApex sourceLower
  exact ((category rule).assoc _ _ _).symm.trans
    ((congrArg (fun (f : Arrow A (leftDone names base support sourceUpper original).apex) =>
      f.thenMap (leftDone names base support sourceUpper original).left) first).trans
        (((category rule).assoc q p.left finish).symm.trans (congrArg (fun (f : Arrow A _) => f.thenMap finish) next)))

private theorem reads_right : (toCompleted names base support sourceUpper original atApex atSource atTarget sourceLower targetFits).thenMap
    (completed names base support sourceUpper original).right = atTarget.thenMap (targetPath (target := target) names).right := by
  let r := rightCone names base support sourceUpper original
  have first := r.lift_right (toLeft names base support original atApex atSource sourceLower)
    atTarget (fitsRight names base support sourceUpper original atApex atSource atTarget sourceLower targetFits)
  exact ((category rule).assoc _ _ _).symm.trans
    (congrArg (fun (f : Arrow A (targetPath (target := target) names).apex) => f.thenMap (targetPath (target := target) names).right) first)

end Pairing

private theorem reflected_left : (original.left.thenMap (sourcePath (source := source) names).graph).thenMap
      (sourcePath (source := source) names).left = (Arrow.id original.apex).thenMap original.left :=
  ((category rule).assoc _ _ _).trans
    ((congrArg original.left.thenMap (sourcePath (source := source) names).graph_left).trans
      (((category rule).then_id original.left).trans ((category rule).id_then original.left).symm))

private theorem reflected_right : (Arrow.id original.apex).thenMap original.right =
    (original.right.thenMap (targetPath (target := target) names).graph).thenMap (targetPath (target := target) names).left :=
  (((category rule).assoc _ _ _).trans
    ((congrArg original.right.thenMap (targetPath (target := target) names).graph_left).trans
      (((category rule).then_id original.right).trans ((category rule).id_then original.right).symm))).symm

/-- The old reflexivity maps give a strict refinement of the original
    roof into its two-sided completion. -/
def graph : (Strict source target).Hom original (completed names base support sourceUpper original) where
  value := toCompleted names base support sourceUpper original (Arrow.id original.apex)
    (original.left.thenMap (sourcePath (source := source) names).graph)
    (original.right.thenMap (targetPath (target := target) names).graph)
    (reflected_left names original) (reflected_right names original)
  left := (reads_left names base support sourceUpper original _ _ _ _ _).trans
    (((category rule).assoc _ _ _).trans
      ((congrArg original.left.thenMap (sourcePath (source := source) names).graph_right).trans
        ((category rule).then_id original.left)))
  right := (reads_right names base support sourceUpper original _ _ _ _ _).trans
    (((category rule).assoc _ _ _).trans
      ((congrArg original.right.thenMap (targetPath (target := target) names).graph_right).trans
        ((category rule).then_id original.right)))

section Functoriality

private abbrev pushLeft := SignatureMarkedRoofSourceChange.push mark (uses base support)
  (sourcePath (source := source) names).right sourceUpper target
private abbrev pullLeft := SignatureMarkedRoofSourceChange.pull mark (uses base support)
  (sourcePath (source := source) names).left target
private abbrev completeRight := SignatureMarkedRoofPathCompletion.complete mark (uses base support)
  (targetPath (target := target) names).left (targetPath (target := target) names).right (targetLower (target := target)) source

/-- Both actual marked pullbacks act functorially on strict refinements. -/
def completedFunctor : Functor (Strict source target) (Strict source target) :=
  (pullLeft names base support).comp ((pushLeft names base support sourceUpper).comp (completeRight names base support))

private abbrev firstProjection : Arrow (completed names base support sourceUpper original).apex
    (sourcePath (source := source) names).apex :=
  (rightCone names base support sourceUpper original).left.thenMap (leftCone names base support original).left

private abbrev middleProjection : Arrow (completed names base support sourceUpper original).apex original.apex :=
  (rightCone names base support sourceUpper original).left.thenMap (leftCone names base support original).right

private abbrev lastProjection : Arrow (completed names base support sourceUpper original).apex
    (targetPath (target := target) names).apex := (rightCone names base support sourceUpper original).right

private theorem pullback_ext {A B C R : Model rule} {first : Arrow A C} {next : Arrow B C}
    (cone : Pullback (D := category rule) first next) {one two : Arrow R cone.apex}
    (agreesLeft : one.thenMap cone.left = two.thenMap cone.left)
    (agreesRight : one.thenMap cone.right = two.thenMap cone.right) : one = two := by
  have square : (one.thenMap cone.left).thenMap first = (one.thenMap cone.right).thenMap next :=
    ((category rule).assoc _ _ _).trans ((congrArg one.thenMap cone.square).trans ((category rule).assoc _ _ _).symm)
  exact (cone.unique _ _ square one rfl rfl).trans (cone.unique _ _ square two agreesLeft.symm agreesRight.symm).symm

private theorem completion_ext {A : Model rule} {one two : Arrow A (completed names base support sourceUpper original).apex}
    (leftEq : one.thenMap (firstProjection names base support sourceUpper original) = two.thenMap (firstProjection names base support sourceUpper original))
    (apexEq : one.thenMap (middleProjection names base support sourceUpper original) = two.thenMap (middleProjection names base support sourceUpper original))
    (rightEq : one.thenMap (lastProjection names base support sourceUpper original) = two.thenMap (lastProjection names base support sourceUpper original)) :
    one = two := by
  refine pullback_ext (rightCone names base support sourceUpper original) ?_ rightEq
  apply pullback_ext (leftCone names base support original)
  · exact ((category rule).assoc _ _ _).trans (leftEq.trans ((category rule).assoc _ _ _).symm)
  · exact ((category rule).assoc _ _ _).trans (apexEq.trans ((category rule).assoc _ _ _).symm)

variable {original} {next : GuardedRoof source target} (move : (Strict source target).Hom original next)

private abbrev leftAction : (Strict source target).Hom (leftDone names base support sourceUpper original)
    (leftDone names base support sourceUpper next) := ((pullLeft names base support).comp (pushLeft names base support sourceUpper)).map move
private abbrev action := ((completedFunctor names base support sourceUpper).map move).value

private theorem leftAction_first : (leftAction names base support sourceUpper move).value.thenMap (leftCone names base support next).left =
    (leftCone names base support original).left :=
  ((pullLeft names base support).map move).left

private theorem leftAction_middle : (leftAction names base support sourceUpper move).value.thenMap (leftCone names base support next).right =
    (leftCone names base support original).right.thenMap move.value := by
  let p := leftCone names base support original
  have square : p.left.thenMap (sourcePath (source := source) names).left = (p.right.thenMap move.value).thenMap next.left :=
    p.square.trans ((congrArg p.right.thenMap move.left).symm.trans ((category rule).assoc _ _ _).symm)
  exact (leftCone names base support next).lift_right p.left (p.right.thenMap move.value) square

private theorem action_through : (action names base support sourceUpper move).thenMap (rightCone names base support sourceUpper next).left =
    (rightCone names base support sourceUpper original).left.thenMap (leftAction names base support sourceUpper move).value :=
  SignatureMarkedRoofTargetChange.pull_left (C := category rule) mark (uses base support) (targetPath (target := target) names).left
    (targetLower (target := target)) (leftAction names base support sourceUpper move)

private theorem action_first : (action names base support sourceUpper move).thenMap (firstProjection names base support sourceUpper next) =
    firstProjection names base support sourceUpper original :=
  ((category rule).assoc _ _ _).symm.trans
    ((congrArg (fun f => f.thenMap (leftCone names base support next).left) (action_through names base support sourceUpper move)).trans
      (((category rule).assoc _ _ _).trans
        (congrArg (rightCone names base support sourceUpper original).left.thenMap
          (leftAction_first names base support sourceUpper move))))

private theorem action_middle : (action names base support sourceUpper move).thenMap (middleProjection names base support sourceUpper next) =
    (middleProjection names base support sourceUpper original).thenMap move.value :=
  ((category rule).assoc _ _ _).symm.trans
    ((congrArg (fun f => f.thenMap (leftCone names base support next).right) (action_through names base support sourceUpper move)).trans
      (((category rule).assoc _ _ _).trans
        ((congrArg (rightCone names base support sourceUpper original).left.thenMap
          (leftAction_middle names base support sourceUpper move)).trans ((category rule).assoc _ _ _).symm)))

private theorem action_last : (action names base support sourceUpper move).thenMap (lastProjection names base support sourceUpper next) =
    lastProjection names base support sourceUpper original :=
  SignatureMarkedRoofTargetChange.pull_right (C := category rule) mark (uses base support) (targetPath (target := target) names).left
    (targetLower (target := target)) (leftAction names base support sourceUpper move)

section Coordinates

variable (current : GuardedRoof source target)
  {A : Model rule} (apex : Arrow A current.apex) (src : Arrow A (sourcePath (source := source) names).apex)
  (tgt : Arrow A (targetPath (target := target) names).apex)
  (sourceLower : src.thenMap (sourcePath (source := source) names).left = apex.thenMap current.left)
  (targetFits : apex.thenMap current.right = tgt.thenMap (targetPath (target := target) names).left)

private abbrev render := toCompleted names base support sourceUpper current apex src tgt sourceLower targetFits

private theorem render_first :
    (render names base support sourceUpper current apex src tgt sourceLower targetFits).thenMap
      (firstProjection names base support sourceUpper current) = src := by
  let q := toLeft names base support current apex src sourceLower
  let r := rightCone names base support sourceUpper current
  let p := leftCone names base support current
  have reads := r.lift_left q tgt (fitsRight names base support sourceUpper current apex src tgt sourceLower targetFits)
  exact ((category rule).assoc _ _ _).symm.trans
    ((congrArg (fun (f : Arrow A (leftDone names base support sourceUpper current).apex) => f.thenMap p.left) reads).trans
      (p.lift_left src apex sourceLower))

private theorem render_middle :
    (render names base support sourceUpper current apex src tgt sourceLower targetFits).thenMap
      (middleProjection names base support sourceUpper current) = apex := by
  let q := toLeft names base support current apex src sourceLower
  let r := rightCone names base support sourceUpper current
  let p := leftCone names base support current
  have reads := r.lift_left q tgt (fitsRight names base support sourceUpper current apex src tgt sourceLower targetFits)
  exact ((category rule).assoc _ _ _).symm.trans
    ((congrArg (fun (f : Arrow A (leftDone names base support sourceUpper current).apex) => f.thenMap p.right) reads).trans
      (p.lift_right src apex sourceLower))

private theorem render_last :
    (render names base support sourceUpper current apex src tgt sourceLower targetFits).thenMap
      (lastProjection names base support sourceUpper current) = tgt :=
  (rightCone names base support sourceUpper current).lift_right (toLeft names base support current apex src sourceLower)
    tgt (fitsRight names base support sourceUpper current apex src tgt sourceLower targetFits)

end Coordinates

private theorem natural_render {A B : Model rule} (compare : Arrow A B)
    (apex₀ : Arrow A original.apex) (source₀ : Arrow A (sourcePath (source := source) names).apex)
    (target₀ : Arrow A (targetPath (target := target) names).apex)
    (apex₁ : Arrow B next.apex) (source₁ : Arrow B (sourcePath (source := source) names).apex)
    (target₁ : Arrow B (targetPath (target := target) names).apex)
    (left₀ : source₀.thenMap (sourcePath (source := source) names).left = apex₀.thenMap original.left)
    (left₁ : source₁.thenMap (sourcePath (source := source) names).left = apex₁.thenMap next.left)
    (right₀ : apex₀.thenMap original.right = target₀.thenMap (targetPath (target := target) names).left)
    (right₁ : apex₁.thenMap next.right = target₁.thenMap (targetPath (target := target) names).left)
    (sourceEq : source₀ = compare.thenMap source₁)
    (apexEq : apex₀.thenMap move.value = compare.thenMap apex₁)
    (targetEq : target₀ = compare.thenMap target₁) :
    (render names base support sourceUpper original apex₀ source₀ target₀ left₀ right₀).thenMap
      (action names base support sourceUpper move) =
      compare.thenMap (render names base support sourceUpper next apex₁ source₁ target₁ left₁ right₁) := by
  let before := render names base support sourceUpper original apex₀ source₀ target₀ left₀ right₀
  let after := render names base support sourceUpper next apex₁ source₁ target₁ left₁ right₁
  apply completion_ext names base support sourceUpper next
  · exact ((category rule).assoc _ _ _).trans
      ((congrArg before.thenMap (action_first names base support sourceUpper move)).trans
        ((render_first names base support sourceUpper original _ _ _ _ _).trans
          (sourceEq.trans ((congrArg compare.thenMap (render_first names base support sourceUpper next _ _ _ _ _)).symm.trans
            ((category rule).assoc _ _ _).symm))))
  · exact ((category rule).assoc _ _ _).trans
      ((congrArg before.thenMap (action_middle names base support sourceUpper move)).trans
        (((category rule).assoc _ _ _).symm.trans
          ((congrArg (fun (f : Arrow A original.apex) => f.thenMap move.value) (render_middle names base support sourceUpper original _ _ _ _ _)).trans
            (apexEq.trans ((congrArg compare.thenMap (render_middle names base support sourceUpper next _ _ _ _ _)).symm.trans
              ((category rule).assoc _ _ _).symm)))))
  · exact ((category rule).assoc _ _ _).trans
      ((congrArg before.thenMap (action_last names base support sourceUpper move)).trans
        ((render_last names base support sourceUpper original _ _ _ _ _).trans
          (targetEq.trans ((congrArg compare.thenMap (render_last names base support sourceUpper next _ _ _ _ _)).symm.trans
            ((category rule).assoc _ _ _).symm))))

/-- Both earlier reflexivity coordinates vary strictly naturally over
    the full ordinary category of guarded roofs. -/
def graphTransformation : Transformation (Nerve.identity (Strict source target)) (completedFunctor names base support sourceUpper) where
  component := graph names base support sourceUpper
  natural {first next} step := by
    apply Cocycle.Refinement.ext (D := category rule) mark
    have sourceReads : first.left.thenMap (sourcePath (source := source) names).graph =
        step.value.thenMap (next.left.thenMap (sourcePath (source := source) names).graph) :=
      ((congrArg (fun (f : Arrow first.apex source) => f.thenMap (sourcePath (source := source) names).graph) step.left).symm.trans
        ((category rule).assoc _ _ _))
    have apexReads : (Arrow.id first.apex).thenMap step.value = step.value.thenMap (Arrow.id next.apex) :=
      ((category rule).id_then _).trans ((category rule).then_id _).symm
    have targetReads : first.right.thenMap (targetPath (target := target) names).graph =
        step.value.thenMap (next.right.thenMap (targetPath (target := target) names).graph) :=
      ((congrArg (fun (f : Arrow first.apex target) => f.thenMap (targetPath (target := target) names).graph) step.right).symm.trans
        ((category rule).assoc _ _ _))
    exact (natural_render names base support sourceUpper step step.value _ _ _ _ _ _
      (reflected_left names first) (reflected_left names next) (reflected_right names first) (reflected_right names next)
      sourceReads apexReads targetReads).symm

end Functoriality

section Edge

variable (edge : Object source target 1)
  (sourceAction : PathArrow rule edge.1.left) (targetAction : PathArrow rule edge.1.right)
  (bridgeUpper : old.Marked (old.paths (old.models.id edge.1.apex)).right)

private abbrev earlier := atEnd edge false
private abbrev later := atEnd edge true
private abbrev whole := ofChoice edge
private abbrev bridgeApex := realize (whole edge) names

private def sourceLine : Arrow (bridgeApex names edge) (sourcePath (source := source) names).apex :=
  SignatureNativeGuardedWholeFieldPathMaps.constant_realize names source ▸
    SignatureNativeGuardedWholeFieldPathMaps.map sourceAction (whole edge) (constant source) names
      (earlier edge).left.preserves (choice_left edge)

private def targetLine : Arrow (bridgeApex names edge) (targetPath (target := target) names).apex :=
  SignatureNativeGuardedWholeFieldPathMaps.constant_realize names target ▸
    SignatureNativeGuardedWholeFieldPathMaps.map targetAction (whole edge) (constant target) names
      (earlier edge).right.preserves (choice_right edge)

private theorem transports_old {A B C : Model rule} (same : B = C) (arrow : Arrow A B) :
    HEq (same ▸ arrow : Arrow A C).old arrow.old := by cases same; rfl

private theorem sourceLine_old : (sourceLine names edge sourceAction).old = sourceAction.value :=
  eq_of_heq (transports_old (SignatureNativeGuardedWholeFieldPathMaps.constant_realize names source) _)

private theorem targetLine_old : (targetLine names edge targetAction).old = targetAction.value :=
  eq_of_heq (transports_old (SignatureNativeGuardedWholeFieldPathMaps.constant_realize names target) _)

private abbrev fromLower : Arrow (bridgeApex names edge) (earlier edge).apex := left (whole edge) names
private abbrev toUpper : Arrow (bridgeApex names edge) (later edge).apex := right (whole edge) names

/-- The realized field at the moving apex maps strictly to the upper
    roof, using its actual marked upper evaluation as part of the left leg. -/
def movingRoof : GuardedRoof source target :=
  ⟨bridgeApex names edge, (toUpper names edge).thenMap (later edge).left, (toUpper names edge).thenMap (later edge).right,
    old.composeMarked bridgeUpper (later edge).cover⟩

def toLater : (Strict source target).Hom (movingRoof names edge bridgeUpper) (later edge) :=
  ⟨toUpper names edge, rfl, rfl⟩

private theorem fromSourceLower : (sourceLine names edge sourceAction).thenMap (sourcePath (source := source) names).left =
    (fromLower names edge).thenMap (earlier edge).left :=
  Arrow.ext ((congrArg (fun f => old.models.thenDo f (old.paths (old.models.id source.old)).left)
    (sourceLine_old names edge sourceAction)).trans sourceAction.lower)

private theorem fromTargetLower : (fromLower names edge).thenMap (earlier edge).right =
    (targetLine names edge targetAction).thenMap (targetPath (target := target) names).left :=
  Arrow.ext ((congrArg (fun f => old.models.thenDo f (old.paths (old.models.id target.old)).left)
    (targetLine_old names edge targetAction)).trans targetAction.lower).symm

/-- A whole exterior edge obtains an exact strict refinement from its
    moving roof to the double completion of its lower endpoint. -/
def toEarlierCompletion : (Strict source target).Hom (movingRoof names edge bridgeUpper)
    (completed names base support sourceUpper (earlier edge)) where
  value := toCompleted names base support sourceUpper (earlier edge) (fromLower names edge)
    (sourceLine names edge sourceAction) (targetLine names edge targetAction)
    (fromSourceLower names edge sourceAction) (fromTargetLower names edge targetAction)
  left := (reads_left names base support sourceUpper (earlier edge) _ _ _ _ _).trans
    (Arrow.ext ((congrArg (fun f => old.models.thenDo f (old.paths (old.models.id source.old)).right)
      (sourceLine_old names edge sourceAction)).trans sourceAction.upper))
  right := (reads_right names base support sourceUpper (earlier edge) _ _ _ _ _).trans
    (Arrow.ext ((congrArg (fun f => old.models.thenDo f (old.paths (old.models.id target.old)).right)
      (targetLine_old names edge targetAction)).trans targetAction.upper))

/-- The original signed vertices of an exterior edge are joined in the
    ordinary strict guarded roof category by an actual three-edge zigzag. -/
def bridge : Σ middle₁ middle₂ : GuardedRoof source target,
    ((Strict source target).Hom (earlier edge) middle₁ × (Strict source target).Hom middle₂ middle₁) ×
    (Strict source target).Hom middle₂ (later edge) :=
  ⟨completed names base support sourceUpper (earlier edge), movingRoof names edge bridgeUpper,
    (graph names base support sourceUpper (earlier edge), toEarlierCompletion names base support sourceUpper edge sourceAction targetAction bridgeUpper),
    toLater names edge bridgeUpper⟩

end Edge

section NaturalEdge

variable (source target) (paths : Actions rule)

private abbrev Ranked := SignatureNativeGuardedChoiceNerve.category source target 1
private abbrev atVertex (side : Bool) := evaluate source target (CubeSub.close side : CubeSub 1 0)
private abbrev finished := completedFunctor (source := source) (target := target) names base support (paths.upperMarked source.old)
private abbrev roofOf (edge : Object source target 1) := movingRoof names edge (paths.upperMarked edge.1.apex)

variable {source target} {first next : Object source target 1} (step : Refinement first next)

private def moveApex : Arrow (bridgeApex names first) (bridgeApex names next) :=
  SignatureNativeGuardedWholeFieldPathMaps.map (paths.arrow step.old.value) (whole first) (whole next) names
    ((atVertex source target false).map step).value.preserves
    (fun point => congrArg (fun map => map.apply point) step.preserves)

private theorem move_leg {T : old.models.Obj} (prior : old.models.Hom first.1.apex T) (later : old.models.Hom next.1.apex T)
    (triangle : old.models.thenDo step.old.value later = prior) :
    old.models.thenDo (moveApex names paths step).old (old.models.thenDo (old.paths (old.models.id next.1.apex)).right later) =
      old.models.thenDo (old.paths (old.models.id first.1.apex)).right prior :=
  (old.models.assoc _ _ _).symm.trans
    ((congrArg (fun arrow => old.models.thenDo arrow later) (paths.arrow step.old.value).upper).trans
      ((old.models.assoc _ _ _).trans (congrArg (old.models.thenDo (old.paths (old.models.id first.1.apex)).right) triangle)))

private def moveRoof : (Strict source target).Hom (roofOf source target names paths first) (roofOf source target names paths next) :=
  ⟨moveApex names paths step, Arrow.ext (move_leg names paths step first.1.left next.1.left step.old.left),
    Arrow.ext (move_leg names paths step first.1.right next.1.right step.old.right)⟩

variable (source target)

/-- The actual guarded realization of the whole exterior field is a
    functor on the original ranked refinements. -/
def moving : Functor (Ranked source target) (Strict source target) where
  obj := roofOf source target names paths
  map := moveRoof names paths
  map_id object := Cocycle.Refinement.ext (D := category rule) mark (Arrow.ext (paths.identity object.1.apex))
  map_comp first next := Cocycle.Refinement.ext (D := category rule) mark (Arrow.ext (paths.compose first.old.value next.old.value))

def toUpperTransformation : Transformation (moving source target names paths) (atVertex source target true) where
  component edge := toLater names edge (paths.upperMarked edge.1.apex)
  natural step := Cocycle.Refinement.ext (D := category rule) mark (Arrow.ext (paths.arrow step.old.value).upper)

private theorem rendered_source {first next : Object source target 1} (step : Refinement first next) :
    sourceLine names first (paths.arrow first.1.left) =
      (moveApex names paths step).thenMap (sourceLine names next (paths.arrow next.1.left)) := by
  apply Arrow.ext
  exact (sourceLine_old names first (paths.arrow first.1.left)).trans
    ((congrArg (fun arrow => (paths.arrow arrow).value) step.old.left).symm.trans
      ((paths.compose step.old.value next.1.left).trans
        ((congrArg (old.models.thenDo (paths.arrow step.old.value).value)
          (sourceLine_old names next (paths.arrow next.1.left))).symm)))

private theorem rendered_target {first next : Object source target 1} (step : Refinement first next) :
    targetLine names first (paths.arrow first.1.right) =
      (moveApex names paths step).thenMap (targetLine names next (paths.arrow next.1.right)) := by
  apply Arrow.ext
  exact (targetLine_old names first (paths.arrow first.1.right)).trans
    ((congrArg (fun arrow => (paths.arrow arrow).value) step.old.right).symm.trans
      ((paths.compose step.old.value next.1.right).trans
        ((congrArg (old.models.thenDo (paths.arrow step.old.value).value)
          (targetLine_old names next (paths.arrow next.1.right))).symm)))

/-- The functorial moving roof refines the completed lower endpoint in
    every ordinal degree, with both endpoint motions read literally. -/
def toLowerTransformation : Transformation (moving source target names paths)
    ((atVertex source target false).comp (finished source target names base support paths)) where
  component edge := toEarlierCompletion names base support (paths.upperMarked source.old) edge
    (paths.arrow edge.1.left) (paths.arrow edge.1.right) (paths.upperMarked edge.1.apex)
  natural {first next} step := by
    apply Cocycle.Refinement.ext (D := category rule) mark
    exact (natural_render names base support (paths.upperMarked source.old) ((atVertex source target false).map step)
      (moveApex names paths step) (fromLower names first) _ _ (fromLower names next) _ _
      (fromSourceLower names first (paths.arrow first.1.left)) (fromSourceLower names next (paths.arrow next.1.left))
      (fromTargetLower names first (paths.arrow first.1.right)) (fromTargetLower names next (paths.arrow next.1.right))
      (rendered_source source target names paths step) (Arrow.ext (paths.arrow step.old.value).lower.symm)
      (rendered_target source target names paths step)).symm

private def fromLowerTransformation : Transformation (atVertex source target false)
    ((atVertex source target false).comp (finished source target names base support paths)) where
  component edge := (graphTransformation names base support (paths.upperMarked source.old)).component ((atVertex source target false).obj edge)
  natural step := (graphTransformation names base support (paths.upperMarked source.old)).natural ((atVertex source target false).map step)

include names base support paths in
/-- With the actual functorial path action on older roofs, the two
    signed read-backs are homotopic on their entire ordinary nerves. -/
theorem signed_readbacks : SimplicialZigzag (atVertex source target false) (atVertex source target true) :=
  .trans (.step (Nerve.transformationHomotopy (fromLowerTransformation source target names base support paths)))
    (.trans (.reverse (.step (Nerve.transformationHomotopy (toLowerTransformation source target names base support paths))))
      (.step (Nerve.transformationHomotopy (toUpperTransformation source target names paths))))

end NaturalEdge

end
end NatCubical.Glue.Sections.SignatureNativeGuardedTwoSidedPathRefinements
