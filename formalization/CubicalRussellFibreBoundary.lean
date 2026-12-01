import CubicalRussellCompositionData
import CubicalRussellNormalizedGlue
import CubicalPresheafLineExtension
import CubicalGlueFibreBaseChange

namespace NatCubical.Glue.Sections.Russell.CompositionInput

open BoundSides (CubeSub)

variable (input : CompositionInput.{u} d)

def lowerToCapLift : input.lowerToCap.Lift :=
  input.cap.family.realizedLift input.extent.includeFace (congrArg Fibrant.family input.lowerType_eq.symm)

def faceParameter {e : Nat} (base : input.cap.family.total.At e) (active : input.extent.asFace.holds base.1) :
    input.exterior.At e := ⟨base.1, active⟩

def reversedAt {e : Nat} (parameter : input.exterior.At e) : input.cylinder.At (e+1) :=
  input.cylinder.restrict (input.extent.lineAt parameter) (reverseLineSub e)

theorem reversedAt_end {e : Nat} (parameter : input.exterior.At e) (upper : Bool) :
    input.cylinder.restrict (input.reversedAt parameter) (CubeSub.close upper) =
      (input.extent.endMap (!upper)).apply parameter :=
  (restrict_reverseLine_close input.cylinder (input.extent.lineAt parameter) upper).trans
    (input.extent.lineAt_end parameter (!upper))

theorem reversedAt_natural {e f : Nat} (parameter : input.exterior.At e) (sub : CubeSub e f) :
    input.cylinder.restrict (input.reversedAt parameter) sub.lift =
      input.reversedAt (input.exterior.restrict parameter sub) :=
  (restrict_reverseLine_lift input.cylinder (input.extent.lineAt parameter) sub).trans
    (congrArg (fun line => input.cylinder.restrict line (reverseLineSub f)) (input.extent.lineAt_restrict parameter sub))

def lowerMember {e : Nat} (base : input.cap.family.total.At e) (active : input.extent.asFace.holds base.1) :
    input.lowerType.family.total.At e :=
  input.lowerToCapLift.lift (input.faceParameter base active) base rfl

def embedLower {e : Nat} (base : input.cap.family.total.At e) (active : input.extent.asFace.holds base.1) :
    input.lineType.family.total.At e :=
  input.fromLower.value.apply (input.lowerMember base active)

theorem lowerMember_over {e : Nat} (base : input.cap.family.total.At e) (active : input.extent.asFace.holds base.1) :
    (input.lowerMember base active).1 = input.faceParameter base active :=
  input.lowerToCapLift.lift_parameter (input.faceParameter base active) base rfl

theorem lowerMember_value {e : Nat} (base : input.cap.family.total.At e) (active : input.extent.asFace.holds base.1) :
    input.lowerToCap.value.apply (input.lowerMember base active) = base :=
  input.lowerToCapLift.lift_value (input.faceParameter base active) base rfl

theorem embedLower_at {e : Nat} (base : input.cap.family.total.At e) (active : input.extent.asFace.holds base.1) :
    input.lineType.family.projection.apply (input.embedLower base active) =
      (input.extent.endMap false).apply (input.faceParameter base active) :=
  (input.fromLower.over _).trans (congrArg (input.extent.endMap false).apply (input.lowerMember_over base active))

theorem lowerMember_natural {e f : Nat} (base : input.cap.family.total.At e) (sub : CubeSub e f)
    (active : input.extent.asFace.holds base.1) (after : input.extent.asFace.holds (input.cap.family.total.restrict base sub).1) :
    input.lowerType.family.total.restrict (input.lowerMember base active) sub =
      input.lowerMember (input.cap.family.total.restrict base sub) after := by
  apply input.lowerToCapLift.ext
  · exact (input.lowerType.family.projection.natural (input.lowerMember base active) sub).symm.trans
      ((congrArg (fun parameter => input.exterior.restrict parameter sub) (input.lowerMember_over base active)).trans
        (input.lowerMember_over _ after).symm)
  · exact (input.lowerToCap.value.natural (input.lowerMember base active) sub).symm.trans
      ((congrArg (fun item => input.cap.family.total.restrict item sub) (input.lowerMember_value base active)).trans
        (input.lowerMember_value _ after).symm)

theorem embedLower_natural {e f : Nat} (base : input.cap.family.total.At e) (sub : CubeSub e f)
    (active : input.extent.asFace.holds base.1) (after : input.extent.asFace.holds (input.cap.family.total.restrict base sub).1) :
    input.lineType.family.total.restrict (input.embedLower base active) sub =
      input.embedLower (input.cap.family.total.restrict base sub) after :=
  (input.fromLower.value.natural (input.lowerMember base active) sub).trans
    (congrArg input.fromLower.value.apply (input.lowerMember_natural base sub active after))

theorem embedLower_forward {e : Nat} (piece : input.upperType.family.total.At e)
    (active : input.extent.asFace.holds (input.glueData.forward.apply piece).1) :
    input.embedLower (input.glueData.forward.apply piece) active = input.transported piece := by
  have inverse : input.lowerMember (input.glueData.forward.apply piece) active = input.backwardMap.apply piece := by
    apply input.lowerToCapLift.ext
    · refine (input.lowerMember_over _ active).trans ?_
      apply Subtype.ext
      exact input.lowerToCap.over (input.backwardMap.apply piece)
    · exact input.lowerMember_value _ active
  exact (congrArg input.fromLower.value.apply inverse).trans
    (input.lowerLift.lift_value piece.1 (input.transported piece) (input.transported_at piece))

theorem embedLower_targetAt {e : Nat} (base : input.cap.family.total.At e) (active : input.extent.asFace.holds base.1) :
    input.lineType.family.projection.apply (input.embedLower base active) =
      input.cylinder.restrict (input.reversedAt (input.faceParameter base active)) (CubeSub.close true) :=
  (input.embedLower_at base active).trans (input.reversedAt_end (input.faceParameter base active) true).symm

theorem embedLower_eq {e : Nat} {first next : input.cap.family.total.At e} (same : first = next)
    (before : input.extent.asFace.holds first.1) (after : input.extent.asFace.holds next.1) :
    input.embedLower first before = input.embedLower next after := by
  subst next
  rfl

section Boundary

variable {n : Nat} (base : input.cap.family.total.At n) (active : input.extent.asFace.holds base.1)
variable {extent : Extent n} (boundary : Data.FibreBoundary (data := input.glueData) base extent)

include active in
private theorem pathExposed {e : Nat} (sub : CubeSub n e) (visible : extent.holds sub) :
    input.extent.asFace.holds (boundary.path.value sub visible).1 := by
  have coordinates : (boundary.path.value sub visible).1 = (representable d).restrict base.1 (sub.thenDo CubeSub.weaken) :=
    boundary.pathAt sub visible
  exact coordinates.symm ▸ input.extent.asFace.stable active (sub.thenDo CubeSub.weaken)

private theorem pieceParameter {e : Nat} (sub : CubeSub n e) (visible : extent.holds sub) :
    (boundary.piece.value sub visible).1 = input.exterior.restrict (input.faceParameter base active) sub :=
  Subtype.ext (boundary.pieceAt sub visible)

private def embedPath : Wall input.lineType.family.total extent where
  value sub visible := input.embedLower (boundary.path.value sub visible) (input.pathExposed base active boundary sub visible)
  natural sub next visible after := by
    have previous := input.pathExposed base active boundary sub visible
    have current := input.pathExposed base active boundary (sub.thenDo next) after
    exact (input.embedLower_natural (boundary.path.value sub visible) next.lift previous
      (input.extent.asFace.stable previous next.lift)).trans
      (input.embedLower_eq (boundary.path.natural sub next visible after) _ current)
  congruent same visible after := input.embedLower_eq (boundary.path.congruent same visible after) _ _

/-- The prescribed fibre boundary of the universe Glue map is the
    prescribed boundary for forward transport along the reversed real line. -/
def toLineFibreBoundary :
    LineFibreBoundary input.lineType.kan (input.reversedAt (input.faceParameter base active))
      (input.embedLower base active) extent where
  sources :=
    { value := fun sub visible => input.fromUpper.value.apply (boundary.piece.value sub visible)
      natural sub next before after := (input.fromUpper.value.natural _ _).trans
        (congrArg input.fromUpper.value.apply (boundary.piece.natural sub next before after))
      congruent same before after := congrArg input.fromUpper.value.apply (boundary.piece.congruent same before after) }
  paths := input.embedPath base active boundary
  sourceAt sub visible := by
    let parameter := input.faceParameter base active
    exact (input.fromUpper.over (boundary.piece.value sub visible)).trans
      ((congrArg (input.extent.endMap true).apply (input.pieceParameter base active boundary sub visible)).trans
        (((input.extent.endMap true).natural parameter sub).symm.trans
          (congrArg (fun value => input.cylinder.restrict value sub) (input.reversedAt_end parameter false).symm)))
  pathAt sub visible := by
    let parameter := input.faceParameter base active
    have pointAt : input.faceParameter (boundary.path.value sub visible) (input.pathExposed base active boundary sub visible) =
        input.exterior.restrict parameter (sub.thenDo CubeSub.weaken) := Subtype.ext (boundary.pathAt sub visible)
    exact (input.embedLower_at (boundary.path.value sub visible) _).trans
      ((congrArg (input.extent.endMap false).apply pointAt).trans
        (((input.extent.endMap false).natural parameter (sub.thenDo CubeSub.weaken)).symm.trans
          (congrArg (fun value => input.cylinder.restrict value (sub.thenDo CubeSub.weaken))
            (input.reversedAt_end parameter true).symm)))
  lower sub visible := by
    let point := boundary.path.value sub visible
    have exposed := input.pathExposed base active boundary sub visible
    have baseAtSub := input.extent.asFace.stable active sub
    exact (input.embedLower_natural point (CubeSub.close false) exposed
      (input.extent.asFace.stable exposed (CubeSub.close false))).trans
      ((input.embedLower_eq (boundary.lower sub visible) _ baseAtSub).trans
        (input.embedLower_natural base sub active baseAtSub).symm)
  upper sub visible := by
    let point := boundary.path.value sub visible
    let term := boundary.piece.value sub visible
    let parameter := input.faceParameter base active
    have exposed := input.pathExposed base active boundary sub visible
    have forwardAt : input.extent.asFace.holds (input.glueData.forward.apply term).1 := by
      change input.extent.asFace.holds (input.glueData.baseOver.apply (input.glueData.forward.apply term))
      rw [input.glueData.over]
      exact input.glueData.supported term
    refine (input.embedLower_natural point (CubeSub.close true) exposed
      (input.extent.asFace.stable exposed (CubeSub.close true))).trans ?_
    refine (input.embedLower_eq (boundary.upper sub visible) _ forwardAt).trans ?_
    refine (input.embedLower_forward term forwardAt).trans ?_
    have sameLine : input.reversedAt term.1 = input.cylinder.restrict (input.reversedAt parameter) sub.lift :=
      (congrArg input.reversedAt (input.pieceParameter base active boundary sub visible)).trans
        (input.reversedAt_natural parameter sub).symm
    exact input.lineType.kan.lineForward_congr sameLine (input.fromUpper.value.apply term) _ _

end Boundary

private theorem lineBoundary_heq {family : Presheaf.{u}} {context : Presheaf.{v}} {over : Map family context}
    {kan : Kan Cofibrations.original over} {firstParameter nextParameter : context.At (n+1)}
    {firstTarget nextTarget : family.At n} {extent : Extent n}
    {left : LineFibreBoundary kan firstParameter firstTarget extent}
    {right : LineFibreBoundary kan nextParameter nextTarget extent}
    (parameters : firstParameter = nextParameter) (targets : firstTarget = nextTarget)
    (sources : ∀ {e} (sub : CubeSub n e) (active : extent.holds sub), left.sources.value sub active = right.sources.value sub active)
    (paths : ∀ {e} (sub : CubeSub n e) (active : extent.holds sub), left.paths.value sub active = right.paths.value sub active) :
    HEq left right := by
  subst nextParameter nextTarget
  have pieces : left.sources = right.sources :=
    eq_of_heq (Partial.values_heq rfl (fun sub active _ => sources sub active))
  have walls : left.paths = right.paths :=
    eq_of_heq (Wall.values_eq rfl (fun sub active _ => paths sub active))
  cases left
  cases right
  cases pieces
  cases walls
  rfl

theorem toLineFibreBoundary_pull {n e : Nat} {extent : Extent n}
    (base : input.cap.family.total.At n) (active : input.extent.asFace.holds base.1)
    (boundary : Data.FibreBoundary (data := input.glueData) base extent) (sub : CubeSub n e)
    (after : input.extent.asFace.holds (input.cap.family.total.restrict base sub).1) :
    HEq ((input.toLineFibreBoundary base active boundary).pull sub)
      (input.toLineFibreBoundary (input.cap.family.total.restrict base sub) after (boundary.pull sub)) := by
  apply lineBoundary_heq (input.reversedAt_natural (input.faceParameter base active) sub)
    (input.embedLower_natural base sub active after)
  · intros
    rfl
  · intros
    rfl

def projectLower {e : Nat} (parameter : input.exterior.At e) (value : input.lineType.family.total.At e)
    (named : value.1 = (input.extent.endMap false).apply parameter) : input.cap.family.total.At e :=
  input.lowerToCap.value.apply (input.lowerLift.lift parameter value named)

theorem projectLower_at {e : Nat} (parameter : input.exterior.At e) (value : input.lineType.family.total.At e)
    (named : value.1 = (input.extent.endMap false).apply parameter) :
    (input.projectLower parameter value named).1 = parameter.val :=
  (input.lowerToCap.over _).trans
    (congrArg Subtype.val (input.lowerLift.lift_parameter parameter value named))

theorem projectLower_embed {e : Nat} (value : input.cap.family.total.At e) (active : input.extent.asFace.holds value.1) :
    input.projectLower (input.faceParameter value active) (input.embedLower value active) (input.embedLower_at value active) =
      value := by
  have lifted : input.lowerLift.lift (input.faceParameter value active) (input.embedLower value active)
      (input.embedLower_at value active) = input.lowerMember value active := by
    apply input.lowerLift.ext
    · exact (input.lowerLift.lift_parameter _ _ _).trans (input.lowerMember_over value active).symm
    · exact input.lowerLift.lift_value _ _ _
  exact (congrArg input.lowerToCap.value.apply lifted).trans (input.lowerMember_value value active)

theorem projectLower_natural {e f : Nat} (parameter : input.exterior.At e) (value : input.lineType.family.total.At e)
    (named : value.1 = (input.extent.endMap false).apply parameter) (sub : CubeSub e f)
    (restricted : (input.lineType.family.total.restrict value sub).1 =
      (input.extent.endMap false).apply (input.exterior.restrict parameter sub)) :
    input.cap.family.total.restrict (input.projectLower parameter value named) sub =
      input.projectLower (input.exterior.restrict parameter sub) (input.lineType.family.total.restrict value sub) restricted :=
  (input.lowerToCap.value.natural (input.lowerLift.lift parameter value named) sub).trans
    (congrArg input.lowerToCap.value.apply (input.lowerLift.value_lift_natural parameter value named sub restricted))

private theorem projectLower_same {e : Nat} {first next : input.exterior.At e} {left right : input.lineType.family.total.At e}
    (parameters : first = next) (members : left = right)
    (leftAt : left.1 = (input.extent.endMap false).apply first)
    (rightAt : right.1 = (input.extent.endMap false).apply next) :
    input.projectLower first left leftAt = input.projectLower next right rightAt := by
  subst next right
  rfl

abbrev upperLift := input.lineType.family.reindexLift (input.extent.endMap true)

section Projection

variable {n : Nat} (base : input.cap.family.total.At n) (active : input.extent.asFace.holds base.1)
variable (point : LineFibrePoint input.lineType.kan (input.reversedAt (input.faceParameter base active))
  (input.embedLower base active))

private theorem sourceAt_upper : point.source.1 = (input.extent.endMap true).apply (input.faceParameter base active) :=
  point.sourceAt.trans (input.reversedAt_end (input.faceParameter base active) false)

private theorem pathAt_lower :
    point.path.1 = (input.extent.endMap false).apply (input.exterior.restrict (input.faceParameter base active) CubeSub.weaken) :=
  point.pathAt.trans
    ((congrArg (fun parameter => input.cylinder.restrict parameter CubeSub.weaken)
      (input.reversedAt_end (input.faceParameter base active) true)).trans
      ((input.extent.endMap false).natural (input.faceParameter base active) CubeSub.weaken))

def projectPiece : input.upperType.family.total.At n :=
  input.upperLift.lift (input.faceParameter base active) point.source (input.sourceAt_upper base active point)

theorem projectPiece_parameter : (input.projectPiece base active point).1 = input.faceParameter base active :=
  input.upperLift.lift_parameter (input.faceParameter base active) point.source (input.sourceAt_upper base active point)

theorem projectPiece_member : input.fromUpper.value.apply (input.projectPiece base active point) = point.source :=
  input.upperLift.lift_value _ _ _

def projectPath : input.cap.family.total.At (n+1) :=
  input.projectLower (input.exterior.restrict (input.faceParameter base active) CubeSub.weaken)
    point.path (input.pathAt_lower base active point)

theorem projectPath_parameter :
    (input.projectPath base active point).1 = (representable d).restrict base.1 CubeSub.weaken :=
  input.projectLower_at _ _ _

private theorem pathAt_end (upper : Bool) :
    (input.lineType.family.total.restrict point.path (CubeSub.close upper)).1 =
      (input.extent.endMap false).apply
        (input.exterior.restrict (input.exterior.restrict (input.faceParameter base active) CubeSub.weaken) (CubeSub.close upper)) :=
  ((congrArg (fun value => input.cylinder.restrict value (CubeSub.close upper))
    (input.pathAt_lower base active point))).trans
    ((input.extent.endMap false).natural (input.exterior.restrict (input.faceParameter base active) CubeSub.weaken) _)

theorem projectPath_lower :
    input.cap.family.total.restrict (input.projectPath base active point) (CubeSub.close false) = base := by
  refine (input.projectLower_natural _ _ _ _ (input.pathAt_end base active point false)).trans ?_
  exact (input.projectLower_same (restrict_weaken_close input.exterior (input.faceParameter base active) false)
    point.lower _ (input.embedLower_at base active)).trans (input.projectLower_embed base active)

theorem projectPath_upper :
    input.cap.family.total.restrict (input.projectPath base active point) (CubeSub.close true) =
      input.glueData.forward.apply (input.projectPiece base active point) := by
  let piece : input.glueData.Part.At n := input.projectPiece base active point
  let result := input.glueData.forward.apply piece
  have lives : input.extent.asFace.holds result.1 := by
    have coordinates : input.glueData.partOver.apply piece = result.1 := (input.glueData.over piece).symm
    exact coordinates ▸ input.glueData.supported piece
  have sameSite : input.faceParameter base active = input.faceParameter result lives := by
    apply Subtype.ext
    exact ((congrArg Subtype.val (input.projectPiece_parameter base active point)).symm).trans (input.glueData.over piece).symm
  have sameImage :
      input.lineType.kan.lineForward (input.reversedAt (input.faceParameter base active)) point.source point.sourceAt =
        input.transported piece := by
    have paramEq := congrArg input.reversedAt (input.projectPiece_parameter base active point).symm
    have memberEq := (input.projectPiece_member base active point).symm
    have compare {line next : input.cylinder.At (n+1)} {left right : input.lineType.family.total.At n}
        (sameLine : line = next) (sameMember : left = right)
        (leftAt : left.1 = input.cylinder.restrict line (CubeSub.close false))
        (rightAt : right.1 = input.cylinder.restrict next (CubeSub.close false)) :
        input.lineType.kan.lineForward line left leftAt = input.lineType.kan.lineForward next right rightAt := by
      subst next right
      rfl
    exact compare paramEq memberEq point.sourceAt
      ((input.upperMember_at piece).trans (restrict_reverseLine_close input.cylinder (input.extent.lineAt piece.1) false).symm)
  refine (input.projectLower_natural _ _ _ _ (input.pathAt_end base active point true)).trans ?_
  exact (input.projectLower_same ((restrict_weaken_close input.exterior (input.faceParameter base active) true).trans sameSite)
    (point.upper.trans (sameImage.trans (input.embedLower_forward piece lives).symm))
    _ (input.embedLower_at result lives)).trans (input.projectLower_embed result lives)

def fromLineFibrePoint : Data.FibrePoint (data := input.glueData) base where
  piece := input.projectPiece base active point
  path := input.projectPath base active point
  pathAt := input.projectPath_parameter base active point
  lower := input.projectPath_lower base active point
  upper := input.projectPath_upper base active point

theorem projectPiece_restrict {e : Nat} (sub : CubeSub n e)
    (after : input.extent.asFace.holds (input.cap.family.total.restrict base sub).1)
    (next : LineFibrePoint input.lineType.kan
      (input.reversedAt (input.faceParameter (input.cap.family.total.restrict base sub) after))
      (input.embedLower (input.cap.family.total.restrict base sub) after))
    (same : HEq (point.pull sub) next) :
    input.upperType.family.total.restrict (input.projectPiece base active point) sub =
      input.projectPiece (input.cap.family.total.restrict base sub) after next := by
  have line := input.reversedAt_natural (input.faceParameter base active) sub
  have target := input.embedLower_natural base sub active after
  have sourceEq := LineFibrePoint.source_heq line target same
  apply input.upperLift.ext
  · exact (input.upperType.family.projection.natural (input.projectPiece base active point) sub).symm.trans
      ((congrArg (fun parameter => input.exterior.restrict parameter sub)
        (input.projectPiece_parameter base active point)).trans
        (input.projectPiece_parameter (input.cap.family.total.restrict base sub) after next).symm)
  · exact (input.fromUpper.value.natural (input.projectPiece base active point) sub).symm.trans
      ((congrArg (fun member => input.lineType.family.total.restrict member sub)
        (input.projectPiece_member base active point)).trans
        (sourceEq.trans (input.projectPiece_member (input.cap.family.total.restrict base sub) after next).symm))

theorem projectPath_restrict {e : Nat} (sub : CubeSub n e)
    (after : input.extent.asFace.holds (input.cap.family.total.restrict base sub).1)
    (next : LineFibrePoint input.lineType.kan
      (input.reversedAt (input.faceParameter (input.cap.family.total.restrict base sub) after))
      (input.embedLower (input.cap.family.total.restrict base sub) after))
    (same : HEq (point.pull sub) next) :
    input.cap.family.total.restrict (input.projectPath base active point) sub.lift =
      input.projectPath (input.cap.family.total.restrict base sub) after next := by
  let parameter := input.faceParameter base active
  let atPath := input.exterior.restrict parameter CubeSub.weaken
  have restricted : (input.lineType.family.total.restrict point.path sub.lift).1 =
      (input.extent.endMap false).apply (input.exterior.restrict atPath sub.lift) :=
    (congrArg (fun name => input.cylinder.restrict name sub.lift) (input.pathAt_lower base active point)).trans
      ((input.extent.endMap false).natural atPath sub.lift)
  have line := input.reversedAt_natural parameter sub
  have target := input.embedLower_natural base sub active after
  refine (input.projectLower_natural atPath point.path (input.pathAt_lower base active point) sub.lift restricted).trans ?_
  exact input.projectLower_same (restrict_weaken_lift input.exterior parameter sub)
    (LineFibrePoint.path_heq line target same) _ (input.pathAt_lower (input.cap.family.total.restrict base sub) after next)

end Projection

section Extension

variable {n : Nat} (base : input.cap.family.total.At n) (active : input.extent.asFace.holds base.1)
variable {extent : Extent n} (allowed : Cofibrations.original.allows extent)
variable (boundary : Data.FibreBoundary (data := input.glueData) base extent)

def extendLine : LineFibrePoint input.lineType.kan (input.reversedAt (input.faceParameter base active))
    (input.embedLower base active) :=
  (input.toLineFibreBoundary base active boundary).extend (input.embedLower_targetAt base active) allowed

private theorem extend_congr {family : Presheaf.{u}} {context : Presheaf.{v}} {over : Map family context}
    {kan : Kan Cofibrations.original over} {line nextLine : context.At (e+1)} {cap nextCap : family.At e}
    {extent : Extent e} {left : LineFibreBoundary kan line cap extent} {right : LineFibreBoundary kan nextLine nextCap extent}
    (lines : line = nextLine) (members : cap = nextCap) (same : HEq left right)
    (leftAt : over.apply cap = context.restrict line (CubeSub.close true))
    (rightAt : over.apply nextCap = context.restrict nextLine (CubeSub.close true))
    (legal : Cofibrations.original.allows extent) :
    HEq (left.extend leftAt legal) (right.extend rightAt legal) := by
  subst nextLine nextCap
  cases same
  rfl

theorem extendLine_natural {e : Nat} (sub : CubeSub n e)
    (after : input.extent.asFace.holds (input.cap.family.total.restrict base sub).1) :
    HEq ((input.extendLine base active allowed boundary).pull sub)
      (input.extendLine (input.cap.family.total.restrict base sub) after (Cofibrations.original.pull allowed sub)
        (boundary.pull sub)) := by
  let original := input.toLineFibreBoundary base active boundary
  refine (heq_of_eq (original.extend_natural (input.embedLower_targetAt base active) allowed sub)).trans ?_
  exact extend_congr (input.reversedAt_natural (input.faceParameter base active) sub)
    (input.embedLower_natural base sub active after) (input.toLineFibreBoundary_pull base active boundary sub after)
    _ (input.embedLower_targetAt (input.cap.family.total.restrict base sub) after) _

theorem extendPiece_onSide {e : Nat} (sub : CubeSub n e) (visible : extent.holds sub) :
    input.upperType.family.total.restrict
      (input.projectPiece base active (input.extendLine base active allowed boundary)) sub =
      boundary.piece.value sub visible := by
  let point := input.extendLine base active allowed boundary
  let piece := input.projectPiece base active point
  apply input.upperLift.ext
  · exact (input.upperType.family.projection.natural piece sub).symm.trans
      ((congrArg (fun parameter => input.exterior.restrict parameter sub)
          (input.projectPiece_parameter base active point)).trans
        (input.pieceParameter base active boundary sub visible).symm)
  · exact (input.fromUpper.value.natural piece sub).symm.trans
      ((congrArg (fun value => input.lineType.family.total.restrict value sub)
          (input.projectPiece_member base active point)).trans
        ((input.toLineFibreBoundary base active boundary).extend_source_onSide
          (input.embedLower_targetAt base active) allowed sub visible))

theorem extendPath_onSide {e : Nat} (sub : CubeSub n e) (visible : extent.holds sub) :
    input.cap.family.total.restrict (input.projectPath base active (input.extendLine base active allowed boundary)) sub.lift =
      boundary.path.value sub visible := by
  let point := input.extendLine base active allowed boundary
  let parameter := input.faceParameter base active
  let atPath := input.exterior.restrict parameter CubeSub.weaken
  let given := boundary.path.value sub visible
  let givenActive := input.pathExposed base active boundary sub visible
  have restricted : (input.lineType.family.total.restrict point.path sub.lift).1 =
      (input.extent.endMap false).apply (input.exterior.restrict atPath sub.lift) :=
    (congrArg (fun name => input.cylinder.restrict name sub.lift) (input.pathAt_lower base active point)).trans
      ((input.extent.endMap false).natural atPath sub.lift)
  have site : input.exterior.restrict atPath sub.lift = input.faceParameter given givenActive := by
    refine (restrict_weaken_lift input.exterior parameter sub).trans ?_
    apply Subtype.ext
    exact ((representable d).compose base.1 sub CubeSub.weaken).trans (boundary.pathAt sub visible).symm
  refine (input.projectLower_natural atPath point.path (input.pathAt_lower base active point) sub.lift restricted).trans ?_
  exact (input.projectLower_same site ((input.toLineFibreBoundary base active boundary).extend_path_onSide
    (input.embedLower_targetAt base active) allowed sub visible) restricted (input.embedLower_at given givenActive)).trans
    (input.projectLower_embed given givenActive)

end Extension

/-- The actual reversed side gives the CCHM fibre-extension data for
    universe composition, with no extra extension hypothesis. -/
def fibreExtension : Data.FibreExtension (data := input.glueData) (cof := Cofibrations.original) where
  extend base _extent active allowed boundary :=
    input.fromLineFibrePoint base active (input.extendLine base active allowed boundary)
  pieceBoundary base _extent active allowed boundary sub visible :=
    input.extendPiece_onSide base active allowed boundary sub visible
  pathBoundary base _extent active allowed boundary sub visible :=
    input.extendPath_onSide base active allowed boundary sub visible
  pieceNatural base _extent active allowed boundary sub after :=
    input.projectPiece_restrict base active (input.extendLine base active allowed boundary) sub after _
      (input.extendLine_natural base active allowed boundary sub after)
  pathNatural base _extent active allowed boundary sub after :=
    input.projectPath_restrict base active (input.extendLine base active allowed boundary) sub after _
      (input.extendLine_natural base active allowed boundary sub after)

/-- The CCHM Glue output for the actual universe box. -/
def composeCode : RussellCode.{u} d :=
  input.normalizedGlueCode input.fibreExtension

theorem composeCode_onSide {e : Nat} (sub : CubeSub d e) (active : input.extent.holds sub) :
    russellUniverse.restrict input.composeCode sub = (input.side.endpoint true).value sub active :=
  input.normalizedGlueCode_onSide input.fibreExtension sub active

def pull {e : Nat} (sub : CubeSub d e) : CompositionInput.{u} e where
  cap := russellUniverse.restrict input.cap sub
  extent := input.extent.pull sub
  allowed := Cofibrations.original.pull input.allowed sub
  test next := input.test (sub.thenDo next)
  side := input.side.pull sub
  lower next active :=
    (input.lower (sub.thenDo next) active).trans (russellUniverse.compose input.cap sub next).symm

theorem composeCode_pull_full {e : Nat} (sub : CubeSub d e) (active : input.extent.holds sub) :
    russellUniverse.restrict input.composeCode sub = (input.pull sub).composeCode := by
  have exposed : (input.pull sub).extent.holds CubeSub.identity := by
    change input.extent.holds (sub.thenDo CubeSub.identity)
    rw [cube_right_identity]
    exact active
  have readback : ((input.pull sub).side.endpoint true).value CubeSub.identity exposed =
      (input.side.endpoint true).value sub active :=
    congrArg (fun code => russellUniverse.restrict code (CubeSub.close true))
      (input.side.value_congr (cube_right_identity sub) exposed active)
  exact (input.composeCode_onSide sub active).trans (readback.symm.trans
    (((input.pull sub).composeCode_onSide CubeSub.identity exposed).symm.trans
      (russellUniverse.identity (input.pull sub).composeCode)))

end NatCubical.Glue.Sections.Russell.CompositionInput
