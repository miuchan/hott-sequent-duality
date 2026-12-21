import CubicalSignatureNativeRelativeReverseConcatenation
import CubicalSignatureNativeTorusSquarePostcomposition
import CubicalSignatureAlgebraMapPathComposition

namespace NatCubical.Glue.Sections.SignatureNativeTorusCells.BasedSquare

open BoundSides (CubeSub)
open SquareAxes

universe u v

variable {E : Presheaf.{u}} {A : Presheaf.{v}} (over : Map E A)

private def basedLoops : PathLine E over where
  line point := A.restrict (over.apply point) CubeSub.weaken
  natural point sub := (restrict_weaken_lift A (over.apply point) sub).trans
    (congrArg (fun q => A.restrict q CubeSub.weaken) (over.natural point sub))
  endpoint _ := Map.identityMap E
  endpoint_at side point := (restrict_weaken_close A (over.apply point) side).symm

private abbrev loopSpace := (basedLoops over).displayed.total

variable {over} {d : Nat} {parameter : A.At d} {point : E.At d} {a b c : E.At (d+1)}
  (pointAt : over.apply point = parameter)

private def encode (square : BasedSquare over parameter point a b) : (loopSpace over).At (d+1) where
  fst := E.restrict point CubeSub.weaken
  snd := {
    value := E.restrict square.value (swapFresh d)
    atLine := by
      change over.apply (E.restrict square.value (swapFresh d)) =
        A.restrict (over.apply (E.restrict point CubeSub.weaken)) CubeSub.weaken
      rw [← over.natural, square.atBase, A.compose, dropBoth_swap, ← over.natural, pointAt, A.compose]
    endpoint side := by
      change E.restrict (E.restrict square.value (swapFresh d)) (CubeSub.close side) = E.restrict point CubeSub.weaken
      exact (E.compose _ _ _).trans ((congrArg (E.restrict square.value) (swap_close d side)).trans (square.side side)) }

private theorem encode_at (square : BasedSquare over parameter point a b) :
    (basedLoops over).displayed.projection.apply (encode pointAt square) = E.restrict point CubeSub.weaken := rfl

private theorem encode_edge (square : BasedSquare over parameter point a b) (side : Bool) :
    ((loopSpace over).restrict (encode pointAt square) (CubeSub.close side)).2.value = if side then b else a := by
  change E.restrict (E.restrict square.value (swapFresh d)) (CubeSub.close side).lift = _
  rw [E.compose, swap_close_lift]
  cases side
  · exact square.lower
  · exact square.upper

variable (left : BasedSquare over parameter point a b) (right : BasedSquare over parameter point b c)

private theorem encode_join : (loopSpace over).restrict (encode pointAt left) (CubeSub.close true) =
    (loopSpace over).restrict (encode pointAt right) (CubeSub.close false) := by
  have same := (restrict_weaken_close E point true).trans (restrict_weaken_close E point false).symm
  exact Sigma.ext same (PathLine.Member.heq_value same
    ((encode_edge pointAt left true).trans (encode_edge pointAt right false).symm))

private abbrev chartBox := Kan.concatenateBox point (encode pointAt left) (encode pointAt right)
  (encode_at pointAt left) (encode_at pointAt right) (encode_join pointAt left right)

private abbrev assembled := (basedLoops over).compositionBox (chartBox pointAt left right).box

private theorem swap_onK (side : Bool) {e : Nat} (sub : CubeSub ((d+1)+1) e) :
    (onK d side).holds ((swapFresh d).thenDo sub) ↔ (onJ d side).holds sub :=
  (Extent.newest_holds _ _).trans (Extent.newest_holds _ _).symm

private theorem swap_onJ (side : Bool) {e : Nat} (sub : CubeSub ((d+1)+1) e) :
    (onJ d side).holds ((swapFresh d).thenDo sub) ↔ (onK d side).holds sub :=
  (Extent.newest_holds _ _).trans (Extent.newest_holds _ _).symm

private theorem swap_extent : ((assembled pointAt left right).pull (swapFresh d)).extent = (pasteBox left right).box.extent := by
  apply Extent.ext_holds
  intro e sub
  change ((onK d false).holds ((swapFresh d).thenDo sub) ∨ (onK d true).holds ((swapFresh d).thenDo sub)) ∨
    ((onJ d false).holds ((swapFresh d).thenDo sub) ∨ (onJ d true).holds ((swapFresh d).thenDo sub)) ↔
    ((onK d false).holds sub ∨ (onK d true).holds sub) ∨ ((onJ d false).holds sub ∨ (onJ d true).holds sub)
  rw [swap_onK, swap_onK, swap_onJ, swap_onJ, or_comm]


private theorem swap_twice (d : Nat) : (swapFresh d).thenDo (swapFresh d) = CubeSub.identity := by
  funext axis
  exact Fin.cases rfl (Fin.cases rfl (fun _ => rfl)) axis

private theorem swap_cap : ((assembled pointAt left right).pull (swapFresh d)).cap = (pasteBox left right).cap := by
  change E.restrict (E.restrict left.value (swapFresh d)) (swapFresh d) = left.value
  rw [E.compose, swap_twice, E.identity]

private theorem swap_parameter : ((assembled pointAt left right).pull (swapFresh d)).parameter =
    (pasteBox left right).box.parameter := by
  change A.restrict (A.restrict (A.restrict (over.apply (E.restrict (E.restrict point CubeSub.weaken) CubeSub.weaken.lift))
      CubeSub.weaken) (swapFresh (d+1))) (swapFresh d).lift =
    A.restrict (A.restrict parameter CubeSub.weaken) (dropBoth d).lift
  rw [← over.natural (E.restrict point CubeSub.weaken), ← over.natural point, pointAt]
  simp only [A.compose]
  exact congrArg (A.restrict parameter) (by funext axis; rfl)

private theorem endpointK (side : Bool) : (onK d side).holds (CubeSub.close side) := Extent.newest_close_active (d+1) side

private theorem boxSideAtEnd (side : Bool) :
    let box := chartBox pointAt left right
    let visible : box.box.extent.holds (CubeSub.close side) := by
      cases side
      · exact .inl (Extent.newest_close_active d false)
      · exact .inr (Extent.newest_close_active d true)
    box.box.side.value (CubeSub.close side) visible = box.walls side := by
  intro box visible
  cases side with
  | false =>
    change box.side.value (CubeSub.close false) (.inl (Extent.newest_close_active d false)) = box.walls false
    rw [box.side_zero _ (Extent.newest_close_active d false)]
    change (loopSpace over).restrict (box.walls false) (CubeSub.weaken.thenDo (CubeSub.close false)).lift = _
    rw [weaken_close, cube_lift_identity, (loopSpace over).identity]
  | true =>
    change box.side.value (CubeSub.close true) (.inr (Extent.newest_close_active d true)) = box.walls true
    rw [box.side_one _ (Extent.newest_close_active d true)]
    change (loopSpace over).restrict (box.walls true) (CubeSub.weaken.thenDo (CubeSub.close true)).lift = _
    rw [weaken_close, cube_lift_identity, (loopSpace over).identity]

private theorem wall_member_value (side : Bool) : ((chartBox pointAt left right).walls side).2.value =
    E.restrict ((pasteBox left right).wallsK side) (swapFresh d) := by
  cases side with
  | false =>
    have endRead : E.restrict left.value (CubeSub.close false) = a := left.lower
    change E.restrict ((loopSpace over).restrict (encode pointAt left) (CubeSub.close false)).2.value CubeSub.weaken.lift =
      E.restrict (E.restrict (E.restrict left.value (CubeSub.close false)) CubeSub.weaken) (swapFresh d)
    rw [encode_edge, endRead, E.compose]
    exact congrArg (E.restrict a) (by funext axis; exact Fin.cases rfl (fun _ => rfl) axis)
  | true => rfl

private theorem swap_wall_k (side : Bool)
    (visible : ((assembled pointAt left right).pull (swapFresh d)).extent.holds (CubeSub.close side)) :
    ((assembled pointAt left right).pull (swapFresh d)).side.value (CubeSub.close side) visible =
      (pasteBox left right).wallsK side := by
  let raw := (swapFresh d).thenDo (CubeSub.close side)
  let box := chartBox pointAt left right
  let endpoint : box.box.extent.holds (CubeSub.close side) := by
    cases side
    · exact .inl (Extent.newest_close_active d false)
    · exact .inr (Extent.newest_close_active d true)
  have exterior : exteriorMap raw = (CubeSub.close side).thenDo CubeSub.weaken := by
    cases side <;> funext axis <;> exact Fin.cases rfl (fun _ => rfl) axis
  have rawFace : (box.box.extent.pull CubeSub.weaken).holds raw := by
    change box.box.extent.holds (exteriorMap raw)
    rw [exterior]
    exact box.box.extent.stable endpoint CubeSub.weaken
  change (assembled pointAt left right).side.value raw visible = _
  rw [(basedLoops over).compositionBox_side_atGiven box.box raw rawFace visible]
  have original := (box.box.side.value_congr exterior rawFace (box.box.extent.stable endpoint CubeSub.weaken)).trans
    (box.box.side.natural (CubeSub.close side) CubeSub.weaken endpoint _).symm
  have wall := original.trans (congrArg (fun item => (loopSpace over).restrict item CubeSub.weaken.lift)
    (boxSideAtEnd pointAt left right side))
  rw [wall]
  change E.restrict (E.restrict (box.walls side).2.value CubeSub.weaken.lift.lift) (FibreAxes.specializePath (raw 0)) = _
  rw [wall_member_value, E.compose, E.compose]
  have specialized : (CubeSub.weaken : CubeSub d (d+1)).lift.lift.thenDo (FibreAxes.specializePath (raw 0)) = swapFresh d := by
    cases side <;> funext axis <;> exact Fin.cases rfl (Fin.cases rfl (fun _ => rfl)) axis
  rw [specialized, swap_twice, E.identity]

private theorem swap_wall_j (side : Bool)
    (visible : ((assembled pointAt left right).pull (swapFresh d)).extent.holds (closeJ d side)) :
    ((assembled pointAt left right).pull (swapFresh d)).side.value (closeJ d side) visible =
      (pasteBox left right).wallsJ side := by
  let raw := (swapFresh d).thenDo (closeJ d side)
  have rawFace : (Extent.newest (d+1) side).holds raw := (swap_onK side (closeJ d side)).mpr (onJ_close d side)
  change (assembled pointAt left right).side.value raw visible = _
  rw [(basedLoops over).compositionBox_side_atEndpoint (chartBox pointAt left right).box side raw rawFace visible]
  have exterior : exteriorMap raw = CubeSub.identity := by
    change CubeSub.weaken.thenDo ((swapFresh d).thenDo (closeJ d side)) = CubeSub.identity
    rw [swap_close_lift d side, weaken_close]
  rw [exterior, cube_lift_identity, E.identity]
  have edge : E.restrict left.value (closeJ d side) = E.restrict point CubeSub.weaken := left.side side
  change E.restrict (E.restrict point CubeSub.weaken) CubeSub.weaken.lift =
    E.restrict (E.restrict left.value (closeJ d side)) CubeSub.weaken
  rw [edge, E.compose, E.compose]
  rfl

private theorem restriction_from_face {e : Nat} (box : Box over ((d+1)+1))
    (sub : CubeSub ((d+1)+1) e) (visible : box.extent.holds sub)
    (cut : CubeSub ((d+1)+1) (d+1)) (active : box.extent.holds cut) (projection : CubeSub (d+1) e)
    (same : CubeEquivalent (cut.thenDo projection) sub) :
    box.side.value sub visible = E.restrict (box.side.value cut active) projection.lift :=
  (box.side.congruent same.symm visible (box.extent.stable active projection)).trans
    (box.side.natural cut projection active (box.extent.stable active projection)).symm

private theorem assembled_eq : ((assembled pointAt left right).pull (swapFresh d)) = (pasteBox left right).box := by
  apply Box.ext_components (swap_parameter pointAt left right) (swap_extent pointAt left right) (swap_cap pointAt left right)
  intro e sub visible native
  let source := (assembled pointAt left right).pull (swapFresh d)
  let target := pasteBox left right
  have k (side : Bool) (active : (onK d side).holds sub) :
      source.side.value sub visible = target.box.side.value sub native := by
    have cut : source.extent.holds (CubeSub.close side) := by
      rw [swap_extent pointAt left right]
      have endpoint := endpointK (d := d) side
      cases side
      · exact .inl (.inl endpoint)
      · exact .inl (.inr endpoint)
    exact (restriction_from_face source sub visible _ cut _ (Extent.factor_newest side sub active)).trans
      ((congrArg (fun value => E.restrict value ((dropK d).thenDo sub).lift) (swap_wall_k pointAt left right side cut)).trans
        (target.side_k side sub active native).symm)
  have j (side : Bool) (active : (onJ d side).holds sub) :
      source.side.value sub visible = target.box.side.value sub native := by
    have cut : source.extent.holds (closeJ d side) := by
      rw [swap_extent pointAt left right]
      have endpoint := onJ_close d side
      cases side
      · exact .inr (.inl endpoint)
      · exact .inr (.inr endpoint)
    exact (restriction_from_face source sub visible _ cut _ (factorJ side sub active)).trans
      ((congrArg (fun value => E.restrict value ((dropJ d).thenDo sub).lift) (swap_wall_j pointAt left right side cut)).trans
        (target.side_j side sub active native).symm)
  rcases native with (lo | hi) | (lo | hi)
  · exact k false lo
  · exact k true hi
  · exact j false lo
  · exact j true hi

variable (kan : Kan Cofibrations.original over)
private abbrev loopKan := (basedLoops over).kan kan

private theorem encode_paste : encode pointAt (thenDo kan left right) =
    (loopKan kan).concatenate point (encode pointAt left) (encode pointAt right)
      (encode_at pointAt left) (encode_at pointAt right) (encode_join pointAt left right) := by
  have base : E.restrict point CubeSub.weaken = (chartBox pointAt left right).box.upper := by
    change E.restrict point CubeSub.weaken = E.restrict (E.restrict (E.restrict point CubeSub.weaken)
      CubeSub.weaken.lift) (CubeSub.close true)
    exact (congrArg (fun q => E.restrict q CubeSub.weaken) (restrict_weaken_close E point true)).symm.trans
      (Box.end_restrict (E.restrict point CubeSub.weaken) CubeSub.weaken true)
  refine Sigma.ext base (PathLine.Member.heq_value base ?_)
  let box := chartBox pointAt left right
  let allowed := (basedLoops over).compositionBox_allowed box.box box.allowed
  change E.restrict (thenDo kan left right).value (swapFresh d) = kan.compose (assembled pointAt left right) allowed
  rw [← pasteBox_composite left right kan]
  have read : E.restrict (kan.compose (assembled pointAt left right) allowed) (swapFresh d) = (pasteBox left right).composite kan :=
    (kan.natural _ _ (swapFresh d)).trans (kan.compose_equal (assembled_eq pointAt left right) _ _)
  rw [← read, E.compose, swap_twice, E.identity]

private theorem concat_values {E : Presheaf.{u}} {A : Presheaf.{v}} {over : Map E A}
    (kan : Kan Cofibrations.original over) {point : A.At d} {first next first' next' : E.At (d+1)}
    {firstAt : over.apply first = A.restrict point CubeSub.weaken}
    {nextAt : over.apply next = A.restrict point CubeSub.weaken}
    {firstAt' : over.apply first' = A.restrict point CubeSub.weaken}
    {nextAt' : over.apply next' = A.restrict point CubeSub.weaken}
    {join : E.restrict first (CubeSub.close true) = E.restrict next (CubeSub.close false)}
    {join' : E.restrict first' (CubeSub.close true) = E.restrict next' (CubeSub.close false)}
    (firstEq : first = first') (nextEq : next = next') :
    kan.concatenate point first next firstAt nextAt join = kan.concatenate point first' next' firstAt' nextAt' join' := by
  cases firstEq
  cases nextEq
  rfl

variable {finish : E.At (d+1)} (last : BasedSquare over parameter point c finish)

private abbrev loopAssociator := (loopKan kan).concatenateAssociator point (encode pointAt left) (encode pointAt right)
  (encode pointAt last) (encode_at pointAt left) (encode_at pointAt right) (encode_at pointAt last)
  (encode_join pointAt left right) (encode_join pointAt right last)

private theorem bracket_right :
    Kan.rightBracket (loopKan kan) point (encode pointAt left) (encode pointAt right) (encode pointAt last)
      (encode_at pointAt left) (encode_at pointAt right) (encode_at pointAt last)
      (encode_join pointAt left right) (encode_join pointAt right last) =
      encode pointAt (thenDo kan left (thenDo kan right last)) :=
  (concat_values (loopKan kan) rfl (encode_paste pointAt right last kan).symm).trans
    (encode_paste pointAt left (thenDo kan right last) kan).symm

private theorem bracket_left :
    Kan.leftBracket (loopKan kan) point (encode pointAt left) (encode pointAt right) (encode pointAt last)
      (encode_at pointAt left) (encode_at pointAt right) (encode_at pointAt last)
      (encode_join pointAt left right) (encode_join pointAt right last) =
      encode pointAt (thenDo kan (thenDo kan left right) last) :=
  (concat_values (loopKan kan) (encode_paste pointAt left right kan).symm rfl).trans
    (encode_paste pointAt (thenDo kan left right) last kan).symm

private theorem raw_base : (loopAssociator pointAt left right kan last).1 = E.restrict point (dropBoth d) :=
  (loopKan kan).concatenateAssociator_at point (encode pointAt left) (encode pointAt right) (encode pointAt last)
    (encode_at pointAt left) (encode_at pointAt right) (encode_at pointAt last)
    (encode_join pointAt left right) (encode_join pointAt right last)

private abbrev associateAxes (d : Nat) : CubeSub (((d+1)+1)+1) (((d+1)+1)+1) :=
  (swapFresh d).lift.thenDo (swapFresh (d+1))

private theorem axes_time (d : Nat) (side : Bool) :
    (associateAxes d).thenDo (CubeSub.close side).lift.lift = (CubeSub.close side).lift.thenDo (swapFresh d) := by
  cases side <;> funext axis <;> exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))) axis

private theorem axes_k (d : Nat) (side : Bool) :
    (associateAxes d).thenDo (CubeSub.close side) = (closeJ d side).lift := by
  cases side <;> funext axis <;> exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))) axis

private theorem axes_j (d : Nat) (side : Bool) :
    (associateAxes d).thenDo (closeJ (d+1) side) = (CubeSub.close side).thenDo (swapFresh d) := by
  cases side <;> funext axis <;> exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))) axis

private theorem axes_natural {d e : Nat} (sub : CubeSub d e) :
    (associateAxes d).thenDo sub.lift.lift.lift = sub.lift.lift.lift.thenDo (associateAxes e) := by
  have inner : (swapFresh d).lift.thenDo sub.lift.lift.lift = sub.lift.lift.lift.thenDo (swapFresh e).lift :=
    (CubeSub.lift_compose (swapFresh d) sub.lift.lift).trans
      ((congrArg CubeSub.lift (swap_lift_lift sub)).trans (CubeSub.lift_compose sub.lift.lift (swapFresh e)).symm)
  exact (cube_compose _ _ _).trans ((congrArg (swapFresh d).lift.thenDo (swap_lift_lift sub.lift)).trans
    ((cube_compose _ _ _).symm.trans
      ((congrArg (fun chunk => chunk.thenDo (swapFresh (e+1))) inner).trans (cube_compose _ _ _))))

private abbrev associateValue := E.restrict (loopAssociator pointAt left right kan last).2.value (associateAxes d)

private theorem associateEdge (side : Bool) : E.restrict (associateValue pointAt left right kan last) (CubeSub.close side) =
    E.restrict (if side then finish else a) CubeSub.weaken.lift := by
  have fixed := (loopKan kan).concatenateAssociator_fixed point (encode pointAt left) (encode pointAt right) (encode pointAt last)
    (encode_at pointAt left) (encode_at pointAt right) (encode_at pointAt last)
    (encode_join pointAt left right) (encode_join pointAt right last) side
  unfold associateValue
  rw [E.compose, axes_k]
  have face := congrArg (fun member : (loopSpace over).At (d+1) => member.2.value) fixed
  cases side with
  | false =>
    change E.restrict (loopAssociator pointAt left right kan last).2.value (closeJ d false).lift =
      E.restrict ((loopSpace over).restrict (encode pointAt left) (CubeSub.close false)).2.value CubeSub.weaken.lift at face
    exact face.trans (congrArg (fun line => E.restrict line CubeSub.weaken.lift) (encode_edge pointAt left false))
  | true =>
    change E.restrict (loopAssociator pointAt left right kan last).2.value (closeJ d true).lift =
      E.restrict ((loopSpace over).restrict (encode pointAt last) (CubeSub.close true)).2.value CubeSub.weaken.lift at face
    exact face.trans (congrArg (fun line => E.restrict line CubeSub.weaken.lift) (encode_edge pointAt last true))

/-- The relative associator in the exact based-loop chart, read with
    the new comparison direction as the newest exterior variable. -/
def associator : BasedSquare over (A.restrict parameter CubeSub.weaken) (E.restrict point CubeSub.weaken)
    (E.restrict a CubeSub.weaken.lift) (E.restrict finish CubeSub.weaken.lift) where
  value := associateValue pointAt left right kan last
  atBase := by
    let shape := loopAssociator pointAt left right kan last
    have named : over.apply shape.2.value = A.restrict (over.apply shape.1) CubeSub.weaken := shape.2.atLine
    change over.apply (E.restrict shape.2.value (associateAxes d)) =
      A.restrict (A.restrict parameter CubeSub.weaken) (dropBoth (d+1))
    rw [← over.natural, named, raw_base pointAt left right kan last, ← over.natural, pointAt]
    simp only [A.compose]
    exact congrArg (A.restrict parameter) (by funext axis; rfl)
  lower := associateEdge pointAt left right kan last false
  upper := associateEdge pointAt left right kan last true
  side side := by
    let shape := loopAssociator pointAt left right kan last
    have named : E.restrict shape.2.value (CubeSub.close side) = shape.1 := shape.2.endpoint side
    change E.restrict (E.restrict shape.2.value (associateAxes d)) (closeJ (d+1) side) =
      E.restrict (E.restrict point CubeSub.weaken) CubeSub.weaken
    rw [E.compose, axes_j, ← E.compose, named, raw_base pointAt left right kan last, E.compose, dropBoth_swap, E.compose]

theorem associator_face (side : Bool) :
    E.restrict (associator pointAt left right kan last).value (CubeSub.close side).lift.lift =
      if side then (thenDo kan (thenDo kan left right) last).value else (thenDo kan left (thenDo kan right last)).value := by
  change E.restrict (E.restrict (loopAssociator pointAt left right kan last).2.value (associateAxes d))
    (CubeSub.close side).lift.lift = _
  rw [E.compose, axes_time, ← E.compose]
  cases side with
  | false =>
    have chosen := (loopKan kan).concatenateAssociator_zero point (encode pointAt left) (encode pointAt right) (encode pointAt last)
      (encode_at pointAt left) (encode_at pointAt right) (encode_at pointAt last)
      (encode_join pointAt left right) (encode_join pointAt right last)
    have exactRead := chosen.trans (bracket_right pointAt left right kan last)
    change E.restrict ((loopSpace over).restrict (loopAssociator pointAt left right kan last) (CubeSub.close false)).2.value (swapFresh d) = _
    rw [exactRead]
    change E.restrict (E.restrict (thenDo kan left (thenDo kan right last)).value (swapFresh d)) (swapFresh d) = _
    rw [E.compose, swap_twice, E.identity]
    rfl
  | true =>
    have chosen := (loopKan kan).concatenateAssociator_one point (encode pointAt left) (encode pointAt right) (encode pointAt last)
      (encode_at pointAt left) (encode_at pointAt right) (encode_at pointAt last)
      (encode_join pointAt left right) (encode_join pointAt right last)
    have exactRead := chosen.trans (bracket_left pointAt left right kan last)
    change E.restrict ((loopSpace over).restrict (loopAssociator pointAt left right kan last) (CubeSub.close true)).2.value (swapFresh d) = _
    rw [exactRead]
    change E.restrict (E.restrict (thenDo kan (thenDo kan left right) last).value (swapFresh d)) (swapFresh d) = _
    rw [E.compose, swap_twice, E.identity]
    rfl

section Pull

variable {e : Nat} (sub : CubeSub d e) {newPoint : E.At e} {newBase : A.At e}
  (newAt : over.apply newPoint = newBase) (pointEq : E.restrict point sub = newPoint)

include pointEq in
private theorem encode_pull {a' b' : E.At (e+1)} (old : BasedSquare over parameter point a b)
    (new : BasedSquare over newBase newPoint a' b') (reads : E.restrict old.value sub.lift.lift = new.value) :
    (loopSpace over).restrict (encode pointAt old) sub.lift = encode newAt new := by
  have base : E.restrict (E.restrict point CubeSub.weaken) sub.lift = E.restrict newPoint CubeSub.weaken :=
    (restrict_weaken_lift E point sub).trans (congrArg (fun p => E.restrict p CubeSub.weaken) pointEq)
  refine Sigma.ext base (PathLine.Member.heq_value base ?_)
  change E.restrict (E.restrict old.value (swapFresh d)) sub.lift.lift = E.restrict new.value (swapFresh e)
  rw [E.compose, swap_lift_lift, ← E.compose, reads]

variable {a' b' c' finish' : E.At (e+1)}
  (left' : BasedSquare over newBase newPoint a' b') (right' : BasedSquare over newBase newPoint b' c')
  (last' : BasedSquare over newBase newPoint c' finish')
  (leftEq : E.restrict left.value sub.lift.lift = left'.value)
  (rightEq : E.restrict right.value sub.lift.lift = right'.value)
  (lastEq : E.restrict last.value sub.lift.lift = last'.value)

include pointEq leftEq rightEq lastEq in
theorem associator_natural : E.restrict (associator pointAt left right kan last).value sub.lift.lift.lift =
    (associator newAt left' right' kan last').value := by
  have reads : (loopSpace over).restrict (loopAssociator pointAt left right kan last) sub.lift.lift =
      loopAssociator newAt left' right' kan last' :=
    (loopKan kan).concatenateAssociator_natural sub pointEq
      (encode_pull pointAt sub newAt pointEq left left' leftEq)
      (encode_pull pointAt sub newAt pointEq right right' rightEq)
      (encode_pull pointAt sub newAt pointEq last last' lastEq)
  change E.restrict (E.restrict (loopAssociator pointAt left right kan last).2.value (associateAxes d)) sub.lift.lift.lift =
    E.restrict (loopAssociator newAt left' right' kan last').2.value (associateAxes e)
  rw [E.compose, axes_natural, ← E.compose]
  exact congrArg (fun member : (loopSpace over).At ((e+1)+1) => E.restrict member.2.value (associateAxes e)) reads

end Pull
section Reversal

private theorem encode_reverse (square : BasedSquare over parameter point a b) :
    encode pointAt square.reverse = (loopSpace over).restrict (encode pointAt square) (reverseLineSub d) := by
  have same : E.restrict point CubeSub.weaken = E.restrict (E.restrict point CubeSub.weaken) (reverseLineSub d) := by
    rw [E.compose, reverseLine_weaken]
  apply Sigma.ext same
  apply PathLine.Member.heq_value same
  change E.restrict (E.restrict square.value (reverseLineSub (d+1))) (swapFresh d) =
    E.restrict (E.restrict square.value (swapFresh d)) (reverseLineSub d).lift
  rw [E.compose, E.compose]
  exact congrArg (E.restrict square.value) (by funext axis; exact Fin.cases rfl (Fin.cases rfl (fun _ => rfl)) axis)

private abbrev loopReversal := (loopKan kan).concatenateReverse
  (encode_at pointAt left) (encode_at pointAt right) (encode_join pointAt left right)

private theorem reversed_bracket :
    (loopSpace over).restrict (loopReversal pointAt left right kan) (CubeSub.close false) =
      encode pointAt (thenDo kan right.reverse left.reverse) :=
  ((loopKan kan).concatenateReverse_zero (encode_at pointAt left) (encode_at pointAt right) (encode_join pointAt left right)).trans
    ((concat_values (loopKan kan) (encode_reverse pointAt right).symm (encode_reverse pointAt left).symm).trans
      (encode_paste pointAt right.reverse left.reverse kan).symm)

private theorem reversed_paste :
    (loopSpace over).restrict (loopReversal pointAt left right kan) (CubeSub.close true) =
      encode pointAt (thenDo kan left right).reverse :=
  ((loopKan kan).concatenateReverse_one (encode_at pointAt left) (encode_at pointAt right) (encode_join pointAt left right)).trans
    ((congrArg (fun path => (loopSpace over).restrict path (reverseLineSub d)) (encode_paste pointAt left right kan).symm).trans
      (encode_reverse pointAt (thenDo kan left right)).symm)

private theorem reversed_base : (loopReversal pointAt left right kan).1 = E.restrict point (dropBoth d) :=
  (loopKan kan).concatenateReverse_at (encode_at pointAt left) (encode_at pointAt right) (encode_join pointAt left right)

private abbrev reversalValue := E.restrict (loopReversal pointAt left right kan).2.value (associateAxes d)

private theorem reversalEdge (side : Bool) : E.restrict (reversalValue pointAt left right kan) (CubeSub.close side) =
    E.restrict (if side then a else c) CubeSub.weaken.lift := by
  have fixed := (loopKan kan).concatenateReverse_fixed (encode_at pointAt left) (encode_at pointAt right)
    (encode_join pointAt left right) side
  unfold reversalValue
  rw [E.compose, axes_k]
  have face := congrArg (fun member : (loopSpace over).At (d+1) => member.2.value) fixed
  cases side with
  | false =>
    change E.restrict (loopReversal pointAt left right kan).2.value (closeJ d false).lift =
      E.restrict ((loopSpace over).restrict (encode pointAt right) (CubeSub.close true)).2.value CubeSub.weaken.lift at face
    exact face.trans (congrArg (fun line => E.restrict line CubeSub.weaken.lift) (encode_edge pointAt right true))
  | true =>
    change E.restrict (loopReversal pointAt left right kan).2.value (closeJ d true).lift =
      E.restrict ((loopSpace over).restrict (encode pointAt left) (CubeSub.close false)).2.value CubeSub.weaken.lift at face
    exact face.trans (congrArg (fun line => E.restrict line CubeSub.weaken.lift) (encode_edge pointAt left false))

/-- Compare the paste of the reversed factors with the reverse of the
    chosen paste, fixing the original point and both free edges. -/
def reversal : BasedSquare over (A.restrict parameter CubeSub.weaken) (E.restrict point CubeSub.weaken)
    (E.restrict c CubeSub.weaken.lift) (E.restrict a CubeSub.weaken.lift) where
  value := reversalValue pointAt left right kan
  atBase := by
    let shape := loopReversal pointAt left right kan
    have named : over.apply shape.2.value = A.restrict (over.apply shape.1) CubeSub.weaken := shape.2.atLine
    change over.apply (E.restrict shape.2.value (associateAxes d)) =
      A.restrict (A.restrict parameter CubeSub.weaken) (dropBoth (d+1))
    rw [← over.natural, named, reversed_base pointAt left right kan, ← over.natural, pointAt]
    simp only [A.compose]
    exact congrArg (A.restrict parameter) (by funext axis; rfl)
  lower := reversalEdge pointAt left right kan false
  upper := reversalEdge pointAt left right kan true
  side side := by
    let shape := loopReversal pointAt left right kan
    have named : E.restrict shape.2.value (CubeSub.close side) = shape.1 := shape.2.endpoint side
    change E.restrict (E.restrict shape.2.value (associateAxes d)) (closeJ (d+1) side) =
      E.restrict (E.restrict point CubeSub.weaken) CubeSub.weaken
    rw [E.compose, axes_j, ← E.compose, named, reversed_base pointAt left right kan, E.compose, dropBoth_swap, E.compose]

theorem reversal_face (side : Bool) :
    E.restrict (reversal pointAt left right kan).value (CubeSub.close side).lift.lift =
      if side then (thenDo kan left right).reverse.value else (thenDo kan right.reverse left.reverse).value := by
  change E.restrict (E.restrict (loopReversal pointAt left right kan).2.value (associateAxes d))
    (CubeSub.close side).lift.lift = _
  rw [E.compose, axes_time, ← E.compose]
  cases side with
  | false =>
    change E.restrict ((loopSpace over).restrict (loopReversal pointAt left right kan) (CubeSub.close false)).2.value (swapFresh d) = _
    rw [reversed_bracket pointAt left right kan]
    change E.restrict (E.restrict (thenDo kan right.reverse left.reverse).value (swapFresh d)) (swapFresh d) = _
    rw [E.compose, swap_twice, E.identity]
    rfl
  | true =>
    change E.restrict ((loopSpace over).restrict (loopReversal pointAt left right kan) (CubeSub.close true)).2.value (swapFresh d) = _
    rw [reversed_paste pointAt left right kan]
    change E.restrict (E.restrict (thenDo kan left right).reverse.value (swapFresh d)) (swapFresh d) = _
    rw [E.compose, swap_twice, E.identity]
    rfl

variable {e : Nat} (sub : CubeSub d e) {newPoint : E.At e} {newBase : A.At e}
  (newAt : over.apply newPoint = newBase) (pointEq : E.restrict point sub = newPoint)
  {a' b' c' : E.At (e+1)} (left' : BasedSquare over newBase newPoint a' b') (right' : BasedSquare over newBase newPoint b' c')
  (leftEq : E.restrict left.value sub.lift.lift = left'.value) (rightEq : E.restrict right.value sub.lift.lift = right'.value)

include pointEq leftEq rightEq in
theorem reversal_natural : E.restrict (reversal pointAt left right kan).value sub.lift.lift.lift =
    (reversal newAt left' right' kan).value := by
  have reads : (loopSpace over).restrict (loopReversal pointAt left right kan) sub.lift.lift = loopReversal newAt left' right' kan :=
    (loopKan kan).concatenateReverse_natural (encode_at pointAt left) (encode_at pointAt right) (encode_join pointAt left right)
      sub pointEq (encode_pull pointAt sub newAt pointEq left left' leftEq) (encode_pull pointAt sub newAt pointEq right right' rightEq)
  change E.restrict (E.restrict (loopReversal pointAt left right kan).2.value (associateAxes d)) sub.lift.lift.lift =
    E.restrict (loopReversal newAt left' right' kan).2.value (associateAxes e)
  rw [E.compose, axes_natural, ← E.compose]
  exact congrArg (fun member : (loopSpace over).At ((e+1)+1) => E.restrict member.2.value (associateAxes e)) reads

end Reversal
end NatCubical.Glue.Sections.SignatureNativeTorusCells.BasedSquare
