import CubicalSignatureParameterizedMapLines
import CubicalSignatureAlgebraMapPathPostcomposition
import CubicalSignatureFixedMapCoherence

namespace NatCubical.Glue.Sections.Kan

open BoundSides (CubeSub)

universe u v

variable {small large output : Presheaf.{u}} {smallBase largeBase outputBase : Presheaf.{v}}
  {smallOver : Map small smallBase} {largeOver : Map large largeBase} {outputOver : Map output outputBase}
  {change : Map smallBase largeBase} {after : Map largeBase outputBase}

/-- A strict cartesian chart for the chosen source filler can be absorbed into the
    map being postcomposed. The target comparison thereby uses the same entire box. -/
theorem concatenatePostcompose_chart
    (chart : FamilyMap smallOver largeOver change) (maps : FamilyMap largeOver outputOver after)
    (smallKan : Kan Cofibrations.original smallOver) (largeKan : Kan Cofibrations.original largeOver)
    (outputKan : Kan Cofibrations.original outputOver) (preserves : chart.Preserves smallKan largeKan)
    {d : Nat} {site : smallBase.At d} {moved : largeBase.At d}
    {first next : small.At (d + 1)} {first' next' : large.At (d + 1)}
    (firstAt : smallOver.apply first = smallBase.restrict site CubeSub.weaken)
    (nextAt : smallOver.apply next = smallBase.restrict site CubeSub.weaken)
    (joins : small.restrict first (CubeSub.close true) = small.restrict next (CubeSub.close false))
    (firstAt' : largeOver.apply first' = largeBase.restrict moved CubeSub.weaken)
    (nextAt' : largeOver.apply next' = largeBase.restrict moved CubeSub.weaken)
    (joins' : large.restrict first' (CubeSub.close true) = large.restrict next' (CubeSub.close false))
    (siteMoves : change.apply site = moved) (firstMoves : chart.value.apply first = first')
    (nextMoves : chart.value.apply next = next') :
    concatenatePostcompose (chart.thenFamily maps) smallKan outputKan site first next firstAt nextAt joins =
      concatenatePostcompose maps largeKan outputKan moved first' next' firstAt' nextAt' joins' := by
  subst moved
  subst first'
  subst next'
  unfold concatenatePostcompose TwoWallBox.compareFiller
  apply congrArg (fun box => FourWallBox.composite box outputKan)
  apply FourWallBox.eq_fields
  · rfl
  · rfl
  · intro side
    cases side
    · rfl
    · exact congrArg maps.value.apply
        (concatenate_fill_preserved chart smallKan largeKan preserves firstAt nextAt joins firstAt' nextAt' joins' rfl rfl rfl)
  · intro side
    rfl

end NatCubical.Glue.Sections.Kan

namespace NatCubical.Glue.Sections.SignatureAlgebraMapCubes

open BoundSides (CubeSub)
open ConstructorIdentityIntegration (NamedLine)
open SignatureNativeAlgebraMaps (UniverseField)

universe u v

variable {source middle target : UniverseField.{u}} {base : Map source.base middle.base}
  {after : Map middle.base target.base} {rank : Nat}

private theorem liftName_outer (parameter : (representable rank).At d) :
    (cubeMap (CubeSub.weaken : CubeSub rank (rank+1))).apply (NamedLine.liftName parameter) =
      (representable rank).restrict parameter CubeSub.weaken := by
  induction parameter using Quot.ind with
  | mk named => rfl

def whiskerBefore (map : At (source := source) (target := middle) base rank) (path : At after (rank+1)) :
    At (source := source) (target := target) (base.thenMap after) (rank+1) :=
  thenMap (restrict map (CubeSub.weaken : CubeSub rank (rank+1))) path

def whiskerAfter (path : At (source := source) (target := middle) base (rank+1)) (map : At after rank) :
    At (source := source) (target := target) (base.thenMap after) (rank+1) :=
  thenMap path (restrict map (CubeSub.weaken : CubeSub rank (rank+1)))

theorem whiskerAfter_restrict {degree : Nat}
    (path : At (source := source) (target := middle) base (rank+1)) (map : At after rank) (sub : CubeSub rank degree) :
    restrict (whiskerAfter path map) sub.lift = whiskerAfter (restrict path sub.lift) (restrict map sub) :=
  (thenMap_restrict _ _ sub.lift).trans
    (congrArg (thenMap (restrict path sub.lift))
      ((restrict_compose map CubeSub.weaken sub.lift).trans
        ((congrArg (restrict map) (weaken_lift sub)).trans (restrict_compose map sub CubeSub.weaken).symm)))

theorem whiskerBefore_end (map : At (source := source) (target := middle) base rank) (path : At after (rank+1)) (side : Bool) :
    restrict (whiskerBefore map path) (CubeSub.close side : CubeSub (rank+1) rank) =
      thenMap map (restrict path (CubeSub.close side)) :=
  (thenMap_restrict _ _ _).trans (congrArg (fun value => thenMap value (restrict path (CubeSub.close side)))
    ((restrict_compose map CubeSub.weaken (CubeSub.close side)).trans (restrict_id map)))

theorem whiskerAfter_end (path : At (source := source) (target := middle) base (rank+1)) (map : At after rank) (side : Bool) :
    restrict (whiskerAfter path map) (CubeSub.close side : CubeSub (rank+1) rank) =
      thenMap (restrict path (CubeSub.close side)) map :=
  (thenMap_restrict _ _ _).trans (congrArg (thenMap (restrict path (CubeSub.close side)))
    ((restrict_compose map CubeSub.weaken (CubeSub.close side)).trans (restrict_id map)))

private def keepParameter {A B : Presheaf.{u}} {rank : Nat} (map : Map (Parameters A rank) B) :
    Map (Parameters A rank) (Parameters B rank) where
  apply point := (map.apply point, point.2)
  natural point sub := Prod.ext (map.natural point sub) rfl

private def preprobe (map : At (source := source) (target := middle) base rank) :=
  keepParameter map.value

private theorem named_over (map : At (source := source) (target := middle) base rank) :
    (preprobe map).thenMap ((forget middle.family.family.total rank).thenMap (middle.over.thenMap after)) =
      (forget source.family.family.total rank).thenMap (source.over.thenMap (base.thenMap after)) :=
  Map.equal_of_apply_eq fun point => congrArg after.apply (map.over point)

private def retag {A B : Presheaf.{u}} {P : Presheaf.{v}} {a a' : Map A P} {b : Map B P}
    (same : a = a') (line : RelativeMapHomotopy a b) : RelativeMapHomotopy a' b where
  line := line.line
  lineAt point := (line.lineAt point).trans (congrArg (fun name => P.restrict (name.apply point) CubeSub.weaken) same)
  natural := line.natural

private def preLine (map : At (source := source) (target := middle) base rank) (line : ParamLine after rank) :
    ParamLine (base.thenMap after) rank :=
  retag (named_over map) (line.precompose (preprobe map))

private theorem before_line (map : At (source := source) (target := middle) base rank) (path : At after (rank+1)) :
    readLine (whiskerBefore map path) = preLine map (readLine path) := by
  apply paramLine_ext
  funext d point
  have coordinates : (time source.family.family.total (CubeSub.weaken : CubeSub rank (rank+1))).apply
      (source.family.family.total.restrict point.1 CubeSub.weaken, NamedLine.liftName point.2) =
      (Parameters source.family.family.total rank).restrict point CubeSub.weaken := by
    change (source.family.family.total.restrict point.1 CubeSub.weaken,
      (cubeMap (CubeSub.weaken : CubeSub rank (rank+1))).apply (NamedLine.liftName point.2)) =
      (source.family.family.total.restrict point.1 CubeSub.weaken, (representable rank).restrict point.2 CubeSub.weaken)
    exact Prod.ext rfl (liftName_outer point.2)
  have changing : (restrict map (CubeSub.weaken : CubeSub rank (rank+1))).value.apply
      (source.family.family.total.restrict point.1 CubeSub.weaken, NamedLine.liftName point.2) =
      middle.family.family.total.restrict (map.value.apply point) CubeSub.weaken :=
    (congrArg map.value.apply coordinates).trans (map.value.natural point CubeSub.weaken).symm
  exact congrArg path.value.apply (Prod.ext changing rfl)

private theorem retag_concat {A B : Presheaf.{u}} {P : Presheaf.{v}} {a a' : Map A P} {b : Map B P}
    (same : a = a') (kan : Kan Cofibrations.original b)
    (first next : RelativeMapHomotopy a b) (join : first.atEnd true = next.atEnd false)
    (joins' : (retag same first).atEnd true = (retag same next).atEnd false) :
    retag same (RelativeMapHomotopy.concatenate kan first next join) =
      RelativeMapHomotopy.concatenate kan (retag same first) (retag same next) joins' := by
  cases same
  rfl

private theorem exactPreLine_concat (map : At (source := source) (target := middle) base rank)
    (first next : ParamLine after rank) (joins : first.atEnd true = next.atEnd false)
    (joins' : (preLine map first).atEnd true = (preLine map next).atEnd false) :
    preLine map (RelativeMapHomotopy.concatenate target.family.kan first next joins) =
      RelativeMapHomotopy.concatenate target.family.kan (preLine map first) (preLine map next) joins' :=
  (congrArg (retag (named_over map)) (RelativeMapHomotopy.concatenate_precompose _ _ _ _ _)).trans
    (retag_concat _ _ _ _ _ joins')

theorem relativeJoin {A B : UniverseField.{u}} {move : Map A.base B.base}
    (first next : At (source := A) (target := B) move (rank+1))
    (joins : restrict first (CubeSub.close true : CubeSub (rank+1) rank) = restrict next (CubeSub.close false)) :
    (readLine first).atEnd true = (readLine next).atEnd false :=
  (readLine_end first true).trans ((congrArg asParamRelative joins).trans (readLine_end next false).symm)

theorem namedConcat {A B : UniverseField.{u}} {move : Map A.base B.base}
    (first next : At (source := A) (target := B) move (rank+1))
    (joins : restrict first (CubeSub.close true : CubeSub (rank+1) rank) = restrict next (CubeSub.close false)) :
    readLine (concatenate first next joins) =
      RelativeMapHomotopy.concatenate B.family.kan (readLine first) (readLine next) (relativeJoin first next joins) :=
  read_nameLine _

theorem concatLine_congr {A B : UniverseField.{u}} {move : Map A.base B.base}
    {first first' next next' : ParamLine (source := A) (target := B) move rank}
    (sameFirst : first = first') (sameNext : next = next')
    (join : first.atEnd true = next.atEnd false) (joins' : first'.atEnd true = next'.atEnd false) :
    RelativeMapHomotopy.concatenate B.family.kan first next join =
      RelativeMapHomotopy.concatenate B.family.kan first' next' joins' := by
  cases sameFirst
  cases sameNext
  rfl

theorem whiskerBefore_concatenate (map : At (source := source) (target := middle) base rank)
    (first next : At (source := middle) (target := target) after (rank+1))
    (joins : restrict first (CubeSub.close true : CubeSub (rank+1) rank) = restrict next (CubeSub.close false))
    (mapped : restrict (whiskerBefore map first) (CubeSub.close true : CubeSub (rank+1) rank) =
      restrict (whiskerBefore map next) (CubeSub.close false)) :
    whiskerBefore map (concatenate first next joins) = concatenate (whiskerBefore map first) (whiskerBefore map next) mapped := by
  let lhs := whiskerBefore map (concatenate first next joins)
  let rhs := concatenate (whiskerBefore map first) (whiskerBefore map next) mapped
  have left := before_line map first
  have right := before_line map next
  have goalJoin : (preLine map (readLine first)).atEnd true = (preLine map (readLine next)).atEnd false :=
    (congrArg (fun line => line.atEnd true) left).symm.trans
      ((relativeJoin (whiskerBefore map first) (whiskerBefore map next) mapped).trans (congrArg (fun line => line.atEnd false) right))
  have result : readLine lhs = readLine rhs :=
    (before_line map (concatenate first next joins)).trans
      ((congrArg (preLine map) (namedConcat first next joins)).trans
        ((exactPreLine_concat map (readLine first) (readLine next) (relativeJoin first next joins) goalJoin).trans
          ((concatLine_congr left.symm right.symm goalJoin (relativeJoin _ _ mapped)).trans
            (namedConcat _ _ mapped).symm)))
  exact (name_readLine lhs).symm.trans ((congrArg nameLine result).trans (name_readLine rhs))

section ParameterizedTarget

variable {F X : Presheaf.{u}} (over : Map F X) (rank : Nat)

private def parameterOver : Map (Parameters F rank) (Parameters X rank) where
  apply point := (over.apply point.1, point.2)
  natural point sub := Prod.ext (over.natural point.1 sub) rfl

private def forgetTarget : FamilyMap (parameterOver over rank) over (forget X rank) :=
  ⟨forget F rank, fun _ => rfl⟩

private def forgetTargetLift : (forgetTarget over rank).Lift where
  lift parameter value _ := (value, parameter.2)
  lift_parameter _ _ agrees := Prod.ext agrees rfl
  lift_value _ _ _ := rfl
  ext first last := Prod.ext last (congrArg (fun point : (Parameters X rank).At _ => point.2) first)

private def parameterKan (kan : Kan Cofibrations.original over) : Kan Cofibrations.original (parameterOver over rank) :=
  (forgetTargetLift over rank).liftKan kan

private def parameterChange {degree : Nat} (sub : CubeSub rank degree) :
    FamilyMap (parameterOver over degree) (parameterOver over rank) (time X sub) :=
  ⟨time F sub, fun _ => rfl⟩

private theorem parameterChange_preserves {degree : Nat} (sub : CubeSub rank degree) (kan : Kan Cofibrations.original over) :
    (parameterChange over rank sub).Preserves (parameterKan over degree kan) (parameterKan over rank kan) := by
  intro d box allowed
  apply Prod.ext
  · have boxes : (forgetTarget over rank).mapBox ((parameterChange over rank sub).mapBox box) =
        (forgetTarget over degree).mapBox box :=
      FamilyMap.mapBox_then (parameterChange over rank sub) (forgetTarget over rank) box
    exact kan.compose_equal boxes.symm _ _
  · exact congrArg (fun point : (Parameters X rank).At d => point.2) ((parameterChange over rank sub).mapBox_upper box)

private theorem forgetConcat (kan : Kan Cofibrations.original over) {d : Nat}
    (parameter : (Parameters X rank).At d) (first next : (Parameters F rank).At (d+1))
    (firstAt : (parameterOver over rank).apply first = (Parameters X rank).restrict parameter CubeSub.weaken)
    (nextAt : (parameterOver over rank).apply next = (Parameters X rank).restrict parameter CubeSub.weaken)
    (join : (Parameters F rank).restrict first (CubeSub.close true) = (Parameters F rank).restrict next (CubeSub.close false)) :
    ((parameterKan over rank kan).concatenate parameter first next firstAt nextAt join).1 =
      kan.concatenate parameter.1 first.1 next.1 (congrArg Prod.fst firstAt) (congrArg Prod.fst nextAt)
        (congrArg Prod.fst join) :=
  Kan.concatenate_preserved (forgetTarget over rank) (parameterKan over rank kan) kan
    ((forgetTargetLift over rank).liftKan_preserves kan) firstAt nextAt join
    (congrArg Prod.fst firstAt) (congrArg Prod.fst nextAt) (congrArg Prod.fst join) rfl rfl rfl

end ParameterizedTarget

private def pairedBase : Map (Parameters source.family.family.total rank) (Parameters middle.base rank) where
  apply point := ((source.over.thenMap base).apply point.1, point.2)
  natural point sub := Prod.ext ((source.over.thenMap base).natural point.1 sub) rfl

private def liftTargetLine (line : ParamLine (source := source) (target := middle) base rank) :
    RelativeMapHomotopy (pairedBase (source := source) (middle := middle) (base := base))
      (parameterOver middle.over rank) where
  line point := (line.line point, (representable rank).restrict point.2 CubeSub.weaken)
  lineAt point := Prod.ext (line.lineAt point) rfl
  natural point sub := Prod.ext (line.natural point sub)
    (restrict_weaken_lift (representable rank) point.2 sub)

private theorem liftTargetJoin {first next : ParamLine (source := source) (target := middle) base rank}
    (join : first.atEnd true = next.atEnd false) :
    (liftTargetLine first).atEnd true = (liftTargetLine next).atEnd false := by
  apply FamilyMap.equal_of_value_eq
  intro d point
  have exactLine := congrArg (fun map => map.value.apply point) join
  change (middle.family.family.total.restrict (first.line point) (CubeSub.close true), _) =
    (middle.family.family.total.restrict (next.line point) (CubeSub.close false), _)
  exact Prod.ext exactLine ((restrict_weaken_close (representable rank) point.2 true).trans
    (restrict_weaken_close (representable rank) point.2 false).symm)

private theorem liftTarget_concat (first next : ParamLine (source := source) (target := middle) base rank)
    (join : first.atEnd true = next.atEnd false) :
    RelativeMapHomotopy.concatenate (parameterKan middle.over rank middle.family.kan)
        (liftTargetLine first) (liftTargetLine next) (liftTargetJoin join) =
      liftTargetLine (RelativeMapHomotopy.concatenate middle.family.kan first next join) := by
  have equalLine : ∀ {d} (point : (Parameters source.family.family.total rank).At d),
      (RelativeMapHomotopy.concatenate (parameterKan middle.over rank middle.family.kan)
        (liftTargetLine first) (liftTargetLine next) (liftTargetJoin join)).line point =
      (liftTargetLine (RelativeMapHomotopy.concatenate middle.family.kan first next join)).line point := by
    intro d point
    let chosen := RelativeMapHomotopy.concatenate (parameterKan middle.over rank middle.family.kan)
      (liftTargetLine first) (liftTargetLine next) (liftTargetJoin join)
    have parameter := congrArg Prod.snd (chosen.lineAt point)
    exact Prod.ext (forgetConcat middle.over rank middle.family.kan (pairedBase.apply point)
      ((liftTargetLine first).line point) ((liftTargetLine next).line point) _ _ _) parameter
  generalize leftEq : RelativeMapHomotopy.concatenate (parameterKan middle.over rank middle.family.kan)
    (liftTargetLine first) (liftTargetLine next) (liftTargetJoin join) = left at *
  generalize rightEq : liftTargetLine (RelativeMapHomotopy.concatenate middle.family.kan first next join) = right at *
  cases left
  cases right
  congr
  funext d point
  exact equalLine point

private def targetAction (map : At (source := middle) (target := target) after rank) :
    FamilyMap (parameterOver middle.over rank) target.over ((forget middle.base rank).thenMap after) :=
  ⟨map.value, map.over⟩

private def postLine (line : ParamLine (source := source) (target := middle) base rank)
    (map : At (source := middle) (target := target) after rank) : ParamLine (base.thenMap after) rank :=
  RelativeMapHomotopy.postcomposePath (overSource := pairedBase (base := base))
    (base := (forget middle.base rank).thenMap after) (targetAction map) (liftTargetLine line)

private theorem after_line (path : At (source := source) (target := middle) base (rank+1))
    (map : At (source := middle) (target := target) after rank) :
    readLine (whiskerAfter path map) = postLine (readLine path) map := by
  apply paramLine_ext
  funext d point
  exact congrArg (fun time => map.value.apply ((readLine path).line point, time)) (liftName_outer point.2)

abbrev WhiskeringSquare (base : Map source.base target.base) (rank : Nat) :=
  RelativeMapHomotopy.CoherenceSquare
    ((forget source.family.family.total rank).thenMap (source.over.thenMap base)) target.over

variable (first next : At (source := source) (target := middle) base (rank+1))
  (joins : restrict first (CubeSub.close true : CubeSub (rank+1) rank) = restrict next (CubeSub.close false))
  (map : At (source := middle) (target := target) after rank)

/-- The map after a joined path can vary over the exterior cube. This comparison
    changes the chosen Kan composition and keeps both transport endpoints. -/
def whiskerAfterComparison : WhiskeringSquare (base.thenMap after) rank :=
  RelativeMapHomotopy.postcomposeComparison (overSource := pairedBase (base := base))
    (base := (forget middle.base rank).thenMap after) (targetAction map) (liftTargetLine (readLine first))
    (liftTargetLine (readLine next)) (liftTargetJoin (relativeJoin first next joins))
    (parameterKan middle.over rank middle.family.kan) target.family.kan

theorem whiskerAfterComparison_zero
    (mapped : restrict (whiskerAfter first map) (CubeSub.close true : CubeSub (rank+1) rank) =
      restrict (whiskerAfter next map) (CubeSub.close false)) :
    (whiskerAfterComparison first next joins map).atEnd false =
      readLine (concatenate (whiskerAfter first map) (whiskerAfter next map) mapped) := by
  refine (RelativeMapHomotopy.postcomposeComparison_zero _ _ _ _ _ _).trans ?_
  exact (concatLine_congr (after_line first map).symm (after_line next map).symm _
    (relativeJoin _ _ mapped)).trans (namedConcat _ _ mapped).symm

theorem whiskerAfterComparison_one : (whiskerAfterComparison first next joins map).atEnd true =
    readLine (whiskerAfter (concatenate first next joins) map) := by
  refine (RelativeMapHomotopy.postcomposeComparison_one _ _ _ _ _ _).trans ?_
  refine (congrArg (RelativeMapHomotopy.postcomposePath (targetAction map))
    (liftTarget_concat (readLine first) (readLine next) (relativeJoin first next joins))).trans ?_
  exact (congrArg (fun line => postLine line map) (namedConcat first next joins).symm).trans
    (after_line (concatenate first next joins) map).symm

theorem whiskerAfterComparison_fixed (side : Bool) {d : Nat}
    (point : (Parameters source.family.family.total rank).At d) :
    target.family.family.total.restrict ((whiskerAfterComparison first next joins map).square point) (SquareAxes.closeJ d side) =
      target.family.family.total.restrict
        (((readLine (if side then whiskerAfter next map else whiskerAfter first map)).atEnd side).value.apply point)
        CubeSub.weaken := by
  refine (RelativeMapHomotopy.postcomposeComparison_fixed _ _ _ _ _ _ side point).trans ?_
  cases side
  · exact congrArg (fun line => target.family.family.total.restrict ((line.atEnd false).value.apply point) CubeSub.weaken)
      (after_line first map).symm
  · exact congrArg (fun line => target.family.family.total.restrict ((line.atEnd true).value.apply point) CubeSub.weaken)
      (after_line next map).symm

private theorem liftTargetLine_exterior {degree : Nat} (sub : CubeSub rank degree)
    (path : At (source := source) (target := middle) base (rank+1))
    {d : Nat} (point : (Parameters source.family.family.total degree).At d) :
    (parameterChange middle.over rank sub).value.apply
        ((liftTargetLine (readLine (restrict path sub.lift))).line point) =
      (liftTargetLine (readLine path)).line ((time source.family.family.total sub).apply point) := by
  apply Prod.ext
  · exact congrArg (fun line => line.line point) (readLine_restrict path sub)
  · exact ((cubeMap sub).natural point.2 CubeSub.weaken).symm

private theorem whiskeringSquare_ext {degree : Nat} {one two : WhiskeringSquare (source := source)
    (target := target) (base.thenMap after) degree} (same : @one.square = @two.square) : one = two := by
  cases one
  cases two
  cases same
  rfl

/-- Substitution in every exterior coordinate restricts both input paths and
    the varying final map. The chosen comparison itself restricts strictly. -/
theorem whiskerAfterComparison_restrict {degree : Nat} (sub : CubeSub rank degree)
    (joined : restrict (restrict first sub.lift) (CubeSub.close true : CubeSub (degree+1) degree) =
      restrict (restrict next sub.lift) (CubeSub.close false)) :
    (whiskerAfterComparison first next joins map).precompose (time source.family.family.total sub) =
      whiskerAfterComparison (restrict first sub.lift) (restrict next sub.lift) joined (restrict map sub) := by
  apply whiskeringSquare_ext
  funext d point
  exact (Kan.concatenatePostcompose_chart (parameterChange middle.over rank sub) (targetAction map)
    (parameterKan middle.over degree middle.family.kan) (parameterKan middle.over rank middle.family.kan)
    target.family.kan (parameterChange_preserves middle.over rank sub middle.family.kan)
    (site := (pairedBase (base := base) (rank := degree)).apply point)
    _ _ _ _ _ _ rfl (liftTargetLine_exterior sub first point) (liftTargetLine_exterior sub next point)).symm

end NatCubical.Glue.Sections.SignatureAlgebraMapCubes
