import CubicalPresheafLineNaturality
import CubicalGlueFibreExtension

namespace NatCubical.Glue.Sections

open BoundSides (CubeSub Dimension)

namespace FibreAxes

def specialize (coordinate : Dimension d) : CubeSub (d+1) d :=
  Fin.cases coordinate CubeSub.identity

def specializePath (coordinate : Dimension d) : CubeSub ((d+1)+1) (d+1) :=
  Fin.cases (coordinate.subst CubeSub.weaken) CubeSub.identity

theorem weaken_specialize (coordinate : Dimension d) :
    CubeSub.weaken.thenDo (specialize coordinate) = CubeSub.identity := rfl

theorem weaken_specializePath (coordinate : Dimension d) :
    CubeSub.weaken.thenDo (specializePath coordinate) = CubeSub.identity := rfl

theorem specializePath_natural (coordinate : Dimension d) (sub : CubeSub d e) :
    (specializePath coordinate).thenDo sub.lift =
      sub.lift.lift.thenDo (specializePath (coordinate.subst sub)) := by
  funext name
  refine Fin.cases ?_ (fun old => ?_) name
  · change (coordinate.subst CubeSub.weaken).subst sub.lift = (coordinate.subst sub).subst CubeSub.weaken
    rw [Dimension.subst_compose, weaken_lift, Dimension.subst_compose]
  · change sub.lift old = ((sub.lift old).subst CubeSub.weaken).subst (specializePath (coordinate.subst sub))
    rw [Dimension.subst_compose, weaken_specializePath, Dimension.subst_identity]

theorem specializePath_close (coordinate : Dimension d) (side : Bool) :
    (specializePath coordinate).thenDo (CubeSub.close side) =
      (CubeSub.close side).lift.thenDo (specialize coordinate) := by
  funext name
  refine Fin.cases ?_ (fun old => ?_) name
  · change (coordinate.subst CubeSub.weaken).subst (CubeSub.close side) = coordinate
    rw [Dimension.subst_compose, weaken_close, Dimension.subst_identity]
  · refine Fin.cases ?_ (fun _ => rfl) old
    cases side <;> rfl

theorem lift_specialize_exterior (sub : CubeSub (d+1) e) :
    (exteriorMap sub).lift.thenDo (specialize (sub 0)) = sub := by
  funext name
  refine Fin.cases rfl (fun old => ?_) name
  change ((sub old.succ).subst CubeSub.weaken).subst (specialize (sub 0)) = sub old.succ
  rw [Dimension.subst_compose, weaken_specialize, Dimension.subst_identity]

theorem specializePath_face (side : Bool) (sub : CubeSub (d+1) e)
    (active : (Extent.newest d side).holds sub) :
    CubeEquivalent (specializePath (sub 0)) (CubeSub.close side) := by
  intro name valuation
  refine Fin.cases ?_ (fun _ => rfl) name
  have equals : ((sub 0).subst CubeSub.weaken).erase.eval valuation = side := by
    rw [Dimension.erase_subst, CCHMGeometry.eval_subst]
    exact Extent.newest_evaluates side sub active _
  cases side <;> exact equals

theorem specializePath_congruent {first next : Dimension d}
    (same : ∀ valuation, first.erase.eval valuation = next.erase.eval valuation) :
    CubeEquivalent (specializePath first) (specializePath next) := by
  intro name valuation
  refine Fin.cases ?_ (fun _ => rfl) name
  change (first.subst CubeSub.weaken).erase.eval valuation = (next.subst CubeSub.weaken).erase.eval valuation
  rw [Dimension.erase_subst, Dimension.erase_subst, CCHMGeometry.eval_subst, CCHMGeometry.eval_subst]
  exact same _

theorem specialize_collapse (d : Nat) :
    ((CubeSub.weaken : CubeSub d (d+1)).lift.lift.thenDo (specializePath (.literal 0 true))).thenDo
      (CubeSub.close true) = (CubeSub.close true : CubeSub (d+1) d).lift := by
  funext name
  exact Fin.cases rfl (fun old => Fin.cases rfl (fun _ => rfl) old) name

end FibreAxes

/-- Prescribed partial fibre points of line transport, with both coordinates
    given as natural sections on an actual extent. -/
structure LineFibreBoundary {family : Presheaf.{u}} {context : Presheaf.{v}} {over : Map family context}
    (kan : Kan Cofibrations.original over) (parameter : context.At (d+1)) (target : family.At d)
    (extent : Extent d) where
  sources : Partial family extent
  paths : Wall family extent
  sourceAt : ∀ {e} (sub : CubeSub d e) (active : extent.holds sub),
    over.apply (sources.value sub active) =
      context.restrict (context.restrict parameter (CubeSub.close false)) sub
  pathAt : ∀ {e} (sub : CubeSub d e) (active : extent.holds sub),
    over.apply (paths.value sub active) =
      context.restrict (context.restrict parameter (CubeSub.close true)) (sub.thenDo CubeSub.weaken)
  lower : ∀ {e} (sub : CubeSub d e) (active : extent.holds sub),
    family.restrict (paths.value sub active) (CubeSub.close false) = family.restrict target sub
  upper : ∀ {e} (sub : CubeSub d e) (active : extent.holds sub),
    family.restrict (paths.value sub active) (CubeSub.close true) =
      kan.lineForward (context.restrict parameter sub.lift) (sources.value sub active)
        ((sourceAt sub active).trans (Box.end_restrict parameter sub false))

namespace Kan

variable {family : Presheaf.{u}} {context : Presheaf.{v}} {over : Map family context}
variable (kan : Kan Cofibrations.original over)

theorem lineContractedFibre_congr {first next : context.At (d+1)} {a b : family.At d}
    (parameters : first = next) (targets : a = b)
    {left : LineFibrePoint kan first a} {right : LineFibrePoint kan next b}
    (same : HEq left right)
    (leftAt : over.apply a = context.restrict first (CubeSub.close true))
    (rightAt : over.apply b = context.restrict next (CubeSub.close true)) :
    HEq (kan.lineContractedFibre leftAt left) (kan.lineContractedFibre rightAt right) := by
  subst next b
  cases same
  rfl

end Kan

namespace LineFibrePoint

variable {family : Presheaf.{u}} {context : Presheaf.{v}} {over : Map family context}
variable {kan : Kan Cofibrations.original over} {first next : context.At (d+1)} {a b : family.At d}

theorem source_heq {left : LineFibrePoint kan first a} {right : LineFibrePoint kan next b}
    (parameters : first = next) (targets : a = b)
    (same : HEq left right) : left.source = right.source := by
  subst next b
  cases same
  rfl

theorem path_heq {left : LineFibrePoint kan first a} {right : LineFibrePoint kan next b}
    (parameters : first = next) (targets : a = b)
    (same : HEq left right) : left.path = right.path := by
  subst next b
  cases same
  rfl

end LineFibrePoint

namespace LineFibreBoundary

variable {family : Presheaf.{u}} {context : Presheaf.{v}} {over : Map family context}
variable {kan : Kan Cofibrations.original over} {parameter : context.At (d+1)} {target : family.At d}
variable {extent : Extent d} (boundary : LineFibreBoundary kan parameter target extent)

def point (sub : CubeSub d e) (active : extent.holds sub) :
    LineFibrePoint kan (context.restrict parameter sub.lift) (family.restrict target sub) where
  source := boundary.sources.value sub active
  sourceAt := (boundary.sourceAt sub active).trans (Box.end_restrict parameter sub false)
  path := boundary.paths.value sub active
  pathAt := by
    rw [boundary.pathAt, ← context.compose, Box.end_restrict]
  lower := boundary.lower sub active
  upper := boundary.upper sub active

theorem point_pull (sub : CubeSub d e) (next : CubeSub e f)
    (active : extent.holds sub) (after : extent.holds (sub.thenDo next)) :
    HEq ((boundary.point sub active).pull next) (boundary.point (sub.thenDo next) after) := by
  apply LineFibrePoint.heq_fields
  · rw [context.compose, CubeSub.lift_compose]
  · exact family.compose target sub next
  · exact boundary.sources.natural sub next active after
  · exact boundary.paths.natural sub next active after

theorem point_congruent {sub next : CubeSub d e} (same : CubeEquivalent sub next)
    (active : extent.holds sub) (after : extent.holds next) :
    HEq (boundary.point sub active) (boundary.point next after) :=
  LineFibrePoint.heq_fields (context.congruent parameter same.lift) (family.congruent target same)
    (boundary.sources.congruent same active after) (boundary.paths.congruent same active after)

def pull (sub : CubeSub d e) :
    LineFibreBoundary kan (context.restrict parameter sub.lift) (family.restrict target sub) (extent.pull sub) where
  sources := boundary.sources.pull sub
  paths := boundary.paths.pull sub
  sourceAt next active := by
    change over.apply (boundary.sources.value (sub.thenDo next) active) = _
    rw [boundary.sourceAt, ← context.compose, Box.end_restrict]
  pathAt next active := by
    change over.apply (boundary.paths.value (sub.thenDo next) active) = _
    rw [boundary.pathAt, cube_compose, ← context.compose, Box.end_restrict]
  lower next active := by
    change family.restrict (boundary.paths.value (sub.thenDo next) active) (CubeSub.close false) = _
    rw [boundary.lower, family.compose]
  upper next active := by
    change family.restrict (boundary.paths.value (sub.thenDo next) active) (CubeSub.close true) = _
    have same : context.restrict parameter (sub.thenDo next).lift =
        context.restrict (context.restrict parameter sub.lift) next.lift := by
      rw [context.compose, CubeSub.lift_compose]
    exact (boundary.upper (sub.thenDo next) active).trans
      (kan.lineForward_congr same _ _ _)

end LineFibreBoundary

namespace LineFibreBoundary

variable {family : Presheaf.{u}} {context : Presheaf.{v}} {over : Map family context}
variable {kan : Kan Cofibrations.original over} {parameter : context.At (d+1)} {target : family.At d}
variable {extent : Extent d} (boundary : LineFibreBoundary kan parameter target extent)
variable (targetAt : over.apply target = context.restrict parameter (CubeSub.close true))

theorem targetAt_pull (targetAt : over.apply target = context.restrict parameter (CubeSub.close true))
    (sub : CubeSub d e) : over.apply (family.restrict target sub) =
    context.restrict (context.restrict parameter sub.lift) (CubeSub.close true) :=
  (over.natural _ _).symm.trans ((congrArg (fun value => context.restrict value sub) targetAt).trans
    (Box.end_restrict parameter sub true))

def contraction (sub : CubeSub d e) (active : extent.holds sub) :=
  kan.lineContractedFibre (targetAt_pull targetAt sub) (boundary.point sub active)


theorem contraction_pull (sub : CubeSub d e) (next : CubeSub e f)
    (active : extent.holds sub) (after : extent.holds (sub.thenDo next)) :
    HEq ((boundary.contraction targetAt sub active).pull next.lift)
      (boundary.contraction targetAt (sub.thenDo next) after) := by
  let localAt := targetAt_pull (targetAt_pull targetAt sub) next
  refine (kan.lineContractedFibre_natural (targetAt_pull targetAt sub) (boundary.point sub active)
    next localAt).trans ?_
  have parameters : context.restrict (context.restrict parameter sub.lift) next.lift =
      context.restrict parameter (sub.thenDo next).lift := by rw [context.compose, CubeSub.lift_compose]
  have targets := family.compose target sub next
  have points := boundary.point_pull sub next active after
  exact kan.lineContractedFibre_congr parameters targets points localAt
    (targetAt_pull targetAt (sub.thenDo next))


theorem contraction_congruent {sub next : CubeSub d e} (same : CubeEquivalent sub next)
    (active : extent.holds sub) (after : extent.holds next) :
    HEq (boundary.contraction targetAt sub active) (boundary.contraction targetAt next after) :=
  kan.lineContractedFibre_congr (context.congruent parameter same.lift) (family.congruent target same)
    (boundary.point_congruent same active after) (targetAt_pull targetAt sub) (targetAt_pull targetAt next)

private theorem parameter_comp (sub : CubeSub d e) (next : CubeSub e f) :
    context.restrict (context.restrict parameter sub.lift) next.lift =
      context.restrict parameter (sub.thenDo next).lift := by rw [context.compose, CubeSub.lift_compose]

theorem contraction_change (sub : CubeSub d e) (next : CubeSub e f)
    (active : extent.holds (sub.thenDo next)) :
    HEq (boundary.contraction targetAt (sub.thenDo next) active)
      ((boundary.pull sub).contraction (targetAt_pull targetAt sub) next active) := by
  have parameters := (parameter_comp (context := context) (parameter := parameter) sub next).symm
  have targets := (family.compose target sub next).symm
  exact kan.lineContractedFibre_congr parameters targets
    (LineFibrePoint.heq_fields parameters targets rfl rfl)
    (targetAt_pull targetAt (sub.thenDo next)) (targetAt_pull (targetAt_pull targetAt sub) next)

/-- The lower coordinates of the contracting paths form an actual side
    in the lower endpoint family. -/
def sourceWall : Wall family extent where
  value sub active := (boundary.contraction targetAt sub active).source
  natural sub next active after := by
    apply LineFibrePoint.source_heq _ _ (boundary.contraction_pull targetAt sub next active after)
    · exact (SquareAxes.restrict_weakenLift_liftLift context (context.restrict parameter sub.lift) next).trans
        (congrArg (fun line => context.restrict line CubeSub.weaken.lift)
          (parameter_comp (context := context) (parameter := parameter) sub next))
    · exact (restrict_weaken_lift family (family.restrict target sub) next).trans
        (congrArg (fun value => family.restrict value CubeSub.weaken) (family.compose target sub next))
  congruent same active after := by
    apply LineFibrePoint.source_heq _ _ (boundary.contraction_congruent targetAt same active after)
    · exact congrArg (fun line => context.restrict line CubeSub.weaken.lift)
        (context.congruent parameter same.lift)
    · exact congrArg (fun value => family.restrict value CubeSub.weaken) (family.congruent target same)

def sourceBox : Box over d where
  parameter := context.restrict (context.restrict parameter (CubeSub.close false)) CubeSub.weaken
  extent := extent
  cap := kan.lineBackward parameter target targetAt
  side := boundary.sourceWall targetAt
  capAt := (kan.lineBackward_at parameter target targetAt).trans
    (restrict_weaken_close context _ false).symm
  sideAt sub active :=
    (kan.lineLowerPath_at (targetAt_pull targetAt sub) (boundary.point sub active)).trans
      ((congrArg (fun value => context.restrict value CubeSub.weaken)
        (Box.end_restrict parameter sub false).symm).trans
          (restrict_weaken_lift context _ sub).symm)
  lower sub active :=
    (kan.lineLowerPath_zero (targetAt_pull targetAt sub) (boundary.point sub active)).trans
      (kan.lineBackward_natural parameter target targetAt sub (targetAt_pull targetAt sub)).symm

theorem sourceBox_pull (sub : CubeSub d e) :
    (boundary.sourceBox targetAt).pull sub = (boundary.pull sub).sourceBox (targetAt_pull targetAt sub) := by
  apply Box.ext_components
  · change context.restrict (context.restrict (context.restrict parameter (CubeSub.close false))
      CubeSub.weaken) sub.lift = context.restrict
        (context.restrict (context.restrict parameter sub.lift) (CubeSub.close false)) CubeSub.weaken
    exact (restrict_weaken_lift context _ sub).trans
      (congrArg (fun value => context.restrict value CubeSub.weaken) (Box.end_restrict parameter sub false))
  · rfl
  · exact kan.lineBackward_natural parameter target targetAt sub (targetAt_pull targetAt sub)
  · intro f next before after
    change (boundary.contraction targetAt (sub.thenDo next) before).source =
      ((boundary.pull sub).contraction (targetAt_pull targetAt sub) next after).source
    apply LineFibrePoint.source_heq _ _ (boundary.contraction_change targetAt sub next before)
    · exact congrArg (fun line => context.restrict line CubeSub.weaken.lift)
        (parameter_comp (context := context) (parameter := parameter) sub next).symm
    · exact congrArg (fun value => family.restrict value CubeSub.weaken) (family.compose target sub next).symm

variable (allowed : Cofibrations.original.allows extent)

def sourceFill : family.At (d+1) := kan.cchmFilling.fill (boundary.sourceBox targetAt) allowed

theorem sourceFill_at : over.apply (boundary.sourceFill targetAt allowed) =
    context.restrict (context.restrict parameter (CubeSub.close false)) CubeSub.weaken :=
  kan.cchmFilling.atParameter _ allowed

theorem sourceFill_lower : family.restrict (boundary.sourceFill targetAt allowed) (CubeSub.close false) =
    kan.lineBackward parameter target targetAt :=
  kan.cchmFilling.lower _ allowed

theorem sourceFill_onSide (sub : CubeSub d e) (active : extent.holds sub) :
    family.restrict (boundary.sourceFill targetAt allowed) sub.lift =
      (boundary.contraction targetAt sub active).source :=
  kan.cchmFilling.onSide (boundary.sourceBox targetAt) allowed sub active

theorem sourceFill_natural (sub : CubeSub d e) :
    family.restrict (boundary.sourceFill targetAt allowed) sub.lift =
      (boundary.pull sub).sourceFill (targetAt_pull targetAt sub) (Cofibrations.original.pull allowed sub) :=
  (kan.cchmFilling.natural (boundary.sourceBox targetAt) allowed sub).trans
    (kan.cchmFilling.fill_equal (boundary.sourceBox_pull targetAt sub) _ _)

def extendedSource : family.At d := kan.compose (boundary.sourceBox targetAt) allowed

theorem extendedSource_at : over.apply (boundary.extendedSource targetAt allowed) =
    context.restrict parameter (CubeSub.close false) :=
  (kan.atUpper _ allowed).trans (restrict_weaken_close context _ true)

theorem sourceFill_upper : family.restrict (boundary.sourceFill targetAt allowed) (CubeSub.close true) =
    boundary.extendedSource targetAt allowed :=
  kan.cchmFilling.upper _ allowed

theorem extendedSource_onSide (sub : CubeSub d e) (active : extent.holds sub) :
    family.restrict (boundary.extendedSource targetAt allowed) sub = boundary.sources.value sub active := by
  exact (kan.onSide (boundary.sourceBox targetAt) allowed sub active).trans
    (kan.lineLowerPath_one (targetAt_pull targetAt sub) (boundary.point sub active))

theorem extendedSource_natural (sub : CubeSub d e) :
    family.restrict (boundary.extendedSource targetAt allowed) sub =
      (boundary.pull sub).extendedSource (targetAt_pull targetAt sub) (Cofibrations.original.pull allowed sub) :=
  (kan.natural (boundary.sourceBox targetAt) allowed sub).trans
    (kan.compose_equal (boundary.sourceBox_pull targetAt sub) _ _)


private theorem contraction_path_pull (sub : CubeSub d e) (next : CubeSub e f)
    (active : extent.holds sub) (after : extent.holds (sub.thenDo next)) :
    family.restrict (boundary.contraction targetAt sub active).path next.lift.lift =
      (boundary.contraction targetAt (sub.thenDo next) after).path := by
  apply LineFibrePoint.path_heq _ _ (boundary.contraction_pull targetAt sub next active after)
  · exact (SquareAxes.restrict_weakenLift_liftLift context (context.restrict parameter sub.lift) next).trans
      (congrArg (fun line => context.restrict line CubeSub.weaken.lift)
        (parameter_comp (context := context) (parameter := parameter) sub next))
  · exact (restrict_weaken_lift family (family.restrict target sub) next).trans
      (congrArg (fun value => family.restrict value CubeSub.weaken) (family.compose target sub next))

private theorem contraction_path_congruent {sub next : CubeSub d e} (same : CubeEquivalent sub next)
    (active : extent.holds sub) (after : extent.holds next) :
    (boundary.contraction targetAt sub active).path =
      (boundary.contraction targetAt next after).path := by
  apply LineFibrePoint.path_heq _ _ (boundary.contraction_congruent targetAt same active after)
  · exact congrArg (fun line => context.restrict line CubeSub.weaken.lift)
      (context.congruent parameter same.lift)
  · exact congrArg (fun value => family.restrict value CubeSub.weaken) (family.congruent target same)

private theorem contraction_path_change (sub : CubeSub d e) (next : CubeSub e f)
    (active : extent.holds (sub.thenDo next)) :
    (boundary.contraction targetAt (sub.thenDo next) active).path =
      ((boundary.pull sub).contraction (targetAt_pull targetAt sub) next active).path := by
  apply LineFibrePoint.path_heq _ _ (boundary.contraction_change targetAt sub next active)
  · exact congrArg (fun line => context.restrict line CubeSub.weaken.lift)
      (parameter_comp (context := context) (parameter := parameter) sub next).symm
  · exact congrArg (fun value => family.restrict value CubeSub.weaken) (family.compose target sub next).symm

/-- The whole given fibre contraction, evaluated at the actual fibre-path
    coordinate of the enlarged box. -/
def contractionWall : Wall family (extent.pull CubeSub.weaken) where
  value sub active :=
    family.restrict (boundary.contraction targetAt (exteriorMap sub) active).path
      (FibreAxes.specializePath (sub 0))
  natural sub next active after := by
    have changed : (exteriorMap sub).thenDo next = exteriorMap (sub.thenDo next) :=
      cube_compose CubeSub.weaken sub next
    have grown := extent.stable active next
    have paths := (boundary.contraction_path_pull targetAt (exteriorMap sub) next active grown).trans
      (boundary.contraction_path_congruent targetAt
        (fun name val => congrArg (fun maps : CubeSub d _ => (maps name).erase.eval val) changed) grown after)
    change family.restrict (family.restrict (boundary.contraction targetAt (exteriorMap sub) active).path
      (FibreAxes.specializePath (sub 0))) next.lift =
      family.restrict (boundary.contraction targetAt (exteriorMap (sub.thenDo next)) after).path
        (FibreAxes.specializePath ((sub 0).subst next))
    rw [family.compose, FibreAxes.specializePath_natural, ← family.compose, paths]
  congruent same active after := by
    rename_i e first next
    exact (family.congruent _ (FibreAxes.specializePath_congruent (same 0))).trans
      (congrArg (fun value => family.restrict value (FibreAxes.specializePath (next 0)))
        (boundary.contraction_path_congruent targetAt (same.before CubeSub.weaken) active after))

private theorem thin_endpoint (line : context.At (d+1)) (side : Bool) :
    context.restrict (context.restrict line CubeSub.weaken.lift) (CubeSub.close side).lift = line := by
  rw [context.compose, CubeSub.lift_compose, weaken_close, cube_lift_identity, context.identity]

theorem contractionWall_lower (sub : CubeSub (d+1) e) (visible : (extent.pull CubeSub.weaken).holds sub) :
    family.restrict ((boundary.contractionWall targetAt).value sub visible) (CubeSub.close false) =
      family.restrict (kan.lineCentrePath parameter target targetAt) sub := by
  let atPoint := targetAt_pull targetAt (exteriorMap sub)
  have zero := LineFibrePoint.path_heq (thin_endpoint (context.restrict parameter (exteriorMap sub).lift) false)
    (restrict_weaken_close family (family.restrict target (exteriorMap sub)) false)
    (kan.lineContractedFibre_zero atPoint (boundary.point (exteriorMap sub) visible))
  change family.restrict (family.restrict (boundary.contraction targetAt (exteriorMap sub) visible).path
    (FibreAxes.specializePath (sub 0))) (CubeSub.close false) = _
  rw [family.compose, FibreAxes.specializePath_close, ← family.compose]
  refine (congrArg (fun value => family.restrict value (FibreAxes.specialize (sub 0))) zero).trans ?_
  change family.restrict
      (kan.lineCentrePath (context.restrict parameter (exteriorMap sub).lift)
        (family.restrict target (exteriorMap sub)) atPoint) (FibreAxes.specialize (sub 0)) = _
  rw [← kan.lineCentrePath_natural parameter target targetAt (exteriorMap sub) atPoint,
    family.compose, FibreAxes.lift_specialize_exterior]

variable (allowed : Cofibrations.original.allows extent)

def targetLine := context.restrict (context.restrict parameter (CubeSub.close true)) CubeSub.weaken

def endWallOne : family.At (d+1) :=
  kan.lineForward (context.restrict parameter CubeSub.weaken.lift)
    (boundary.sourceFill targetAt allowed)
      ((boundary.sourceFill_at targetAt allowed).trans (Box.end_restrict parameter CubeSub.weaken false))

private theorem lineForward_cap_congr (line : context.At (d+1)) {first next : family.At d}
    (same : first = next) (firstAt : over.apply first = context.restrict line (CubeSub.close false))
    (nextAt : over.apply next = context.restrict line (CubeSub.close false)) :
    kan.lineForward line first firstAt = kan.lineForward line next nextAt := by
  cases same
  rfl

theorem endWallOne_endpoint (side : Bool) :
    family.restrict (boundary.endWallOne targetAt allowed) (CubeSub.close side) =
      kan.lineForward parameter (family.restrict (boundary.sourceFill targetAt allowed) (CubeSub.close side))
        ((over.natural _ _).symm.trans
          ((congrArg (fun value => context.restrict value (CubeSub.close side))
            (boundary.sourceFill_at targetAt allowed)).trans (restrict_weaken_close context _ side))) := by
  unfold endWallOne
  have same := thin_endpoint (context := context) parameter side
  have capAt : over.apply (family.restrict (boundary.sourceFill targetAt allowed) (CubeSub.close side)) =
      context.restrict parameter (CubeSub.close false) :=
    (over.natural _ _).symm.trans
      ((congrArg (fun value => context.restrict value (CubeSub.close side))
        (boundary.sourceFill_at targetAt allowed)).trans (restrict_weaken_close context _ side))
  have localAt := capAt.trans (congrArg (fun value => context.restrict value (CubeSub.close false)) same.symm)
  exact (kan.lineForward_natural _ _ _ (CubeSub.close side) localAt).trans
    (kan.lineForward_congr same _ localAt capAt)

def endpointWalls : TwoWallBox over d where
  line := targetLine (context := context) (parameter := parameter)
  cap := kan.lineCentrePath parameter target targetAt
  capAt :=
    (kan.lineCentrePath_at parameter target targetAt).trans
      (congrArg (fun value => context.restrict value CubeSub.weaken)
        (restrict_weaken_close context (context.restrict parameter (CubeSub.close true)) false).symm)
  walls side := if side then boundary.endWallOne targetAt allowed else family.restrict target CubeSub.weaken
  wallAt side := by
    cases side
    · exact (over.natural _ _).symm.trans (congrArg (fun value => context.restrict value CubeSub.weaken) targetAt)
    · exact (kan.lineForward_at _ _ _).trans (Box.end_restrict parameter CubeSub.weaken true).symm
  wallLower side := by
    cases side
    · exact (restrict_weaken_close family target false).trans (kan.lineCentrePath_lower parameter target targetAt).symm
    · refine (boundary.endWallOne_endpoint targetAt allowed false).trans ?_
      exact (lineForward_cap_congr (kan := kan) parameter (boundary.sourceFill_lower targetAt allowed) _ _).trans
        (kan.lineCentrePath_upper parameter target targetAt).symm


private theorem forward_on_thin_natural
    (source : family.At (d+1))
    (sourceAt : over.apply source = context.restrict (context.restrict parameter CubeSub.weaken.lift)
      (CubeSub.close false))
    (sub : CubeSub d e) (localSource : family.At (e+1))
    (sameSource : family.restrict source sub.lift = localSource)
    (localAt : over.apply localSource = context.restrict
      (context.restrict (context.restrict parameter sub.lift) CubeSub.weaken.lift) (CubeSub.close false)) :
    family.restrict (kan.lineForward (context.restrict parameter CubeSub.weaken.lift) source sourceAt) sub.lift =
      kan.lineForward (context.restrict (context.restrict parameter sub.lift) CubeSub.weaken.lift)
        localSource localAt := by
  have same := SquareAxes.restrict_weakenLift_liftLift context parameter sub
  have capAt := (congrArg over.apply sameSource).trans localAt
  have before := capAt.trans (congrArg (fun line => context.restrict line (CubeSub.close false)) same.symm)
  exact (kan.lineForward_natural _ source sourceAt sub.lift before).trans
    ((kan.lineForward_congr same _ before capAt).trans
      (lineForward_cap_congr _ sameSource capAt localAt))

theorem endWallOne_onSide (sub : CubeSub d e) (active : extent.holds sub) :
    family.restrict (boundary.endWallOne targetAt allowed) sub.lift =
      kan.lineForward (context.restrict (context.restrict parameter sub.lift) CubeSub.weaken.lift)
        (boundary.contraction targetAt sub active).source (boundary.contraction targetAt sub active).sourceAt :=
  forward_on_thin_natural _ _ sub _ (boundary.sourceFill_onSide targetAt allowed sub active) _

theorem endWallOne_natural (sub : CubeSub d e) :
    family.restrict (boundary.endWallOne targetAt allowed) sub.lift =
      (boundary.pull sub).endWallOne (targetAt_pull targetAt sub) (Cofibrations.original.pull allowed sub) :=
  forward_on_thin_natural _ _ sub _ (boundary.sourceFill_natural targetAt allowed sub) _

theorem endpointWalls_pull (sub : CubeSub d e) :
    (boundary.endpointWalls targetAt allowed).pull sub =
      (boundary.pull sub).endpointWalls (targetAt_pull targetAt sub) (Cofibrations.original.pull allowed sub) := by
  apply TwoWallBox.eq_fields
  · change context.restrict (context.restrict (context.restrict parameter (CubeSub.close true))
      CubeSub.weaken) sub.lift = context.restrict
        (context.restrict (context.restrict parameter sub.lift) (CubeSub.close true)) CubeSub.weaken
    exact (restrict_weaken_lift context _ sub).trans
      (congrArg (fun value => context.restrict value CubeSub.weaken) (Box.end_restrict parameter sub true))
  · exact kan.lineCentrePath_natural parameter target targetAt sub (targetAt_pull targetAt sub)
  · intro side
    cases side
    · exact restrict_weaken_lift family target sub
    · exact boundary.endWallOne_natural targetAt allowed sub

theorem contractionWall_sideAt (sub : CubeSub (d+1) e) (active : (extent.pull CubeSub.weaken).holds sub) :
    over.apply ((boundary.contractionWall targetAt).value sub active) =
      context.restrict (boundary.endpointWalls targetAt allowed).box.parameter sub.lift := by
  change over.apply (family.restrict (boundary.contraction targetAt (exteriorMap sub) active).path
    (FibreAxes.specializePath (sub 0))) = _
  rw [← over.natural, (boundary.contraction targetAt (exteriorMap sub) active).pathAt]
  change context.restrict
    (context.restrict
      (context.restrict (context.restrict (context.restrict parameter (exteriorMap sub).lift)
        CubeSub.weaken.lift) (CubeSub.close true)) CubeSub.weaken)
        (FibreAxes.specializePath (sub 0)) =
    context.restrict (context.restrict (context.restrict (context.restrict parameter (CubeSub.close true))
      CubeSub.weaken) CubeSub.weaken.lift) sub.lift
  rw [← Box.end_restrict, ← Box.end_restrict, context.compose, FibreAxes.weaken_specializePath,
    context.identity, context.compose (context.restrict (context.restrict parameter (CubeSub.close true))
      CubeSub.weaken), CubeSub.lift_compose]
  exact (restrict_weaken_lift context (context.restrict parameter (CubeSub.close true)) (exteriorMap sub)).symm

theorem contractionWall_endpoint_zero (sub : CubeSub (d+1) e)
    (side : (extent.pull CubeSub.weaken).holds sub) (zero : (Extent.newest d false).holds sub) :
    (boundary.contractionWall targetAt).value sub side =
      (boundary.endpointWalls targetAt allowed).side.value sub (.inl zero) := by
  change family.restrict (boundary.contraction targetAt (exteriorMap sub) side).path
    (FibreAxes.specializePath (sub 0)) = _
  refine (family.congruent _ (FibreAxes.specializePath_face false sub zero)).trans ?_
  refine ((boundary.contraction targetAt (exteriorMap sub) side).lower).trans ?_
  rw [(boundary.endpointWalls targetAt allowed).side_zero sub zero]
  exact (restrict_weaken_lift family target (exteriorMap sub)).symm

theorem contractionWall_endpoint_one (sub : CubeSub (d+1) e)
    (side : (extent.pull CubeSub.weaken).holds sub) (one : (Extent.newest d true).holds sub) :
    (boundary.contractionWall targetAt).value sub side =
      (boundary.endpointWalls targetAt allowed).side.value sub (.inr one) := by
  change family.restrict (boundary.contraction targetAt (exteriorMap sub) side).path
    (FibreAxes.specializePath (sub 0)) = _
  refine (family.congruent _ (FibreAxes.specializePath_face true sub one)).trans ?_
  refine ((boundary.contraction targetAt (exteriorMap sub) side).upper).trans ?_
  rw [(boundary.endpointWalls targetAt allowed).side_one sub one]
  exact (boundary.endWallOne_onSide targetAt allowed (exteriorMap sub) side).symm

private def endpointDecidable (sub : CubeSub (d+1) e) :
    Decidable (((Extent.newest d false).union (Extent.newest d true)).holds sub) :=
  @instDecidableOr _ _ (Extent.newestDecidable false sub) (Extent.newestDecidable true sub)

private theorem wall_agrees (sub : CubeSub (d+1) e)
    (endpoints : ((Extent.newest d false).union (Extent.newest d true)).holds sub)
    (side : (extent.pull CubeSub.weaken).holds sub) :
    (boundary.endpointWalls targetAt allowed).side.value sub endpoints =
      (boundary.contractionWall targetAt).value sub side := by
  rcases endpoints with zero | one
  · exact (boundary.contractionWall_endpoint_zero targetAt allowed sub side zero).symm
  · exact (boundary.contractionWall_endpoint_one targetAt allowed sub side one).symm

abbrev extensionExtent : Extent (d+1) :=
  ((Extent.newest d false).union (Extent.newest d true)).union (extent.pull CubeSub.weaken)

def pathSide : Wall family (extensionExtent (extent := extent)) :=
  @Wall.union _ _ _ _ (boundary.endpointWalls targetAt allowed).side (boundary.contractionWall targetAt)
    (fun {_} sub => endpointDecidable sub) (boundary.wall_agrees targetAt allowed)

theorem pathSide_onEndpoints (sub : CubeSub (d+1) e)
    (active : ((Extent.newest d false).union (Extent.newest d true)).holds sub) :
    (boundary.pathSide targetAt allowed).value sub (.inl active) =
      (boundary.endpointWalls targetAt allowed).side.value sub active := by
  letI {f} (next : CubeSub (d+1) f) := endpointDecidable next
  exact Wall.union_left (boundary.endpointWalls targetAt allowed).side (boundary.contractionWall targetAt)
    (boundary.wall_agrees targetAt allowed) sub active

theorem pathSide_onGiven (sub : CubeSub (d+1) e) (active : (extent.pull CubeSub.weaken).holds sub) :
    (boundary.pathSide targetAt allowed).value sub (.inr active) =
      (boundary.contractionWall targetAt).value sub active := by
  letI {f} (next : CubeSub (d+1) f) := endpointDecidable next
  exact Wall.union_right (boundary.endpointWalls targetAt allowed).side (boundary.contractionWall targetAt)
    (boundary.wall_agrees targetAt allowed) sub active

def pathBox : Box over (d+1) where
  parameter := (boundary.endpointWalls targetAt allowed).box.parameter
  extent := extensionExtent (extent := extent)
  cap := (boundary.endpointWalls targetAt allowed).cap
  side := boundary.pathSide targetAt allowed
  capAt := (boundary.endpointWalls targetAt allowed).box.capAt
  sideAt sub active := by
    rcases active with endpoints | given
    · rw [boundary.pathSide_onEndpoints targetAt allowed sub endpoints]
      exact (boundary.endpointWalls targetAt allowed).box.sideAt sub endpoints
    · rw [boundary.pathSide_onGiven targetAt allowed sub given]
      exact boundary.contractionWall_sideAt targetAt allowed sub given
  lower sub active := by
    rcases active with endpoints | given
    · change family.restrict ((boundary.pathSide targetAt allowed).value sub (.inl endpoints))
        (CubeSub.close false) = _
      rw [boundary.pathSide_onEndpoints targetAt allowed sub endpoints]
      exact (boundary.endpointWalls targetAt allowed).box.lower sub endpoints
    · change family.restrict ((boundary.pathSide targetAt allowed).value sub (.inr given))
        (CubeSub.close false) = _
      rw [boundary.pathSide_onGiven targetAt allowed sub given]
      exact boundary.contractionWall_lower targetAt sub given

theorem pathAllowed : Cofibrations.original.allows (boundary.pathBox targetAt allowed).extent :=
  Cofibrations.original.union (boundary.endpointWalls targetAt allowed).allowed
    (Cofibrations.original.pull allowed CubeSub.weaken)


def extendedPath : family.At (d+1) := kan.compose (boundary.pathBox targetAt allowed) (boundary.pathAllowed targetAt allowed)

theorem extendedPath_at : over.apply (boundary.extendedPath targetAt allowed) =
    context.restrict (context.restrict parameter (CubeSub.close true)) CubeSub.weaken := by
  refine (kan.atUpper _ _).trans ?_
  change context.restrict (context.restrict (targetLine (context := context) (parameter := parameter))
    CubeSub.weaken.lift) (CubeSub.close true) = _
  rw [← Box.end_restrict]
  exact congrArg (fun value => context.restrict value CubeSub.weaken) (restrict_weaken_close context _ true)

theorem extendedPath_lower :
    family.restrict (boundary.extendedPath targetAt allowed) (CubeSub.close false) = target := by
  let active := Extent.newest_close_active d false
  refine (kan.onSide (boundary.pathBox targetAt allowed) (boundary.pathAllowed targetAt allowed)
    (CubeSub.close false) (.inl (.inl active))).trans ?_
  change family.restrict ((boundary.pathSide targetAt allowed).value (CubeSub.close false) (.inl (.inl active)))
    (CubeSub.close true) = _
  rw [boundary.pathSide_onEndpoints targetAt allowed (CubeSub.close false) (.inl active),
    (boundary.endpointWalls targetAt allowed).side_zero (CubeSub.close false) active]
  change family.restrict (family.restrict (family.restrict target CubeSub.weaken)
    (CubeSub.identity : CubeSub d d).lift) (CubeSub.close true) = _
  rw [cube_lift_identity, family.identity]
  exact restrict_weaken_close family target true

theorem extendedPath_upper :
    family.restrict (boundary.extendedPath targetAt allowed) (CubeSub.close true) =
      kan.lineForward parameter (boundary.extendedSource targetAt allowed)
        (boundary.extendedSource_at targetAt allowed) := by
  let active := Extent.newest_close_active d true
  refine (kan.onSide (boundary.pathBox targetAt allowed) (boundary.pathAllowed targetAt allowed)
    (CubeSub.close true) (.inl (.inr active))).trans ?_
  change family.restrict ((boundary.pathSide targetAt allowed).value (CubeSub.close true) (.inl (.inr active)))
    (CubeSub.close true) = _
  rw [boundary.pathSide_onEndpoints targetAt allowed (CubeSub.close true) (.inr active),
    (boundary.endpointWalls targetAt allowed).side_one (CubeSub.close true) active]
  change family.restrict (family.restrict (boundary.endWallOne targetAt allowed)
    (CubeSub.identity : CubeSub d d).lift) (CubeSub.close true) = _
  rw [cube_lift_identity, family.identity]
  exact (boundary.endWallOne_endpoint targetAt allowed true).trans
    (lineForward_cap_congr parameter (boundary.sourceFill_upper targetAt allowed) _ _)

theorem extendedPath_onSide (sub : CubeSub d e) (active : extent.holds sub) :
    family.restrict (boundary.extendedPath targetAt allowed) sub.lift = boundary.paths.value sub active := by
  have same : exteriorMap sub.lift = sub.thenDo CubeSub.weaken := weaken_lift sub
  have grows := extent.stable active CubeSub.weaken
  have visible : (extent.pull CubeSub.weaken).holds sub.lift := by
    change extent.holds (exteriorMap sub.lift)
    exact same.symm ▸ grows
  refine (kan.onSide (boundary.pathBox targetAt allowed) (boundary.pathAllowed targetAt allowed)
    sub.lift (.inr visible)).trans ?_
  change family.restrict ((boundary.pathSide targetAt allowed).value sub.lift (.inr visible))
    (CubeSub.close true) = _
  rw [boundary.pathSide_onGiven targetAt allowed]
  have pathEq : (boundary.contraction targetAt (exteriorMap sub.lift) visible).path =
      family.restrict (boundary.contraction targetAt sub active).path CubeSub.weaken.lift.lift := by
    exact (boundary.contraction_path_congruent targetAt
      (fun name val => congrArg (fun maps : CubeSub d (e+1) => (maps name).erase.eval val) same)
      visible grows).trans (boundary.contraction_path_pull targetAt sub CubeSub.weaken active grows).symm
  change family.restrict (family.restrict (boundary.contraction targetAt (exteriorMap sub.lift) visible).path
    (FibreAxes.specializePath (.literal 0 true))) (CubeSub.close true) = _
  rw [pathEq, family.compose, family.compose, ← cube_compose, FibreAxes.specialize_collapse]
  let localAt := targetAt_pull targetAt sub
  exact LineFibrePoint.path_heq (thin_endpoint (context := context) (context.restrict parameter sub.lift) true)
    (restrict_weaken_close family (family.restrict target sub) true)
    (kan.lineContractedFibre_one localAt (boundary.point sub active))

private theorem endpointBox_pull (sub : CubeSub d e) :
    (boundary.endpointWalls targetAt allowed).box.pull sub.lift =
      ((boundary.pull sub).endpointWalls (targetAt_pull targetAt sub) (Cofibrations.original.pull allowed sub)).box :=
  ((boundary.endpointWalls targetAt allowed).box_pull sub).trans
    (congrArg TwoWallBox.box (boundary.endpointWalls_pull targetAt allowed sub))

private theorem box_side_eq {first next : Box over d} (equal : first = next) (sub : CubeSub d e)
    (before : first.extent.holds sub) (after : next.extent.holds sub) :
    first.side.value sub before = next.side.value sub after := by
  cases equal
  rfl

private theorem path_given_pull (sub : CubeSub d e) (next : CubeSub (e+1) f)
    (before : (extent.pull CubeSub.weaken).holds (sub.lift.thenDo next))
    (after : ((extent.pull sub).pull CubeSub.weaken).holds next) :
    (boundary.contractionWall targetAt).value (sub.lift.thenDo next) before =
      ((boundary.pull sub).contractionWall (targetAt_pull targetAt sub)).value next after := by
  have same := exteriorMap_lift sub next
  have changeSide : extent.holds (sub.thenDo (exteriorMap next)) := same ▸ before
  change family.restrict (boundary.contraction targetAt (exteriorMap (sub.lift.thenDo next)) before).path
    (FibreAxes.specializePath (next 0)) =
      family.restrict ((boundary.pull sub).contraction (targetAt_pull targetAt sub) (exteriorMap next) after).path
        (FibreAxes.specializePath (next 0))
  refine congrArg (fun value => family.restrict value (FibreAxes.specializePath (next 0))) ?_
  exact (boundary.contraction_path_congruent targetAt
    (fun name val => congrArg (fun maps : CubeSub d f => (maps name).erase.eval val) same) before changeSide).trans
      (boundary.contraction_path_change targetAt sub (exteriorMap next) changeSide)

theorem pathBox_pull (sub : CubeSub d e) :
    (boundary.pathBox targetAt allowed).pull sub.lift =
      (boundary.pull sub).pathBox (targetAt_pull targetAt sub) (Cofibrations.original.pull allowed sub) := by
  let localAt := targetAt_pull targetAt sub
  let localAllowed := Cofibrations.original.pull allowed sub
  have endpoints := boundary.endpointBox_pull targetAt allowed sub
  apply Box.ext_components
  · change ((boundary.endpointWalls targetAt allowed).box.pull sub.lift).parameter =
      ((boundary.pull sub).endpointWalls localAt localAllowed).box.parameter
    exact congrArg Box.parameter endpoints
  · apply Extent.ext_holds
    intro f next
    change ((boundary.endpointWalls targetAt allowed).box.extent.holds (sub.lift.thenDo next) ∨
      extent.holds (exteriorMap (sub.lift.thenDo next))) ↔
      (((boundary.pull sub).endpointWalls localAt localAllowed).box.extent.holds next ∨
        extent.holds (sub.thenDo (exteriorMap next)))
    rw [exteriorMap_lift]
    exact or_congr (by
      change ((boundary.endpointWalls targetAt allowed).box.pull sub.lift).extent.holds next ↔ _
      rw [endpoints]) Iff.rfl
  · change ((boundary.endpointWalls targetAt allowed).box.pull sub.lift).cap =
      ((boundary.pull sub).endpointWalls localAt localAllowed).box.cap
    exact congrArg Box.cap endpoints
  · intro f next before after
    rcases before with endpoint | given
    · have moved : ((boundary.pull sub).endpointWalls localAt localAllowed).box.extent.holds next :=
        (congrArg Box.extent endpoints) ▸ endpoint
      exact (boundary.pathSide_onEndpoints targetAt allowed _ endpoint).trans
        ((box_side_eq endpoints next endpoint moved).trans
          ((boundary.pull sub).pathSide_onEndpoints localAt localAllowed next moved).symm)
    · have moved : ((extent.pull sub).pull CubeSub.weaken).holds next := by
        change extent.holds (sub.thenDo (exteriorMap next))
        exact exteriorMap_lift sub next ▸ given
      exact (boundary.pathSide_onGiven targetAt allowed _ given).trans
        ((boundary.path_given_pull targetAt sub next given moved).trans
          ((boundary.pull sub).pathSide_onGiven localAt localAllowed next moved).symm)

theorem extendedPath_natural (sub : CubeSub d e) :
    family.restrict (boundary.extendedPath targetAt allowed) sub.lift =
      (boundary.pull sub).extendedPath (targetAt_pull targetAt sub) (Cofibrations.original.pull allowed sub) :=
  (kan.natural (boundary.pathBox targetAt allowed) (boundary.pathAllowed targetAt allowed) sub.lift).trans
    (kan.compose_equal (boundary.pathBox_pull targetAt allowed sub) _ _)

/-- CCHM Lemma 7 for the fibre of the actual forward transport. Fill the
    contracting side in the lower type and then compose its path coordinate
    with both endpoint walls, one of which uses that same lower filler. -/
def extend : LineFibrePoint kan parameter target where
  source := boundary.extendedSource targetAt allowed
  sourceAt := boundary.extendedSource_at targetAt allowed
  path := boundary.extendedPath targetAt allowed
  pathAt := boundary.extendedPath_at targetAt allowed
  lower := boundary.extendedPath_lower targetAt allowed
  upper := boundary.extendedPath_upper targetAt allowed

theorem extend_source_onSide (sub : CubeSub d e) (active : extent.holds sub) :
    family.restrict (boundary.extend targetAt allowed).source sub = boundary.sources.value sub active :=
  boundary.extendedSource_onSide targetAt allowed sub active

theorem extend_path_onSide (sub : CubeSub d e) (active : extent.holds sub) :
    family.restrict (boundary.extend targetAt allowed).path sub.lift = boundary.paths.value sub active :=
  boundary.extendedPath_onSide targetAt allowed sub active

theorem extend_natural (sub : CubeSub d e) :
    (boundary.extend targetAt allowed).pull sub =
      (boundary.pull sub).extend (targetAt_pull targetAt sub) (Cofibrations.original.pull allowed sub) :=
  eq_of_heq (LineFibrePoint.heq_fields rfl rfl (boundary.extendedSource_natural targetAt allowed sub)
    (boundary.extendedPath_natural targetAt allowed sub))

end LineFibreBoundary

end NatCubical.Glue.Sections
