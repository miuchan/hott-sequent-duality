import CubicalPresheafLineExtension
import CubicalRelativeTypes

namespace NatCubical.Glue.Sections

open BoundSides (CubeSub Dimension)

universe u v w

/-- The ambient family of a dependent path is evaluated along an actual
    line, with natural endpoint sections over the two closed ends. -/
structure PathLine (base : Presheaf.{w}) {family : Presheaf.{u}} {context : Presheaf.{v}}
    (over : Map family context) where
  line : ∀ {d : Nat}, base.At d → context.At (d+1)
  natural : ∀ {d e : Nat} (parameter : base.At d) (sub : CubeSub d e),
    context.restrict (line parameter) sub.lift = line (base.restrict parameter sub)
  endpoint : Bool → Map base family
  endpoint_at : ∀ {d : Nat} (side : Bool) (parameter : base.At d),
    over.apply ((endpoint side).apply parameter) = context.restrict (line parameter) (CubeSub.close side)

namespace PathLine

variable {base : Presheaf.{w}} {family : Presheaf.{u}} {context : Presheaf.{v}} {over : Map family context}
variable (data : PathLine base over)

structure Member {d : Nat} (parameter : base.At d) where
  value : family.At (d+1)
  atLine : over.apply value = data.line parameter
  endpoint : ∀ side, family.restrict value (CubeSub.close side) = (data.endpoint side).apply parameter

namespace Member

variable {data} {d e : Nat} {parameter : base.At d}

theorem heq_value {next : base.At d} {left : data.Member parameter} {right : data.Member next}
    (parameters : parameter = next) (values : left.value = right.value) : HEq left right := by
  subst next
  cases left
  cases right
  cases values
  rfl

def restrict (member : data.Member parameter) (sub : CubeSub d e) : data.Member (base.restrict parameter sub) where
  value := family.restrict member.value sub.lift
  atLine := ((over.natural member.value sub.lift).symm.trans
    (congrArg (fun parameter => context.restrict parameter sub.lift) member.atLine)).trans (data.natural parameter sub)
  endpoint side := (Box.end_restrict member.value sub side).symm.trans
    ((congrArg (fun value => family.restrict value sub) (member.endpoint side)).trans
      ((data.endpoint side).natural parameter sub))

def evaluate (member : data.Member parameter) (position : Dimension d) : family.At d :=
  family.restrict member.value (FibreAxes.specialize position)

theorem evaluate_endpoint (member : data.Member parameter) (side : Bool) :
    member.evaluate (if side then .top else .bottom) = (data.endpoint side).apply parameter := by
  cases side <;> exact member.endpoint _

theorem evaluate_at (member : data.Member parameter) (position : Dimension d) :
    over.apply (member.evaluate position) = context.restrict (data.line parameter) (FibreAxes.specialize position) :=
  (over.natural member.value _).symm.trans
    (congrArg (fun value => context.restrict value (FibreAxes.specialize position)) member.atLine)

theorem specialize_restrict (position : Dimension d) (sub : CubeSub d e) :
    (FibreAxes.specialize position).thenDo sub = sub.lift.thenDo (FibreAxes.specialize (position.subst sub)) := by
  funext name
  refine Fin.cases rfl (fun old => ?_) name
  change sub old = ((sub old).subst CubeSub.weaken).subst (FibreAxes.specialize (position.subst sub))
  rw [Dimension.subst_compose, FibreAxes.weaken_specialize, Dimension.subst_identity]

theorem evaluate_natural (member : data.Member parameter) (position : Dimension d) (sub : CubeSub d e) :
    family.restrict (member.evaluate position) sub = (member.restrict sub).evaluate (position.subst sub) := by
  unfold evaluate
  change family.restrict (family.restrict member.value (FibreAxes.specialize position)) sub =
    family.restrict (family.restrict member.value sub.lift) (FibreAxes.specialize (position.subst sub))
  rw [family.compose, family.compose, specialize_restrict]

end Member

def displayed : Displayed.{w,u} base where
  fibre := data.Member
  restrict := Member.restrict
  identity := by
    intro d parameter member
    change data.Member parameter at member
    apply Member.heq_value (base.identity parameter)
    change family.restrict member.value CubeSub.identity.lift = member.value
    rw [cube_lift_identity, family.identity]
  compose := by
    intro d e f parameter member first next
    change data.Member parameter at member
    apply Member.heq_value (base.compose parameter first next)
    change family.restrict (family.restrict member.value first.lift) next.lift =
      family.restrict member.value (first.thenDo next).lift
    rw [family.compose, CubeSub.lift_compose]
  congruent := by
    intro d e parameter member first next same
    change data.Member parameter at member
    exact Member.heq_value (base.congruent parameter same) (family.congruent member.value same.lift)

/-- Constant ambient line over each parameter gives the ordinary
    homogeneous path family. -/
def homogeneous (endpoints : Bool → Map context family)
    (overEndpoint : ∀ {d : Nat} (side : Bool) (parameter : context.At d),
      over.apply ((endpoints side).apply parameter) = parameter) : PathLine context over where
  line parameter := context.restrict parameter CubeSub.weaken
  natural parameter sub := restrict_weaken_lift context parameter sub
  endpoint := endpoints
  endpoint_at side parameter := (overEndpoint side parameter).trans
    (restrict_weaken_close context parameter side).symm

end PathLine

namespace SquareAxes

/-- Move the path axis past the filling axis, then evaluate it over an
    arbitrary exterior substitution. -/
theorem swap_specialize (sub : CubeSub (d+1) e) :
    (swapFresh d).thenDo sub.lift =
    (exteriorMap sub).lift.lift.thenDo (FibreAxes.specializePath (sub 0)) := by
  funext name
  refine Fin.cases rfl (fun shifted => ?_) name
  refine Fin.cases rfl (fun old => ?_) shifted
  change (sub old.succ).subst CubeSub.weaken =
    (((sub old.succ).subst CubeSub.weaken).subst CubeSub.weaken).subst (FibreAxes.specializePath (sub 0))
  rw [Dimension.subst_compose, FibreAxes.weaken_specializePath, Dimension.subst_identity]

theorem swap_specialize_endpoint (side : Bool) (sub : CubeSub (d+1) e)
    (active : (Extent.newest d side).holds sub) :
    CubeEquivalent ((swapFresh d).thenDo sub.lift) ((CubeSub.close side).thenDo (exteriorMap sub).lift) := by
  rw [swap_specialize, ← CubeSub.lift_close]
  exact (FibreAxes.specializePath_face side sub active).before _

end SquareAxes

namespace PathLine

open SquareAxes

variable {base : Presheaf.{w}} {family : Presheaf.{u}} {context : Presheaf.{v}} {over : Map family context}
variable (data : PathLine base over) (box : Box data.displayed.projection d)

private theorem cap_parameter : box.cap.1 = base.restrict box.parameter (CubeSub.close false) :=
  box.capAt

private theorem wall_parameter (sub : CubeSub d e) (active : box.extent.holds sub) :
    (box.side.value sub active).1 = base.restrict box.parameter sub.lift :=
  box.sideAt sub active

private def ambientParameter : context.At ((d+1)+1) :=
  context.restrict (data.line box.parameter) (swapFresh d)

private def endpointWall (side : Bool) : Wall family (Extent.newest d side) :=
  Wall.atNewest ((data.endpoint side).apply box.parameter) side

private def givenWall : Wall family (box.extent.pull CubeSub.weaken) where
  value sub active := family.restrict (box.side.value (exteriorMap sub) active).2.value
    (FibreAxes.specializePath (sub 0))
  natural sub next active after := by
    have middle := box.extent.stable active next
    have moved : (exteriorMap sub).thenDo next = exteriorMap (sub.thenDo next) :=
      cube_compose CubeSub.weaken sub next
    have raw := congrArg (fun (member : data.displayed.total.At _) => member.2.value)
      ((box.side.natural (exteriorMap sub) next active middle).trans
        (box.side.value_congr moved middle after))
    change family.restrict (family.restrict _ (FibreAxes.specializePath (sub 0))) next.lift =
      family.restrict (box.side.value (exteriorMap (sub.thenDo next)) after).2.value
        (FibreAxes.specializePath ((sub 0).subst next))
    rw [family.compose, FibreAxes.specializePath_natural, ← family.compose]
    exact congrArg (fun value => family.restrict value (FibreAxes.specializePath ((sub 0).subst next))) raw
  congruent same active after := by
    rename_i e before next
    refine (family.congruent _ (FibreAxes.specializePath_congruent (same 0))).trans ?_
    exact congrArg (fun (member : data.displayed.total.At _) =>
      family.restrict member.2.value (FibreAxes.specializePath (next 0)))
      (box.side.congruent (same.before CubeSub.weaken) active after)

private theorem endpoints_disagree (sub : CubeSub (d+1) e)
    (zero : (Extent.newest d false).holds sub) (one : (Extent.newest d true).holds sub) :
    (data.endpointWall box false).value sub zero = (data.endpointWall box true).value sub one :=
  (Extent.newest_disjoint sub zero one).elim

private abbrev endpointExtent (d : Nat) :=
  (Extent.newest d false).union (Extent.newest d true)

private theorem endpointActive (side : Bool) (sub : CubeSub (d+1) e) (active : (Extent.newest d side).holds sub) :
    (endpointExtent d).holds sub := by
  cases side
  · exact Or.inl active
  · exact Or.inr active

private def endpointSides : Wall family (endpointExtent d) :=
  @Wall.union _ _ _ _ (data.endpointWall box false) (data.endpointWall box true)
    (fun {_} sub => Extent.newestDecidable false sub) (data.endpoints_disagree box)

private theorem endpointSides_on (side : Bool) (sub : CubeSub (d+1) e)
    (active : (Extent.newest d side).holds sub) :
    (data.endpointSides box).value sub (endpointActive side sub active) =
      (data.endpointWall box side).value sub active := by
  letI {e} (next : CubeSub (d+1) e) := Extent.newestDecidable false next
  cases side
  · exact Wall.union_left (data.endpointWall box false) (data.endpointWall box true)
      (data.endpoints_disagree box) sub active
  · exact Wall.union_right (data.endpointWall box false) (data.endpointWall box true)
      (data.endpoints_disagree box) sub active

private theorem givenWall_endpoint (side : Bool) (sub : CubeSub (d+1) e)
    (endpoint : (Extent.newest d side).holds sub) (active : (box.extent.pull CubeSub.weaken).holds sub) :
    (data.givenWall box).value sub active = (data.endpointWall box side).value sub endpoint := by
  let provided := box.side.value (exteriorMap sub) active
  exact (family.congruent provided.2.value (FibreAxes.specializePath_face side sub endpoint)).trans
    ((provided.2.endpoint side).trans
      ((congrArg (data.endpoint side).apply (data.wall_parameter box (exteriorMap sub) active)).trans
        ((data.endpoint side).natural box.parameter (exteriorMap sub).lift).symm))

private theorem walls_agree (sub : CubeSub (d+1) e)
    (endpoint : (endpointExtent d).holds sub) (active : (box.extent.pull CubeSub.weaken).holds sub) :
    (data.endpointSides box).value sub endpoint = (data.givenWall box).value sub active := by
  rcases endpoint with zero | one
  · exact (data.endpointSides_on box false sub zero).trans (data.givenWall_endpoint box false sub zero active).symm
  · exact (data.endpointSides_on box true sub one).trans (data.givenWall_endpoint box true sub one active).symm

private def endpointsDecidable (sub : CubeSub (d+1) e) :
    Decidable ((endpointExtent d).holds sub) :=
  @instDecidableOr _ _ (Extent.newestDecidable false sub) (Extent.newestDecidable true sub)

private abbrev enlargedExtent := (endpointExtent d).union (box.extent.pull CubeSub.weaken)

private def side : Wall family (data.enlargedExtent box) :=
  @Wall.union _ _ _ _ (data.endpointSides box) (data.givenWall box)
    (fun {_} sub => endpointsDecidable sub) (data.walls_agree box)

private theorem side_on_endpoint (which : Bool) (sub : CubeSub (d+1) e)
    (active : (Extent.newest d which).holds sub) :
    (data.side box).value sub (.inl (endpointActive which sub active)) =
      (data.endpointWall box which).value sub active := by
  letI {e} (next : CubeSub (d+1) e) := endpointsDecidable next
  exact (Wall.union_left (data.endpointSides box) (data.givenWall box) (data.walls_agree box) sub _).trans
    (data.endpointSides_on box which sub active)

private theorem side_on_given (sub : CubeSub (d+1) e) (active : (box.extent.pull CubeSub.weaken).holds sub) :
    (data.side box).value sub (.inr active) = (data.givenWall box).value sub active := by
  letI {e} (next : CubeSub (d+1) e) := endpointsDecidable next
  exact Wall.union_right (data.endpointSides box) (data.givenWall box) (data.walls_agree box) sub active

private theorem cap_at :
    over.apply box.cap.2.value = context.restrict (data.ambientParameter box) (CubeSub.close false) := by
  unfold ambientParameter
  rw [context.compose, swap_close]
  exact box.cap.2.atLine.trans ((congrArg data.line (data.cap_parameter box)).trans
    (data.natural box.parameter (CubeSub.close false)).symm)

private theorem endpoint_at_line (which : Bool) (sub : CubeSub (d+1) e)
    (active : (Extent.newest d which).holds sub) :
    over.apply ((data.endpointWall box which).value sub active) =
      context.restrict (data.ambientParameter box) sub.lift := by
  change over.apply (family.restrict ((data.endpoint which).apply box.parameter) (exteriorMap sub).lift) = _
  rw [← over.natural, data.endpoint_at, context.compose]
  unfold ambientParameter
  rw [context.compose]
  exact (context.congruent _ (swap_specialize_endpoint which sub active)).symm

private theorem given_at_line (sub : CubeSub (d+1) e)
    (active : (box.extent.pull CubeSub.weaken).holds sub) :
    over.apply ((data.givenWall box).value sub active) = context.restrict (data.ambientParameter box) sub.lift := by
  let given := box.side.value (exteriorMap sub) active
  change over.apply (family.restrict given.2.value (FibreAxes.specializePath (sub 0))) = _
  rw [← over.natural, given.2.atLine, data.wall_parameter box (exteriorMap sub) active,
    ← data.natural, context.compose]
  unfold ambientParameter
  rw [context.compose, swap_specialize]

private theorem endpoint_lower (which : Bool) (sub : CubeSub (d+1) e)
    (active : (Extent.newest d which).holds sub) :
    family.restrict ((data.endpointWall box which).value sub active) (CubeSub.close false) =
      family.restrict box.cap.2.value sub := by
  change family.restrict (family.restrict ((data.endpoint which).apply box.parameter) (exteriorMap sub).lift)
    (CubeSub.close false) = _
  rw [← Box.end_restrict]
  have rawLower := ((data.endpoint which).natural box.parameter (CubeSub.close false)).trans
    ((congrArg (data.endpoint which).apply (data.cap_parameter box).symm).trans (box.cap.2.endpoint which).symm)
  exact (congrArg (fun value => family.restrict value (exteriorMap sub)) rawLower).trans
    ((family.compose _ _ _).trans (family.congruent _ (Extent.factor_newest which sub active)))

private theorem given_lower (sub : CubeSub (d+1) e)
    (active : (box.extent.pull CubeSub.weaken).holds sub) :
    family.restrict ((data.givenWall box).value sub active) (CubeSub.close false) =
      family.restrict box.cap.2.value sub := by
  have cap := congrArg (fun (member : data.displayed.total.At _) => member.2.value) (box.lower (exteriorMap sub) active)
  change family.restrict (box.side.value (exteriorMap sub) active).2.value (CubeSub.close false).lift =
    family.restrict box.cap.2.value (exteriorMap sub).lift at cap
  change family.restrict (family.restrict (box.side.value (exteriorMap sub) active).2.value
    (FibreAxes.specializePath (sub 0))) (CubeSub.close false) = _
  rw [family.compose, FibreAxes.specializePath_close, ← family.compose, cap, family.compose, FibreAxes.lift_specialize_exterior]

def compositionBox : Box over (d+1) where
  parameter := data.ambientParameter box
  extent := data.enlargedExtent box
  cap := box.cap.2.value
  side := data.side box
  capAt := data.cap_at box
  sideAt sub active := by
    change over.apply ((data.side box).value sub active) = _
    rcases active with (zero | one) | given
    · exact (congrArg over.apply (data.side_on_endpoint box false sub zero)).trans (data.endpoint_at_line box false sub zero)
    · exact (congrArg over.apply (data.side_on_endpoint box true sub one)).trans (data.endpoint_at_line box true sub one)
    · exact (congrArg over.apply (data.side_on_given box sub given)).trans (data.given_at_line box sub given)
  lower sub active := by
    change family.restrict ((data.side box).value sub active) (CubeSub.close false) = _
    rcases active with (zero | one) | given
    · exact (congrArg (fun value => family.restrict value (CubeSub.close false))
        (data.side_on_endpoint box false sub zero)).trans (data.endpoint_lower box false sub zero)
    · exact (congrArg (fun value => family.restrict value (CubeSub.close false))
        (data.side_on_endpoint box true sub one)).trans (data.endpoint_lower box true sub one)
    · exact (congrArg (fun value => family.restrict value (CubeSub.close false))
        (data.side_on_given box sub given)).trans (data.given_lower box sub given)

theorem compositionBox_allowed (allowed : Cofibrations.original.allows box.extent) :
    Cofibrations.original.allows (data.compositionBox box).extent :=
  Cofibrations.original.union
    (Cofibrations.original.union (Extent.newest_allowed d false) (Extent.newest_allowed d true))
    (Cofibrations.original.pull allowed CubeSub.weaken)

/-- At either path endpoint the assembled side is the specified endpoint
section restricted in the remaining directions. -/
theorem compositionBox_side_atEndpoint (which : Bool) (sub : CubeSub (d+1) e)
    (active : (Extent.newest d which).holds sub)
    (inside : (data.compositionBox box).extent.holds sub) :
    (data.compositionBox box).side.value sub inside =
      family.restrict ((data.endpoint which).apply box.parameter) (exteriorMap sub).lift :=
  data.side_on_endpoint box which sub active

/-- On the exterior side the assembled side specializes the supplied
whole path at the visible path coordinate of the incoming cube. -/
theorem compositionBox_side_atGiven (sub : CubeSub (d+1) e)
    (active : (box.extent.pull CubeSub.weaken).holds sub)
    (inside : (data.compositionBox box).extent.holds sub) :
    (data.compositionBox box).side.value sub inside =
      family.restrict (box.side.value (exteriorMap sub) active).2.value (FibreAxes.specializePath (sub 0)) :=
  data.side_on_given box sub active

private theorem endpointWall_pull (sub : CubeSub d e) (which : Bool) (next : CubeSub (e+1) f)
    (before : (Extent.newest d which).holds (sub.lift.thenDo next))
    (after : (Extent.newest e which).holds next) :
    (data.endpointWall box which).value (sub.lift.thenDo next) before =
      (data.endpointWall (box.pull sub) which).value next after := by
  change family.restrict ((data.endpoint which).apply box.parameter) (exteriorMap (sub.lift.thenDo next)).lift =
    family.restrict ((data.endpoint which).apply (base.restrict box.parameter sub.lift)) (exteriorMap next).lift
  rw [exteriorMap_lift, ← CubeSub.lift_compose, ← family.compose]
  exact congrArg (fun value => family.restrict value (exteriorMap next).lift)
    ((data.endpoint which).natural box.parameter sub.lift)

private theorem givenWall_pull (sub : CubeSub d e) (next : CubeSub (e+1) f)
    (before : (box.extent.pull CubeSub.weaken).holds (sub.lift.thenDo next))
    (after : ((box.pull sub).extent.pull CubeSub.weaken).holds next) :
    (data.givenWall box).value (sub.lift.thenDo next) before =
      (data.givenWall (box.pull sub)).value next after := by
  change family.restrict (box.side.value (exteriorMap (sub.lift.thenDo next)) before).2.value
      (FibreAxes.specializePath (next 0)) =
    family.restrict (box.side.value (sub.thenDo (exteriorMap next)) after).2.value
      (FibreAxes.specializePath (next 0))
  exact congrArg (fun (member : data.displayed.total.At _) =>
    family.restrict member.2.value (FibreAxes.specializePath (next 0)))
    (box.side.value_congr (exteriorMap_lift sub next) before after)

/-- Assembly preserves every substitution in the exterior variables with
    both fresh directions retained. -/
theorem compositionBox_pull (sub : CubeSub d e) :
    (data.compositionBox box).pull sub.lift = data.compositionBox (box.pull sub) := by
  apply Box.ext_components
  · change context.restrict (context.restrict (data.line box.parameter) (swapFresh d)) sub.lift.lift =
      context.restrict (data.line (base.restrict box.parameter sub.lift)) (swapFresh e)
    rw [context.compose, swap_lift_lift, ← context.compose, data.natural]
  · apply Extent.ext_holds
    intro f next
    change (((Extent.newest d false).holds (sub.lift.thenDo next) ∨
      (Extent.newest d true).holds (sub.lift.thenDo next)) ∨ box.extent.holds (exteriorMap (sub.lift.thenDo next))) ↔
      (((Extent.newest e false).holds next ∨ (Extent.newest e true).holds next) ∨
        box.extent.holds (sub.thenDo (exteriorMap next)))
    rw [exteriorMap_lift]
    exact or_congr (or_congr ((Extent.newest_holds _ _).trans (Extent.newest_holds _ _).symm)
      ((Extent.newest_holds _ _).trans (Extent.newest_holds _ _).symm)) Iff.rfl
  · rfl
  · intro f next before after
    rcases before with (zero | one) | given
    · have moved : (Extent.newest e false).holds next :=
        ((Extent.newest_holds _ _).trans (Extent.newest_holds _ _).symm).mp zero
      exact (data.side_on_endpoint box false _ zero).trans
        ((data.endpointWall_pull box sub false next zero moved).trans
          (data.side_on_endpoint (box.pull sub) false next moved).symm)
    · have moved : (Extent.newest e true).holds next :=
        ((Extent.newest_holds _ _).trans (Extent.newest_holds _ _).symm).mp one
      exact (data.side_on_endpoint box true _ one).trans
        ((data.endpointWall_pull box sub true next one moved).trans
          (data.side_on_endpoint (box.pull sub) true next moved).symm)
    · have moved : ((box.pull sub).extent.pull CubeSub.weaken).holds next := by
        change box.extent.holds (sub.thenDo (exteriorMap next))
        exact exteriorMap_lift sub next ▸ given
      exact (data.side_on_given box _ given).trans
        ((data.givenWall_pull box sub next given moved).trans (data.side_on_given (box.pull sub) next moved).symm)

variable (ambient : Kan Cofibrations.original over) (allowed : Cofibrations.original.allows box.extent)

private abbrev output :=
  ambient.compose (data.compositionBox box) (data.compositionBox_allowed box allowed)

private theorem output_line : over.apply (data.output box ambient allowed) = data.line box.upper := by
  refine (ambient.atUpper (data.compositionBox box) _).trans ?_
  change context.restrict (context.restrict (data.line box.parameter) (swapFresh d)) (CubeSub.close true) =
    data.line (base.restrict box.parameter (CubeSub.close true))
  rw [context.compose, swap_close, data.natural]

private theorem output_endpoint (which : Bool) :
    family.restrict (data.output box ambient allowed) (CubeSub.close which) = (data.endpoint which).apply box.upper := by
  let atFace := Extent.newest_close_active d which
  let sub : CubeSub (d+1) d := CubeSub.close which
  have exterior : exteriorMap sub = CubeSub.identity := weaken_close d which
  refine (ambient.onSide (data.compositionBox box) (data.compositionBox_allowed box allowed)
    sub (.inl (endpointActive which sub atFace))).trans ?_
  change family.restrict ((data.side box).value sub (.inl (endpointActive which sub atFace)))
    (CubeSub.close true) = _
  refine (congrArg (fun value => family.restrict value (CubeSub.close true))
    (data.side_on_endpoint box which sub atFace)).trans ?_
  change family.restrict (family.restrict ((data.endpoint which).apply box.parameter) (exteriorMap sub).lift)
    (CubeSub.close true) = _
  rw [exterior, cube_lift_identity, family.identity]
  exact (data.endpoint which).natural box.parameter (CubeSub.close true)

def composeMember : data.Member box.upper where
  value := data.output box ambient allowed
  atLine := data.output_line box ambient allowed
  endpoint := data.output_endpoint box ambient allowed

private theorem output_full (active : box.extent.holds CubeSub.identity) :
    data.output box ambient allowed = ((box.side.endpoint true).value CubeSub.identity active).2.value := by
  let sub : CubeSub (d+1) (d+1) := CubeSub.identity
  have exterior : exteriorMap sub = (CubeSub.weaken : CubeSub d (d+1)) := cube_right_identity CubeSub.weaken
  have expanded := box.extent.stable active CubeSub.weaken
  have given : (box.extent.pull CubeSub.weaken).holds sub := exterior.symm ▸ expanded
  refine (ambient.full (data.compositionBox box) (data.compositionBox_allowed box allowed) (.inr given)).trans ?_
  change family.restrict ((data.side box).value sub (.inr given)) (CubeSub.close true) = _
  refine (congrArg (fun value => family.restrict value (CubeSub.close true))
    (data.side_on_given box sub given)).trans ?_
  have sideValue : box.side.value (exteriorMap sub) given =
      data.displayed.total.restrict (box.side.value CubeSub.identity active) CubeSub.weaken.lift :=
    (box.side.value_congr (exterior.trans (cube_left_identity CubeSub.weaken).symm) given expanded).trans
      (box.side.natural CubeSub.identity CubeSub.weaken active expanded).symm
  have raw := congrArg (fun (member : data.displayed.total.At _) => member.2.value) sideValue
  change (box.side.value (exteriorMap sub) given).2.value =
    family.restrict (box.side.value CubeSub.identity active).2.value CubeSub.weaken.lift.lift at raw
  change family.restrict (family.restrict (box.side.value (exteriorMap sub) given).2.value
    (FibreAxes.specializePath (.literal 0 true))) (CubeSub.close true) =
    family.restrict (box.side.value CubeSub.identity active).2.value (CubeSub.close true).lift
  rw [raw, family.compose, family.compose, ← cube_compose, FibreAxes.specialize_collapse]

/-- Uniform relative Kan composition for a family of dependent paths. -/
def kan (ambient : Kan Cofibrations.original over) : Kan Cofibrations.original data.displayed.projection where
  compose box allowed := ⟨box.upper, data.composeMember box ambient allowed⟩
  atUpper _ _ := rfl
  natural box allowed sub := by
    have equality := Box.end_restrict box.parameter sub true
    refine Sigma.ext equality (Member.heq_value equality ?_)
    change family.restrict (data.output box ambient allowed) sub.lift =
      data.output (box.pull sub) ambient (Cofibrations.original.pull allowed sub)
    exact (ambient.natural (data.compositionBox box) _ sub.lift).trans
      (ambient.compose_equal (data.compositionBox_pull box sub) _ _)
  full box allowed active := by
    have atOuter : (box.side.value CubeSub.identity active).1 = box.parameter := by
      refine (data.wall_parameter box CubeSub.identity active).trans ?_
      rw [cube_lift_identity, base.identity]
    have endpoints : box.upper = ((box.side.endpoint true).value CubeSub.identity active).1 :=
      (congrArg (fun parameter => base.restrict parameter (CubeSub.close true)) atOuter).symm
    exact Sigma.ext endpoints (Member.heq_value endpoints (data.output_full box ambient allowed active))

def fibrant (ambient : Kan Cofibrations.original over) : Fibrant.{w,u} base :=
  ⟨data.displayed, data.kan ambient⟩

end PathLine


end NatCubical.Glue.Sections
