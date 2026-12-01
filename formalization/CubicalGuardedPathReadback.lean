import CubicalGuardedReadback
import CubicalPresheafPathKan

namespace NatCubical.Glue.Sections.GuardedReadback

open BoundSides (CubeSub Dimension)
open FibreAxes (specialize)

universe u v w x y

variable {base : Presheaf.{w}} {family : Presheaf.{u}} {context : Presheaf.{v}} {over : Map family context}
  {shell : Presheaf.{x}} {resultShell : Presheaf.{y}} {parameter : base.At d}
  (data : PathLine base over)

def endpointGuard (position : Dimension d) (side : Bool) : GeneratedGuard d :=
  .equal position (if side then .top else .bottom)

private theorem specialize_congruent {first next : Dimension d}
    (same : ∀ valuation, first.erase.eval valuation = next.erase.eval valuation) :
    CubeEquivalent (specialize first) (specialize next) := by
  intro name
  exact Fin.cases same (fun _ _ => rfl) name

private theorem endpointSelected {position : Dimension d} {sub : CubeSub d e} {side : Bool}
    (active : (endpointGuard position side).extent.holds sub) :
    CubeEquivalent (specialize (position.subst sub)) (CubeSub.close side) := by
  cases side with
  | false => exact specialize_congruent active
  | true => exact specialize_congruent active

private theorem endpointsDisjoint {position : Dimension d} {sub : CubeSub d e}
    (zero : (endpointGuard position false).extent.holds sub) (one : (endpointGuard position true).extent.holds sub) :
    False := by
  have left := endpointSelected zero 0 (fun _ => false)
  have right := endpointSelected one 0 (fun _ => false)
  exact Bool.noConfusion (left.symm.trans right)

def pathIndex (parameter : base.At d) (position : Dimension d) : context.At d :=
  context.restrict (data.line parameter) (specialize position)

private theorem index_at (parameter : base.At d) (position : Dimension d) (sub : CubeSub d e) :
    context.restrict (data.line (base.restrict parameter sub)) (specialize (position.subst sub)) =
      context.restrict (pathIndex data parameter position) sub := by
  unfold pathIndex
  rw [← data.natural parameter sub, context.compose, context.compose, PathLine.Member.specialize_restrict]

private def eval (path : data.displayed.total.At d) (position : Dimension d) : family.At d :=
  path.2.evaluate position

private theorem eval_eq {first next : data.displayed.total.At d} (same : first = next)
    {r s : Dimension d} (samePosition : r = s) : eval data first r = eval data next s := by
  subst next
  subst s
  rfl

private theorem eval_cube_congruent {position : Dimension d} {sub next : CubeSub d e}
    (value : data.displayed.total.At e) (same : CubeEquivalent sub next) :
    eval data value (position.subst sub) = eval data value (position.subst next) := by
  let point : CubeSub 1 d := fun _ => position
  exact family.congruent value.2.value (specialize_congruent ((same.before point) 0))

def evalOnGuard (path : Neutral shell data.displayed.projection parameter) (position : Dimension d) :
    Anchored over (pathIndex data parameter position) path.guard.extent where
  value sub active := eval data (path.onGuard.value sub active) (position.subst sub)
  atParameter sub active := by
    have localAnchor : (path.onGuard.value sub active).1 = base.restrict parameter sub :=
      path.onGuard.atParameter sub active
    exact ((path.onGuard.value sub active).2.evaluate_at (position.subst sub)).trans
      ((congrArg (fun q => context.restrict (data.line q) (specialize (position.subst sub))) localAnchor).trans
        (index_at data parameter position sub))
  natural sub next before after :=
    ((path.onGuard.value sub before).2.evaluate_natural (position.subst sub) next).trans
      (eval_eq data (path.onGuard.natural sub next before after) (position.subst_compose sub next))
  congruent {e} {sub next} same before after :=
    (eval_cube_congruent data (path.onGuard.value sub before) same).trans
      (eval_eq data (path.onGuard.congruent same before after) rfl)

def evalOnEndpoint (position : Dimension d) (side : Bool) :
    Anchored over (pathIndex data parameter position) (endpointGuard position side).extent where
  value sub _ := (data.endpoint side).apply (base.restrict parameter sub)
  atParameter sub active := (data.endpoint_at side (base.restrict parameter sub)).trans
    ((context.congruent (data.line (base.restrict parameter sub)) (endpointSelected active)).symm.trans
      (index_at data parameter position sub))
  natural sub next _ _ := ((data.endpoint side).natural (base.restrict parameter sub) next).trans
    (congrArg (data.endpoint side).apply (base.compose parameter sub next))
  congruent same _ _ := congrArg (data.endpoint side).apply (base.congruent parameter same)

theorem evalOnGuard_endpoint (path : Neutral shell data.displayed.projection parameter)
    (position : Dimension d) (side : Bool) (sub : CubeSub d e)
    (computed : path.guard.extent.holds sub) (onEnd : (endpointGuard position side).extent.holds sub) :
    (evalOnGuard data path position).value sub computed =
      (evalOnEndpoint (parameter := parameter) data position side).value sub onEnd := by
  let chosen := path.onGuard.value sub computed
  have named : chosen.1 = base.restrict parameter sub := path.onGuard.atParameter sub computed
  exact (family.congruent chosen.2.value (endpointSelected onEnd)).trans
    ((chosen.2.endpoint side).trans (congrArg (data.endpoint side).apply named))

private def endpoints (position : Dimension d) :
    Anchored over (pathIndex data parameter position)
      (.join (endpointGuard position false) (endpointGuard position true) : GeneratedGuard d).extent :=
  (evalOnEndpoint data position false).union (evalOnEndpoint data position true)
    (Neutral.test (endpointGuard position false)) (fun _ atZero atOne => (endpointsDisjoint atZero atOne).elim)

private theorem evalOnGuard_endpoints (path : Neutral shell data.displayed.projection parameter)
    (position : Dimension d) (sub : CubeSub d e) (computed : path.guard.extent.holds sub)
    (onEnd : (.join (endpointGuard position false) (endpointGuard position true) : GeneratedGuard d).extent.holds sub) :
    (evalOnGuard data path position).value sub computed =
      (endpoints (parameter := parameter) data position).value sub onEnd := by
  rcases onEnd with zero | one
  · exact (evalOnGuard_endpoint data path position false sub computed zero).trans
      ((evalOnEndpoint (parameter := parameter) data position false).union_left
        (evalOnEndpoint data position true) (Neutral.test (endpointGuard position false))
        (fun _ atZero atOne => (endpointsDisjoint atZero atOne).elim) sub zero).symm
  · exact (evalOnGuard_endpoint data path position true sub computed one).trans
      ((evalOnEndpoint (parameter := parameter) data position false).union_right
        (evalOnEndpoint data position true) (Neutral.test (endpointGuard position false))
        (fun _ atZero atOne => (endpointsDisjoint atZero atOne).elim) sub one).symm

/-- A dormant path application reads by its spine, with three possible
sources of computation retained for future cube restrictions. -/
def pathApply (path : Neutral shell data.displayed.projection parameter) (position : Dimension d)
    (spine : resultShell.At d) :
    Neutral resultShell over (pathIndex data parameter position) where
  spine := spine
  guard := .join path.guard (.join (endpointGuard position false) (endpointGuard position true))
  onGuard := (evalOnGuard data path position).union (endpoints data position)
    (Neutral.test path.guard) (evalOnGuard_endpoints data path position)

theorem pathApply_onGuard (path : Neutral shell data.displayed.projection parameter) (position : Dimension d)
    (spine : resultShell.At d) (sub : CubeSub d e) (active : path.guard.extent.holds sub) :
    (pathApply data path position spine).read sub =
      .inr (eval data (path.onGuard.value sub active) (position.subst sub)) := by
  rw [(pathApply data path position spine).read_active sub (.inl active)]
  exact congrArg Sum.inr ((evalOnGuard data path position).union_left (endpoints data position)
    (Neutral.test path.guard) (evalOnGuard_endpoints data path position) sub active)

theorem pathApply_onEndpoint (path : Neutral shell data.displayed.projection parameter) (position : Dimension d)
    (spine : resultShell.At d) (sub : CubeSub d e) (side : Bool) (active : (endpointGuard position side).extent.holds sub) :
    (pathApply data path position spine).read sub = .inr ((data.endpoint side).apply (base.restrict parameter sub)) := by
  let both : (.join (endpointGuard position false) (endpointGuard position true) : GeneratedGuard d).extent.holds sub :=
    match side with
    | false => .inl active
    | true => .inr active
  rw [(pathApply data path position spine).read_active sub (.inr both)]
  apply congrArg Sum.inr
  refine ((evalOnGuard data path position).union_right (endpoints data position)
    (Neutral.test path.guard) (evalOnGuard_endpoints data path position) sub both).trans ?_
  cases side with
  | false =>
    exact (evalOnEndpoint (parameter := parameter) data position false).union_left
      (evalOnEndpoint data position true) (Neutral.test (endpointGuard position false))
      (fun _ atZero atOne => (endpointsDisjoint atZero atOne).elim) sub active
  | true =>
    exact (evalOnEndpoint (parameter := parameter) data position false).union_right
      (evalOnEndpoint data position true) (Neutral.test (endpointGuard position false))
      (fun _ atZero atOne => (endpointsDisjoint atZero atOne).elim) sub active

theorem endpointGuard_pull (position : Dimension d) (side : Bool) (sub : CubeSub d e) (next : CubeSub e f) :
    (endpointGuard (position.subst sub) side).extent.holds next ↔
      (endpointGuard position side).extent.holds (sub.thenDo next) := by
  cases side
  · change (∀ value, ((position.subst sub).subst next).erase.eval value = false) ↔
      (∀ value, (position.subst (sub.thenDo next)).erase.eval value = false)
    rw [position.subst_compose]
  · change (∀ value, ((position.subst sub).subst next).erase.eval value = true) ↔
      (∀ value, (position.subst (sub.thenDo next)).erase.eval value = true)
    rw [position.subst_compose]

/-- Pulling the input path, dimension argument, and dormant code before
forming a frame gives the same readback as composing the cube maps. -/
theorem pathApply_read_pull (path : Neutral shell data.displayed.projection parameter) (position : Dimension d)
    (spine : resultShell.At d) (sub : CubeSub d e) (next : CubeSub e f) :
    (pathApply data (path.pull sub) (position.subst sub) (resultShell.restrict spine sub)).read next =
      (pathApply data path position spine).read (sub.thenDo next) := by
  let first := pathApply data (path.pull sub) (position.subst sub) (resultShell.restrict spine sub)
  let second := pathApply data path position spine
  by_cases computed : path.guard.extent.holds (sub.thenDo next)
  · have locally := (path.guard_pull sub next).mpr computed
    rw [pathApply_onGuard data (path.pull sub) _ _ next locally, pathApply_onGuard data path _ _ _ computed,
      path.onGuard_pull, position.subst_compose]
  · have onEnd (side : Bool) (active : (endpointGuard position side).extent.holds (sub.thenDo next)) :
        first.read next = second.read (sub.thenDo next) :=
      (pathApply_onEndpoint data (path.pull sub) (position.subst sub) _ next side
        ((endpointGuard_pull position side sub next).mpr active)).trans
      ((congrArg (fun parameter => Sum.inr ((data.endpoint side).apply parameter)) (base.compose parameter sub next)).trans
        (pathApply_onEndpoint data path position spine (sub.thenDo next) side active).symm)
    by_cases atZero : (endpointGuard position false).extent.holds (sub.thenDo next)
    · exact onEnd false atZero
    by_cases atOne : (endpointGuard position true).extent.holds (sub.thenDo next)
    · exact onEnd true atOne
    have sourceInactive : ¬second.guard.extent.holds (sub.thenDo next) := by
      rintro (active | zero | one)
      · exact computed active
      · exact atZero zero
      · exact atOne one
    have targetInactive : ¬first.guard.extent.holds next := by
      rintro (active | zero | one)
      · exact computed ((path.guard_pull sub next).mp active)
      · exact atZero ((endpointGuard_pull position false sub next).mp zero)
      · exact atOne ((endpointGuard_pull position true sub next).mp one)
    exact (first.read_dormant next targetInactive).trans
      ((congrArg Sum.inl (resultShell.compose spine sub next)).trans
        (second.read_dormant (sub.thenDo next) sourceInactive).symm)

end NatCubical.Glue.Sections.GuardedReadback
