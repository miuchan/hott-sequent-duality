import CubicalSignatureNativePrefixRawArityMonos
import CubicalSignatureNativePrefixDirectedRecursiveObjects

namespace NatCubical.Glue.Sections.SignatureNativeRawArityDirectedContinuity

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Object Move Endofunctor)
open SignatureNativePrefixRecursiveCellTower.Directed (Diagram)
open SignatureNativePrefixRecursiveFixedGuards (Parameter guard)
open SignatureNativePrefixRawArityMonos
  (variableArity constantArity compose vertical parameterArity productArity Comparison compatible)
open PrincipalMatching (DirectedStages)

universe u v

noncomputable section

variable {A : Context.{u}} {I : DirectedStages.{u}}

/-- Preservation applies to any pointwise colimit cone in the fixed
    result slice, including one obtained by evaluating an inner arity. -/
def Preserves (I : DirectedStages.{u}) (F : Endofunctor A) : Prop :=
  ∀ {system : Diagram A I} {target : Object A} (cone : system.Cone target),
    cone.Pointwise → (cone.map F).Pointwise

/-- A proof on the chosen literal colimit also applies on any
    pointwise cone. The comparison and its inverse are slice maps. -/
theorem from_canonical {F : Endofunctor A}
    (canonical : ∀ system : Diagram A I, (system.cocone.map F).Pointwise) : Preserves I F := by
  intro system target cone reading
  let exact := cone.comparisonIso reading
  let back : Move target system.colimit := ⟨exact.backward, Map.equal_of_apply_eq fun point =>
    ((congrArg (fun map => map.apply (exact.backward.apply point)) cone.factor.property).symm.trans
      (congrArg target.project.apply (exact.forward_backward point)))⟩
  have first : cone.factor.thenDo back = Move.id system.colimit :=
    Subtype.ext (Map.equal_of_apply_eq exact.backward_forward)
  have second : back.thenDo cone.factor = Move.id target :=
    Subtype.ext (Map.equal_of_apply_eq exact.forward_backward)
  have inverseOld : (F.map cone.factor).thenDo (F.map back) = Move.id _ :=
    (F.map_comp _ _).symm.trans ((congrArg (fun move => F.map move) first).trans (F.map_id _))
  have inverseNew : (F.map back).thenDo (F.map cone.factor) = Move.id _ :=
    (F.map_comp _ _).symm.trans ((congrArg (fun move => F.map move) second).trans (F.map_id _))
  have leg (i : I.Stage) : (F.map (system.leg i)).thenDo (F.map cone.factor) = F.map (cone.leg i) :=
    (F.map_comp _ _).symm.trans (congrArg (fun move => F.map move) (Subtype.ext (cone.reads i)))
  constructor
  · intro d point
    obtain ⟨i, prior, reads⟩ := (canonical system).represented ((F.map back).val.apply point)
    exact ⟨i, prior, (congrArg (fun move => move.val.apply prior) (leg i)).symm.trans
      ((congrArg (F.map cone.factor).val.apply reads).trans (congrArg (fun move => move.val.apply point) inverseNew))⟩
  · intro a b d old next same
    apply (canonical system).equalized old next
    have unmap (i : I.Stage) (value : (F.obj (system.objects i)).total.At d) :
        (F.map back).val.apply ((F.map (cone.leg i)).val.apply value) = (F.map (system.leg i)).val.apply value :=
      (congrArg (fun move => (F.map back).val.apply (move.val.apply value)) (leg i)).symm.trans
        (congrArg (fun move => move.val.apply ((F.map (system.leg i)).val.apply value)) inverseOld)
    exact (unmap a old).symm.trans ((congrArg (F.map back).val.apply same).trans (unmap b next))

theorem variable_preserves : Preserves I (variableArity A) := fun _ reading => reading

theorem constant_preserves (value : Object A) : Preserves I (constantArity value) := by
  intro system target cone reading
  constructor
  · intro d point
    exact ⟨I.start, point, rfl⟩
  · intro a b d first next same
    obtain ⟨c, ac, bc⟩ := I.upper a b
    exact ⟨c, ac, bc, same⟩

theorem compose_preserves {inside outside : Endofunctor A} (first : Preserves I inside)
    (second : Preserves I outside) : Preserves I (compose inside outside) :=
  fun cone reading => second (cone.map inside) (first cone reading)

theorem vertical_preserves : Preserves I (vertical (A := A)) := by
  intro system target cone reading
  constructor
  · intro d point
    obtain ⟨a, prior, reads⟩ := reading.represented point.val.2
    have over : (system.objects a).project.apply prior = A.restrict point.val.1 CubeSub.weaken :=
      (congrArg (fun map => map.apply prior) (cone.leg a).property).symm.trans
        ((congrArg target.project.apply reads).trans point.property)
    exact ⟨a, ⟨(point.val.1, prior), over⟩, Subtype.ext (Prod.ext rfl reads)⟩
  · intro a b d first next same
    have index := congrArg (fun point => point.val.1) same
    obtain ⟨c, ac, bc, lines⟩ := reading.equalized first.val.2 next.val.2
      (congrArg (fun point => point.val.2) same)
    exact ⟨c, ac, bc, Subtype.ext (Prod.ext index lines)⟩

theorem parameter_preserves {F : Endofunctor A} (fixed : Context.{u}) (body : Preserves I F) :
    Preserves I (parameterArity F fixed) := by
  intro system target cone reading
  have preserved := body cone reading
  constructor
  · intro d point
    obtain ⟨a, prior, reads⟩ := preserved.represented point.1
    exact ⟨a, (prior, point.2), Prod.ext reads rfl⟩
  · intro a b d first next same
    obtain ⟨c, ac, bc, values⟩ := preserved.equalized first.1 next.1 (congrArg Prod.fst same)
    have names : first.2 = next.2 :=
      congrArg (fun point : ((parameterArity F fixed).obj target).total.At d => point.2) same
    exact ⟨c, ac, bc, Prod.ext values names⟩

section Families

variable {J : Type v} {system : Diagram A I} {target : Object A} (cone : system.Cone target)
  (part : J → Endofunctor A) (degree : J → Nat) (bounded : I.HasCommonBound J)
  (entries : ∀ j, (cone.map (part j)).Pointwise)

include bounded entries in
/-- Representatives of a family of actual raw cubes, possibly in
    different dimensions, use one common directed stage. -/
theorem common_representatives (values : ∀ j, ((part j).obj target).total.At (degree j)) :
    ∃ stage, ∃ reps : ∀ j, ((part j).obj (system.objects stage)).total.At (degree j),
      ∀ j, ((cone.map (part j)).leg stage).val.apply (reps j) = values j := by
  let read j := (entries j).represented (values j)
  let chosen j := Classical.choose (read j)
  let original j := Classical.choose (Classical.choose_spec (read j))
  obtain ⟨stage, covered⟩ := bounded chosen
  refine ⟨stage, fun j => ((system.map (part j)).move (covered j)).val.apply (original j), fun j => ?_⟩
  exact (congrArg (fun move => move.val.apply (original j)) ((cone.map (part j)).law (covered j))).trans
    (Classical.choose_spec (Classical.choose_spec (read j)))

include bounded entries in
/-- Equalities between a family of actual cubes hold at one common
    later stage, even for an empty family or nonmonic transitions. -/
theorem common_equalizer {a b : I.Stage}
    (first : ∀ j, ((part j).obj (system.objects a)).total.At (degree j))
    (next : ∀ j, ((part j).obj (system.objects b)).total.At (degree j))
    (same : ∀ j, ((cone.map (part j)).leg a).val.apply (first j) = ((cone.map (part j)).leg b).val.apply (next j)) :
    ∃ c, ∃ ac : I.reaches a c, ∃ bc : I.reaches b c,
      ∀ j, ((system.map (part j)).move ac).val.apply (first j) = ((system.map (part j)).move bc).val.apply (next j) := by
  let observed j := (entries j).equalized (first j) (next j) (same j)
  let chosen j := Classical.choose (observed j)
  obtain ⟨top, below⟩ := bounded chosen
  obtain ⟨middle, am, bm⟩ := I.upper a b
  obtain ⟨later, tl, ml⟩ := I.upper top middle
  refine ⟨later, I.trans am ml, I.trans bm ml, fun j => ?_⟩
  obtain ⟨left, right, agrees⟩ := Classical.choose_spec (observed j)
  let mapped := system.map (part j)
  let step := I.trans (below j) tl
  exact (congrArg (fun arrow => arrow.val.apply (first j)) (mapped.move_comp left step)).symm.trans
    ((congrArg (mapped.move step).val.apply agrees).trans
      (congrArg (fun arrow => arrow.val.apply (next j)) (mapped.move_comp right step)))

end Families

theorem product_preserves {J : Type u} (part : J → Endofunctor A) (bounded : I.HasCommonBound J)
    (entries : ∀ j, Preserves I (part j)) : Preserves I (productArity part) := by
  intro system target cone reading
  have parts := fun j => entries j cone reading
  constructor
  · intro d point
    obtain ⟨stage, earlier, reads⟩ := common_representatives cone part (fun _ => d) bounded parts point.val.2
    have over j : ((part j).obj (system.objects stage)).project.apply (earlier j) = point.val.1 :=
      (congrArg (fun map => map.apply (earlier j)) ((cone.map (part j)).leg stage).property).symm.trans
        ((congrArg ((part j).obj target).project.apply (reads j)).trans (point.property j))
    exact ⟨stage, ⟨(point.val.1, earlier), over⟩, Subtype.ext (Prod.ext rfl (funext reads))⟩
  · intro a b d first next same
    obtain ⟨c, ac, bc, values⟩ := common_equalizer cone part (fun _ => d) bounded parts first.val.2 next.val.2
      (fun j => congrArg (fun point => point.val.2 j) same)
    exact ⟨c, ac, bc, Subtype.ext (Prod.ext (congrArg (fun point => point.val.1) same) (funext values))⟩

section Compatibility

variable {F G H : Endofunctor A} (left : Comparison F H) (right : Comparison G H)
  (leftContinuous : Preserves I F) (rightContinuous : Preserves I G) (jointContinuous : Preserves I H)

include leftContinuous rightContinuous jointContinuous in
/-- A finite compatibility pullback preserves directed colimits when
    the comparison target also preserves eventual equality. -/
theorem compatible_preserves : Preserves I (compatible left right) := by
  intro system target cone reading
  have leftReads := leftContinuous cone reading
  have rightReads := rightContinuous cone reading
  have jointReads := jointContinuous cone reading
  constructor
  · intro d point
    obtain ⟨a, first, firstAt⟩ := leftReads.represented point.val.1
    obtain ⟨b, next, nextAt⟩ := rightReads.represented point.val.2
    obtain ⟨c, ac, bc⟩ := I.upper a b
    let l := (F.map (system.move ac)).val.apply first
    let r := (G.map (system.move bc)).val.apply next
    have readL : (F.map (cone.leg c)).val.apply l = point.val.1 :=
      (congrArg (fun map => map.val.apply first) ((cone.map F).law ac)).trans firstAt
    have readR : (G.map (cone.leg c)).val.apply r = point.val.2 :=
      (congrArg (fun map => map.val.apply next) ((cone.map G).law bc)).trans nextAt
    have atTip : (H.map (cone.leg c)).val.apply ((right.value (system.objects c)).val.apply r) =
        (H.map (cone.leg c)).val.apply ((left.value (system.objects c)).val.apply l) :=
      (congrArg (fun map => map.val.apply r) (right.natural (cone.leg c))).trans
        ((congrArg (right.value target).val.apply readR).trans (point.property.trans
          (((congrArg (fun map => map.val.apply l) (left.natural (cone.leg c))).trans
            (congrArg (left.value target).val.apply readL)).symm)))
    obtain ⟨later, cr, cl, same⟩ := jointReads.equalized
      ((right.value (system.objects c)).val.apply r) ((left.value (system.objects c)).val.apply l) atTip
    have fits : (right.value (system.objects later)).val.apply ((G.map (system.move cr)).val.apply r) =
        (left.value (system.objects later)).val.apply ((F.map (system.move cl)).val.apply l) :=
      (congrArg (fun map => map.val.apply r) (right.natural (system.move cr))).symm.trans
        (same.trans (congrArg (fun map => map.val.apply l) (left.natural (system.move cl))))
    refine ⟨later, ⟨((F.map (system.move cl)).val.apply l, (G.map (system.move cr)).val.apply r), fits⟩,
      Subtype.ext (Prod.ext ?_ ?_)⟩
    · exact (congrArg (fun map => map.val.apply l) ((cone.map F).law cl)).trans readL
    · exact (congrArg (fun map => map.val.apply r) ((cone.map G).law cr)).trans readR
  · intro a b d first next same
    obtain ⟨firstStage, firstA, firstB, firstEq⟩ := leftReads.equalized first.val.1 next.val.1
      (congrArg (fun point => point.val.1) same)
    obtain ⟨nextStage, nextA, nextB, nextEq⟩ := rightReads.equalized first.val.2 next.val.2
      (congrArg (fun point => point.val.2) same)
    obtain ⟨later, aboveFirst, aboveNext⟩ := I.upper firstStage nextStage
    have through {functor : Endofunctor A} {c : I.Stage} (ac : I.reaches a c) (bc : I.reaches b c)
        (last : I.reaches c later) {one : ((functor.obj (system.objects a)).total.At d)}
        {two : ((functor.obj (system.objects b)).total.At d)}
        (eq : ((system.map functor).move ac).val.apply one = ((system.map functor).move bc).val.apply two) :
        ((system.map functor).move (I.trans ac last)).val.apply one =
          ((system.map functor).move (I.trans bc last)).val.apply two :=
      (congrArg (fun move => move.val.apply one) ((system.map functor).move_comp ac last)).symm.trans
        ((congrArg ((system.map functor).move last).val.apply eq).trans
          (congrArg (fun move => move.val.apply two) ((system.map functor).move_comp bc last)))
    exact ⟨later, I.trans firstA aboveFirst, I.trans firstB aboveFirst,
      Subtype.ext (Prod.ext (through firstA firstB aboveFirst firstEq) (through nextA nextB aboveNext nextEq))⟩

end Compatibility

theorem guard_preserves {F : Endofunctor A} {K : Context.{u}} (parameter : Parameter F K)
    (face : CofibrantParameterFace Cofibrations.original K) (body : Preserves I F) : Preserves I (guard F parameter face) := by
  intro system target cone reading
  have found := body cone reading
  constructor
  · intro d point
    obtain ⟨a, earlier, reads⟩ := found.represented point.val
    have same : (parameter.map (system.objects a)).apply earlier = (parameter.map target).apply point.val :=
      (congrArg (fun map => map.apply earlier) (parameter.natural (cone.leg a))).symm.trans
        (congrArg (parameter.map target).apply reads)
    exact ⟨a, ⟨earlier, (congrArg (fun value => face.Holds value) same).mpr point.property⟩, Subtype.ext reads⟩
  · intro a b d first next same
    obtain ⟨c, ac, bc, equality⟩ := found.equalized first.val next.val (congrArg Subtype.val same)
    exact ⟨c, ac, bc, Subtype.ext equality⟩

end
end NatCubical.Glue.Sections.SignatureNativeRawArityDirectedContinuity
