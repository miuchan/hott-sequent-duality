import CubicalSignatureNativeGuardedStrictStationaryCompletion

namespace NatCubical.Glue.Sections.SignatureNativeGuardedRankedRules

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixGuardedEndpoints (Rule Model Arrow EarlierRoof GuardedRoof Choices jointMap jointRequest joint_wall diagram pathValue_full)
open SignatureNativePrefixRuleCompilation (guardShape guardInclusion)
open SignatureNativeGuardedCellCorners (fixedRequest choice_whole choice_guard)
open SignatureNativeGuardedChoiceNerve (Object Refinement category)
open SignatureNativeGuardedChoiceProjection (Strict)
open SignatureAlgebraMapCubes (Parameters forget time)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths)
open OperationalHypercovers (Cocycle)
open RoofLocalization (Functor)
open RoofNerves
open SignatureNativePrefixEndpointPathNames (Naming)

universe u

noncomputable section

variable {B : Context.{u}} {old : Prefix B} {D : Shape old.paths} {entry : Endpoint D} {motion : Motions entry}

private def clockMove {A C : Context.{u}} (rank : Nat) (map : Map A C) : Map (Parameters A rank) (Parameters C rank) :=
  ⟨fun point => (map.apply point.1, point.2), fun point sub => Prod.ext (map.natural point.1 sub) rfl⟩

private abbrev clock (rank : Nat) : Presheaf.{0} := representable rank

/-- Regard a whole exterior cube as part of the actual arity. The
    independent clock is carried stationary through old mapping paths. -/
def arity (S : Shape old.paths) (rank : Nat) : Shape old.paths where
  space X := Parameters (S.space X) rank
  change f := clockMove rank (S.change f)
  change_id X := (congrArg (clockMove rank) (S.change_id X)).trans (Map.equal_of_apply_eq fun _ => rfl)
  change_comp f g := (congrArg (clockMove rank) (S.change_comp f g)).trans (Map.equal_of_apply_eq fun _ => rfl)
  motion f := ⟨fun point => ((S.motion f).apply point.1, (clock rank).restrict point.2 CubeSub.weaken), fun point sub =>
    Prod.ext ((S.motion f).natural point.1 sub) (restrict_weaken_lift (clock rank) point.2 sub)⟩
  motion_lower f := Map.equal_of_apply_eq fun point => Prod.ext
    (congrArg (fun map => map.apply point.1) (S.motion_lower f)) (restrict_weaken_close (clock rank) point.2 false)
  motion_upper f := Map.equal_of_apply_eq fun point => Prod.ext
    (congrArg (fun map => map.apply point.1) (S.motion_upper f)) (restrict_weaken_close (clock rank) point.2 true)
  motion_graph f := Map.equal_of_apply_eq fun point => Prod.ext
    (congrArg (fun map => map.apply point.1) (S.motion_graph f)) rfl

def drop (S : Shape old.paths) (rank : Nat) : Morphism (arity S rank) S where
  map X := forget (S.space X) rank
  natural _ := rfl
  preserves _ := rfl

variable (rule : Rule entry motion) (rank : Nat)

private abbrev ClockGuard := guardShape (arity rule.input rank) ((drop rule.input rank).thenMap rule.parameter) rule.face

def dropGuard : Morphism (ClockGuard rule rank) rule.guard where
  map _ := ⟨fun point => ⟨point.val.1, point.property⟩, fun _ _ => rfl⟩
  natural _ := rfl
  preserves _ := rfl

/-- The original result and guard are pulled back along the arity
    projection. The relative guard and old path naming are unchanged. -/
def ruleAt : Rule entry motion where
  profile := rule.profile
  input := arity rule.input rank
  parameter := (drop rule.input rank).thenMap rule.parameter
  face := rule.face
  result := (drop rule.input rank).thenMap rule.result
  boundary := (dropGuard rule rank).thenMap rule.boundary
  describes := (congrArg ((dropGuard rule rank).thenMap) rule.describes).trans
    (Morphism.ext (funext fun _ => rfl))

def constant (X : Model rule) : Model (ruleAt rule rank) where
  old := X.old
  value := (forget (rule.input.space X.old) rank).thenMap X.value
  over := congrArg (forget (rule.input.space X.old) rank).thenMap X.over
  onBoundary := congrArg ((dropGuard rule rank).map X.old).thenMap X.onBoundary

def constantArrow {X Y : Model rule} (f : Arrow X Y) : Arrow (constant rule rank X) (constant rule rank Y) :=
  ⟨f.old, congrArg (forget (rule.input.space X.old) rank).thenMap f.preserves⟩

/-- The actual path of a constant guarded field is constant in the new
    exterior clock. All three original naming coordinates agree. -/
theorem pathValue_constant {X Y : Model rule} (f : Arrow X Y) (names : Naming entry motion) :
    (diagram names (constantArrow rule rank f)).apex.value =
      (forget (rule.input.space (old.paths f.old).apex) rank).thenMap (diagram names f).apex.value := by
  apply Map.equal_of_apply_eq
  intro d point
  let ranked := diagram names (constantArrow rule rank f)
  let prior := diagram names f
  apply names.ext f.old
  · exact (congrArg (fun map => map.apply point) ranked.apex.over).trans
      (congrArg (fun map => map.apply point.1) prior.apex.over).symm
  · exact (congrArg (fun map => map.apply point) ranked.left.preserves).trans
      (congrArg (fun map => map.apply point.1) prior.left.preserves).symm
  · exact (congrArg (fun map => map.apply point) (pathValue_full names (constantArrow rule rank f))).trans
      (congrArg (fun map => map.apply point.1) (pathValue_full names f)).symm

private def guardClock (X : old.models.Obj) : Map (Parameters (rule.guard.space X) rank) ((ruleAt rule rank).guard.space X) :=
  ⟨fun point => ⟨(point.1.val, point.2), point.1.property⟩, fun _ _ => rfl⟩

private abbrev guardAt (X : old.models.Obj) := rule.originalArity.face X

variable {rule rank}
variable (source target : Model rule)

private abbrev oldJoint (roof : EarlierRoof source target) := jointMap source target roof
private abbrev oldRequest (roof : EarlierRoof source target) := jointRequest source target roof
private abbrev oldCondition (roof : EarlierRoof source target) := fixedRequest (guardAt rule roof.apex) (oldJoint source target roof) (oldRequest source target roof)
  (rule.boundary.map roof.apex) (joint_wall source target roof)

private theorem overChoice {roof : EarlierRoof source target} (chosen : (Choices source target roof).At rank) :
    chosen.val.2.thenMap (entry.family roof.apex).family.projection =
      (forget (rule.input.space roof.apex) rank).thenMap (rule.result.map roof.apex) :=
  Map.equal_of_apply_eq fun point => congrArg (fun map => (map.apply point).val.1.val.2)
    (choice_whole (guardAt rule roof.apex) _ (oldCondition source target roof) chosen)

private theorem onChoice {roof : EarlierRoof source target} (chosen : (Choices source target roof).At rank) :
    ((ruleAt rule rank).includeGuard.map roof.apex).thenMap chosen.val.2 = (ruleAt rule rank).boundary.map roof.apex := by
  apply Map.equal_of_apply_eq
  intro d point
  exact congrArg (fun map => map.apply (⟨point.val.1, point.property⟩, point.val.2))
    (choice_guard (guardAt rule roof.apex) _ (oldCondition source target roof) chosen)

private def apex {roof : EarlierRoof source target} (chosen : (Choices source target roof).At rank) : Model (ruleAt rule rank) :=
  ⟨roof.apex, chosen.val.2, overChoice source target chosen, onChoice source target chosen⟩

private def realizeRoof (object : Object source target rank) : GuardedRoof (constant rule rank source) (constant rule rank target) :=
  let chosen := object.2
  ⟨apex source target chosen,
    ⟨object.1.left, Map.equal_of_apply_eq fun point => congrArg (fun map => (map.apply point).val.1.val.1)
      (choice_whole (guardAt rule object.1.apex) _ (oldCondition source target object.1) chosen)⟩,
    ⟨object.1.right, Map.equal_of_apply_eq fun point => congrArg (fun map => (map.apply point).val.2.val.1)
      (choice_whole (guardAt rule object.1.apex) _ (oldCondition source target object.1) chosen)⟩,
    object.1.cover⟩

/-- The actual exterior choices are strict roofs of the clocked rule.
    The two fixed models carry their original fields constant in time. -/
def realize : Functor (category source target rank) (Strict (constant rule rank source) (constant rule rank target)) where
  obj := realizeRoof source target
  map move := ⟨⟨move.old.value, move.preserves⟩, Arrow.ext move.old.left, Arrow.ext move.old.right⟩
  map_id _ := Cocycle.Refinement.ext (D := SignatureNativePrefixGuardedEndpoints.category (ruleAt rule rank))
    (fun {_ _} move => old.Marked move.old) (Arrow.ext rfl)
  map_comp _ _ := Cocycle.Refinement.ext (D := SignatureNativePrefixGuardedEndpoints.category (ruleAt rule rank))
    (fun {_ _} move => old.Marked move.old) (Arrow.ext rfl)

private def oldRoof (lifted : GuardedRoof (constant rule rank source) (constant rule rank target)) : EarlierRoof source target :=
  ⟨lifted.apex.old, lifted.left.old, lifted.right.old, lifted.cover⟩

private def interpretRoof (lifted : GuardedRoof (constant rule rank source) (constant rule rank target)) : Object source target rank :=
  ⟨oldRoof source target lifted, ⟨(PUnit.unit, lifted.apex.value), Subtype.ext (Prod.ext
    (Map.equal_of_apply_eq fun point =>
      let readsIndex := congrArg (fun map => map.apply point) lifted.apex.over
      let readsLeft := congrArg (fun map => map.apply point) lifted.left.preserves
      let readsRight := congrArg (fun map => map.apply point) lifted.right.preserves
      Subtype.ext (Prod.ext (Subtype.ext (Prod.ext readsLeft readsIndex)) (Subtype.ext (Prod.ext readsRight readsIndex))))
    (Map.equal_of_apply_eq fun point => congrArg (fun map => map.apply ((guardClock rule rank lifted.apex.old).apply point))
      lifted.apex.onBoundary))⟩⟩

def interpret : Functor (Strict (constant rule rank source) (constant rule rank target)) (category source target rank) where
  obj := interpretRoof source target
  map move := ⟨⟨move.value.old, congrArg Arrow.old move.left, congrArg Arrow.old move.right⟩, move.value.preserves⟩
  map_id _ := Refinement.ext rfl
  map_comp _ _ := Refinement.ext rfl

theorem realize_interpret_object (point : Object source target rank) :
    (interpret source target).obj ((realize source target).obj point) = point := by
  rcases point with ⟨roof, ⟨⟨tag, value⟩, over⟩⟩
  cases tag
  cases roof
  rfl

theorem interpret_realize_object (point : GuardedRoof (constant rule rank source) (constant rule rank target)) :
    (realize source target).obj ((interpret source target).obj point) = point := by
  rcases point with ⟨⟨old, value, over, onBoundary⟩, ⟨left, readsLeft⟩, ⟨right, readsRight⟩, cover⟩
  rfl

theorem realize_interpret : (realize (rank := rank) source target).comp (interpret source target) =
    Nerve.identity (category source target rank) :=
  Functor.ext_pointwise (realize_interpret_object source target)
    (fun {first next} _ => Refinement.heq_of_old (realize_interpret_object source target first)
      (realize_interpret_object source target next) HEq.rfl)

private theorem strictRefinement_heq {first next first' next' : GuardedRoof (constant rule rank source) (constant rule rank target)}
    (a : first = first') (b : next = next')
    {one : (Strict (constant rule rank source) (constant rule rank target)).Hom first next}
    {two : (Strict (constant rule rank source) (constant rule rank target)).Hom first' next'}
    (same : HEq one.value.old two.value.old) : HEq one two := by
  cases a
  cases b
  exact heq_of_eq (Cocycle.Refinement.ext (D := SignatureNativePrefixGuardedEndpoints.category (ruleAt rule rank))
    (fun {_ _} move => old.Marked move.old) (Arrow.ext (eq_of_heq same)))

theorem interpret_realize : (interpret (rank := rank) source target).comp (realize source target) =
    Nerve.identity (Strict (constant rule rank source) (constant rule rank target)) :=
  Functor.ext_pointwise (interpret_realize_object source target)
    (fun {first next} _ => strictRefinement_heq source target (interpret_realize_object source target first)
      (interpret_realize_object source target next) HEq.rfl)

end
end NatCubical.Glue.Sections.SignatureNativeGuardedRankedRules
