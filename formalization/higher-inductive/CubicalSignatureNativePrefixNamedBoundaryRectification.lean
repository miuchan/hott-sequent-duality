import CubicalSignatureNativePrefixDerivedArityBrown

namespace NatCubical.Glue.Sections.SignatureNativePrefixNamedBoundaryRectification

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeGuardedCellCorners (onePoint)
open SignatureNativePrefixRecursiveCellTower (Object Move)
open SignatureNativePrefixDerivedPathArity (WithPath vertical_endpoint_weak)
open SignatureNativePrefixDerivedArityReplacement (Model)
open SignatureNativePrefixDerivedArityBrown (Brown retract_weak)
open SignatureNativePrefixSliceTestHomotopies (Laws)
open SignatureNativePrefixCompatibleTestArity (RightProper)
open SignatureNativePrefixTestEndpointCorner (TestLifting relativeEnds_test)
open SignatureNativePrefixTestArities (Tests)
open SignatureNativePrefixLoopPairLifting (Mono LiftsMonos)
open SignatureNativePathInputExactness (Vertical verticalEndpoint)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open CubicalMaps (Iso)
open BrownMappingPaths (paths endpoint relativeLower)
open BrownMappingPathFibration (relativeEnds relativeEndsMap RelativeEnds)

universe u

noncomputable section

variable {E D : Context.{u}} (r : Map E D)

abbrev Lower := (endpoint D false).pullback r

private def dropUpper : Map (relativeEnds r) (Lower r) where
  apply point := ⟨(point.point false, point.named), (point.atEnd false).symm⟩
  natural _ _ := Subtype.ext rfl

private def upperRequest : Map (Lower r) D :=
  ((endpoint D false).pullbackForget r).thenMap (endpoint D true)

private def dropChart : Iso (relativeEnds r) (r.pullback (upperRequest r)) where
  forward := ⟨fun point => ⟨((dropUpper r).apply point, point.point true), point.atEnd true⟩,
    fun _ _ => Subtype.ext rfl⟩
  backward :=
    ⟨fun point => ⟨point.val.1.val.2, fun side => if side then point.val.2 else point.val.1.val.1, fun side => by
      cases side
      · exact point.val.1.property.symm
      · exact point.property⟩,
    fun _ _ => RelativeEnds.ext r rfl (funext fun side => by cases side <;> rfl)⟩
  backward_forward _ := RelativeEnds.ext r rfl (funext fun side => by cases side <;> rfl)
  forward_backward _ := Subtype.ext (Prod.ext (Subtype.ext rfl) rfl)

theorem lower_fibration {test : Tests.{u}} (proper : RightProper test) (model : Model test)
    (lifting : TestLifting test) (fib : test.relative r) : test.relative (relativeLower r) := by
  have dropFib : test.relative (dropUpper r) := by
    let chosen := dropChart r
    let forget := r.pullbackProjection (upperRequest r)
    have has := proper.baseFib r (upperRequest r) fib
    apply (lifting.relative_iff _).mpr
    intro P S boundary mono weak specified target square
    obtain ⟨lift, onBoundary, onTarget⟩ := (lifting.relative_iff forget).mp has boundary mono weak
      (specified.thenMap chosen.forward) target square
    refine ⟨lift.thenMap chosen.backward, ?_, onTarget⟩
    exact Map.equal_of_apply_eq fun point =>
      (congrArg chosen.backward.apply (congrArg (fun (map : Map P (r.pullback (upperRequest r))) => map.apply point)
        onBoundary)).trans (chosen.backward_forward (specified.apply point))
  exact model.relative_comp (relativeEndsMap r) (dropUpper r) (relativeEnds_test lifting r fib) dropFib

private def pointObject (X : Context.{u}) : Object onePoint.{u+1} :=
  ⟨X, ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩⟩

private def inPoint (r : Map E D) : Move (pointObject E) (pointObject D) := ⟨r, rfl⟩

private def pointLine (X : Context.{u}) : Iso (paths X) (Vertical (pointObject X).project) where
  forward := ⟨fun p => ⟨(PUnit.unit, p), rfl⟩, fun _ _ => Subtype.ext rfl⟩
  backward := ⟨fun p => p.val.2, fun _ _ => rfl⟩
  backward_forward _ := rfl
  forward_backward point := Subtype.ext (Prod.ext (by cases point.val.1; rfl) rfl)

private def pointBrown : Iso (Brown (inPoint r)) (Lower r) where
  forward := ⟨fun p => ⟨(p.val.1, p.val.2.val.2), p.property⟩, fun _ _ => Subtype.ext rfl⟩
  backward := ⟨fun p => ⟨(p.val.1, (pointLine D).forward.apply p.val.2), p.property⟩, fun _ _ => Subtype.ext rfl⟩
  backward_forward point := Subtype.ext (Prod.ext rfl ((pointLine D).forward_backward point.val.2))
  forward_backward _ := rfl

private theorem iso_weak {test : Tests.{u}} (laws : Laws test)
    {S T : Context.{u}} (iso : Iso S T) : test.weak iso.forward := by
  have undo : iso.forward.thenMap iso.backward = Map.identityMap S := Map.equal_of_apply_eq iso.backward_forward
  have redo : iso.backward.thenMap iso.forward = Map.identityMap T := Map.equal_of_apply_eq iso.forward_backward
  exact laws.inverseWeak iso.forward iso.backward (undo.symm ▸ laws.identity S) (redo.symm ▸ laws.identity T)

/-- The relative lower observation is weak before any test fibrancy:
    both sides retract to the same original lower operand. -/
theorem lower_weak {test : Tests.{u}} (laws : Laws test) (proper : RightProper test) (model : Model test) :
    test.weak (relativeLower r) := by
  have absolute : test.weak (endpoint E false) :=
    proper.compose (pointLine E).forward (verticalEndpoint (pointObject E).project false)
      (iso_weak laws (pointLine E)) (vertical_endpoint_weak laws (pointObject E))
  have relative : test.weak ((endpoint D false).pullbackProjection r) :=
    proper.compose (pointBrown r).backward ((verticalEndpoint (pointObject D).project false).pullbackProjection r)
      (iso_weak laws (pointBrown r).symm) (retract_weak (inPoint r) laws model)
  exact proper.cancelRight (relativeLower r) ((endpoint D false).pullbackProjection r) relative absolute

/-- The ambient model property for its test trivial fibrations, stated
    for all degreewise monomorphisms of the actual presheaves. -/
def TrivialFibLifts (test : Tests.{u}) : Prop :=
  ∀ {S T : Context.{u}} (map : Map S T), test.relative map → test.weak map → LiftsMonos map

theorem lower_liftsMonos {test : Tests.{u}} (laws : Laws test) (proper : RightProper test) (model : Model test)
    (lifting : TestLifting test) (all : TrivialFibLifts test) (fib : test.relative r) : LiftsMonos (relativeLower r) :=
  all _ (lower_fibration r proper model lifting fib) (lower_weak r laws proper model)

section Named

variable {A : Context.{u}} {L R C : Object A} (l : Move L C) (right : Move R C)

def wholeRequest : Map (WithPath l right) (Lower right.val) where
  apply point := ⟨(point.val.1.val.2, point.val.2.val.2),
    congrArg (fun name => name.val.1) point.property⟩
  natural _ _ := Subtype.ext rfl

variable {S : Context.{u}} (boundary : Map S (WithPath l right)) (named : Map S (paths R.total))
  (correct : named.thenMap (relativeLower right.val) = boundary.thenMap (wholeRequest l right))

/-- The whole transported line retains the independently specified
    named boundary including its upper endpoint. -/
structure Rectification where
  line : Map (WithPath l right) (paths R.total)
  projects : line.thenMap (relativeLower right.val) = wholeRequest l right
  fixes : boundary.thenMap line = named

include correct in
theorem rectify (mono : Mono boundary) (lifts : LiftsMonos (relativeLower right.val)) :
    Nonempty (Rectification l right boundary named) := by
  obtain ⟨line, fixes, projects⟩ := lifts boundary mono named (wholeRequest l right) correct
  exact ⟨⟨line, projects, fixes⟩⟩

namespace Rectification

variable {l right boundary named} (resolved : Rectification l right boundary named)

private theorem closesOver {d : Nat} (point : (WithPath l right).At d) :
    right.val.apply ((endpoint R.total true).apply (resolved.line.apply point)) =
      l.val.apply point.val.1.val.1 :=
  ((right.val.natural (resolved.line.apply point) (CubeSub.close true)).symm.trans
    (congrArg (fun path => C.total.restrict path (CubeSub.close true))
      (congrArg (fun request => (request.apply point).val.2) resolved.projects))).trans
    (congrArg (fun name => name.val.2) point.property)

/-- The original left operand is untouched and the right endpoint is
    now strictly compatible. Only the complete lifted line is used. -/
def strict : Map (WithPath l right) (right.val.pullback l.val) where
  apply point := ⟨(point.val.1.val.1, (endpoint R.total true).apply (resolved.line.apply point)),
    closesOver resolved point⟩
  natural point sub := Subtype.ext (Prod.ext rfl
    ((resolved.line.thenMap (endpoint R.total true)).natural point sub))

theorem strict_named :
    (boundary.thenMap resolved.strict).thenMap (right.val.pullbackForget l.val) =
      named.thenMap (endpoint R.total true) :=
  congrArg (fun map => map.thenMap (endpoint R.total true)) resolved.fixes

end Rectification
end Named
section Compare

open BrownMappingPaths (applyPaths)
open SignatureNativePrefixDerivedPathArity (map)
open SignatureNativePrefixDerivedArityBrown (strictMove)

variable {A : Context.{u}} {L R C L' R' C' : Object A}
  (left : Move L C) (right : Move R C) (left' : Move L' C') (right' : Move R' C')
  (leftChange : Move L L') (rightChange : Move R R') (commonChange : Move C C')
  (left_eq : left.thenDo commonChange = leftChange.thenDo left')
  (right_eq : right.thenDo commonChange = rightChange.thenDo right')
  {S : Context.{u}} {boundary : Map S (WithPath left right)} {named : Map S (paths R.total)}
  (old : Rectification left right boundary named)

private abbrev arityMove :=
  (map left right left' right' leftChange rightChange commonChange left_eq right_eq).val

private abbrev transported := old.line.thenMap (applyPaths rightChange.val)

private theorem read_transport :
    (transported left right rightChange old).thenMap (relativeLower right'.val) =
      (arityMove left right left' right' leftChange rightChange commonChange left_eq right_eq).thenMap
        (wholeRequest left' right') := by
  apply Map.equal_of_apply_eq
  intro d point
  let line := old.line.apply point
  have onCap : (endpoint R.total false).apply line = point.val.1.val.2 :=
    congrArg (fun map => (map.apply point).val.1) old.projects
  have onLine : right.val.apply line = point.val.2.val.2 :=
    congrArg (fun map => (map.apply point).val.2) old.projects
  let rightEnd := rightChange.val.natural line (CubeSub.close false)
  let onCommon := (congrArg (fun (read : Move R C') => read.val.apply line) right_eq).symm.trans
    (congrArg commonChange.val.apply onLine)
  exact Subtype.ext (Prod.ext (rightEnd.trans (congrArg rightChange.val.apply onCap)) onCommon)

/-- Prescribe the transported whole lift on the real monic earlier
    arity. A relative lifting choice then commutes with its strict
    comparison on that entire named part. -/
theorem rectify_commutes
    (mono : Mono (arityMove left right left' right' leftChange rightChange commonChange left_eq right_eq))
    (lifts : LiftsMonos (relativeLower right'.val)) :
    ∃ chosen : Rectification left' right'
      (arityMove left right left' right' leftChange rightChange commonChange left_eq right_eq)
      (transported left right rightChange old),
      (arityMove left right left' right' leftChange rightChange commonChange left_eq right_eq).thenMap
        chosen.strict =
        old.strict.thenMap (strictMove right left left' right' leftChange rightChange commonChange left_eq right_eq) := by
  obtain ⟨chosen⟩ := rectify left' right'
    (arityMove left right left' right' leftChange rightChange commonChange left_eq right_eq)
    (transported left right rightChange old) (read_transport left right left' right' leftChange rightChange
      commonChange left_eq right_eq old) mono lifts
  refine ⟨chosen, Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext rfl ?_)⟩
  have reads := congrArg (fun map => map.apply point) chosen.fixes
  exact (congrArg (endpoint R'.total true).apply reads).trans
    (rightChange.val.natural (old.line.apply point) (CubeSub.close true))

end Compare
end
end NatCubical.Glue.Sections.SignatureNativePrefixNamedBoundaryRectification
