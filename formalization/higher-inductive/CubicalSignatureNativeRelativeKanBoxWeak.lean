import CubicalSignatureNativeRelativeKanBoxSignature
import CubicalSignatureNativeSignedAttachmentMotion
import CubicalSignatureNativePrefixRecursiveCellAcyclic

namespace NatCubical.Glue.Sections.SignatureNativeRelativeKanBoxWeak

open BoundSides (CubeSub Dimension)
open SignatureIdentityCompiler (Context)
open SignatureNativeRelativeKanBoxArity (boxes)
open SignatureNativeRelativeKanBoxSignature (BoxCylinder Boundary originalFace wallFace capFace inputMap signature firstStage)
open SignatureNativePathInputRule (Clock)
open RelativeMapHomotopy (endPosition)
open SignatureNativeClockEndpoints (endPosition_restrict)
open SignatureNativePrefixSignedClockSystems (single_holds)
open SignatureNativeAttachmentCylinder (clockContraction toVertex)
open SignatureNativePrefixRecursiveCellTower (Object Move Stage)
open SignatureNativeGuardedCellFilling (inclusion)
open SignatureNativePrefixTestArities (Tests)
open SignatureNativePrefixSliceTestHomotopies (Laws Inverse inverse_weak)
open SignatureNativePrefixLoopPairLifting (Mono)

universe u

noncomputable section

section Absolute

variable {S T : Context.{u}} (includeMap : Map S T) (mono : Mono includeMap)
  (hom : RelativeMapHomotopy (toVertex T) (toVertex T))
  (back : Map T S)
  (starts : (hom.atEnd false).value = back.thenMap includeMap)
  (ends : (hom.atEnd true).value = Map.identityMap T)
  (closed : ∀ {d} (point : S.At d), ∃ named : S.At (d+1), includeMap.apply named = hom.line (includeMap.apply point))

private abbrev liftLine {d : Nat} (point : S.At d) := Classical.choose (closed point)

private theorem liftLine_reads {d : Nat} (point : S.At d) :
    includeMap.apply (liftLine includeMap hom closed point) = hom.line (includeMap.apply point) :=
  Classical.choose_spec (closed point)

private def restricted : RelativeMapHomotopy (toVertex S) (toVertex S) where
  line := liftLine includeMap hom closed
  lineAt _ := rfl
  natural {d e} point sub := by
    apply mono (e+1)
    exact ((includeMap.natural (liftLine includeMap hom closed point) sub.lift).symm.trans
      (congrArg (fun line => T.restrict line sub.lift) (liftLine_reads includeMap hom closed point))).trans
        ((hom.natural (includeMap.apply point) sub).trans
          ((congrArg hom.line (includeMap.natural point sub)).trans
            (liftLine_reads includeMap hom closed (S.restrict point sub)).symm))

/-- A homotopy from a retraction into a monic subobject restricts to
    that subobject when its whole line lands in the subobject. -/
def inverseOfStable : Inverse (toVertex S) (toVertex T) ⟨includeMap, rfl⟩ where
  back := ⟨back, rfl⟩
  source := restricted includeMap mono hom closed
  target := hom
  source_lower := Map.equal_of_apply_eq fun {d} point => by
    apply mono d
    exact ((includeMap.natural (liftLine includeMap hom closed point) (CubeSub.close false)).symm.trans
      (congrArg (fun line => T.restrict line (CubeSub.close false)) (liftLine_reads includeMap hom closed point))).trans
        (congrArg (fun map => map.apply (includeMap.apply point)) starts)
  source_upper := Map.equal_of_apply_eq fun {d} point => by
    apply mono d
    exact ((includeMap.natural (liftLine includeMap hom closed point) (CubeSub.close true)).symm.trans
      (congrArg (fun line => T.restrict line (CubeSub.close true)) (liftLine_reads includeMap hom closed point))).trans
        (congrArg (fun map => map.apply (includeMap.apply point)) ends)
  target_lower := starts
  target_upper := ends

end Absolute

variable {A : Context.{u}} (X : Object A)

private theorem fixed_cap (d : Nat) :
    (clockContraction.{u} false).line (⟨endPosition false⟩ : Clock.{u}.At d) = ⟨endPosition false⟩ := by
  apply congrArg ULift.up
  apply Quot.sound
  intro _ _
  rfl

/-- The new time coordinate sends each existing name r to r ∧ t.
    The original box is weakened in the new time, including its wall. -/
def cylinder : RelativeMapHomotopy (toVertex (BoxCylinder X)) (toVertex (BoxCylinder X)) where
  line point := ((boxes X).restrict point.1 CubeSub.weaken, (clockContraction.{u} false).line point.2)
  lineAt _ := rfl
  natural point sub := Prod.ext (restrict_weaken_lift (boxes X) point.1 sub)
    ((clockContraction.{u} false).natural point.2 sub)

/-- The contraction sends everything to the original cap at time zero. -/
def cap : Map (BoxCylinder X) (Boundary X) where
  apply point := ⟨(point.1, ⟨endPosition false⟩), .inr ((single_holds.{u} false _).mpr rfl)⟩
  natural _ sub := Subtype.ext (Prod.ext rfl (congrArg ULift.up (endPosition_restrict false sub)))

theorem cylinder_lower :
    ((cylinder X).atEnd false).value = (cap X).thenMap (inclusion (originalFace X)) :=
  Map.equal_of_apply_eq fun point =>
    Prod.ext (restrict_weaken_close (boxes X) point.1 false) ((clockContraction.{u} false).lower point.2)

theorem cylinder_upper :
    ((cylinder X).atEnd true).value = Map.identityMap (BoxCylinder X) :=
  Map.equal_of_apply_eq fun point =>
    Prod.ext (restrict_weaken_close (boxes X) point.1 true) ((clockContraction.{u} false).upper point.2)

theorem cylinder_boundary {d : Nat} (point : (BoxCylinder X).At d) (active : (originalFace X).Holds point) :
    (originalFace X).Holds ((cylinder X).line point) := by
  rcases active with wall | lower
  · exact .inl ((wallFace X).stable wall CubeSub.weaken)
  · have atZero : point.2 = ⟨endPosition false⟩ :=
      congrArg ULift.up ((single_holds.{u} false point.2).mp lower)
    exact .inr ((single_holds.{u} false _).mpr (congrArg ULift.down
      ((congrArg (fun tick => (clockContraction.{u} false).line tick) atZero).trans (fixed_cap d))))

/-- Original cap and wall inclusion is an absolute cubical homotopy
    equivalence. The contraction is stationary over the point. -/
def guardInverse : Inverse (toVertex (Boundary X)) (toVertex (BoxCylinder X))
    ⟨inclusion (originalFace X), rfl⟩ :=
  inverseOfStable (inclusion (originalFace X)) (fun _ _ _ same => Subtype.ext same)
    (cylinder X) (cap X) (cylinder_lower X) (cylinder_upper X)
    (fun point => ⟨⟨(cylinder X).line point.val, cylinder_boundary X point.val point.property⟩, rfl⟩)

theorem guardWeak {test : Tests.{u}} (laws : Laws test) :
    test.weak ((signature A).includeGuard X).val :=
  inverse_weak (first := toVertex (Boundary X)) (next := toVertex (BoxCylinder X)) laws (guardInverse X)

open SignatureNativePrefixRecursiveCellAcyclic (IsPushout)

theorem firstWeak {test : Tests.{u}} (laws : Laws test)
    (pushouts : SignatureNativePrefixRecursiveCellAcyclic.Laws (fun {_ _} map => test.weak map)) :
    test.weak (firstStage X).inclusion.val :=
  pushouts.pushout (IsPushout.literal ((signature A).includeGuard X).val ((signature A).boundary X).val)
    ((signature A).guard_mono X) (guardWeak X laws)

section AttachingUnion

open SignatureNativePrefixRecursiveCellStep (Domain includeFace includeOld assigned)
open SignatureNativePrefixCellAttachment (seed)

variable {X Y : Object A} (change : Move X Y)

theorem cylinder_change {d : Nat} (point : (BoxCylinder X).At d) :
    (inputMap change).apply ((cylinder X).line point) =
      (cylinder Y).line ((inputMap change).apply point) :=
  Prod.ext ((SignatureNativeRelativeKanBoxArity.map change).natural point.1 CubeSub.weaken).symm rfl

private abbrev onFace := ((signature A).guard.map change).val
private abbrev onOld := ((signature A).includeGuard X).val
private abbrev ontoNew := ((signature A).includeGuard Y).val
private abbrev ontoOld := ((signature A).input.map change).val

abbrev Attaching := Domain (onFace change) (onOld (X := X))

abbrev attaching :=
  SignatureNativePrefixRecursiveCellStep.inclusion (ontoNew (Y := Y)) (ontoOld change)
    (onFace change) (onOld (X := X)) ((signature A).guard_natural change)

theorem attaching_mono (monic : Mono change.val) : Mono (attaching change) :=
  SignatureNativePrefixRecursiveCellStep.inclusion_mono _ _ _ _ _
    ((signature A).guard_mono Y) ((signature A).input_mono change monic) ((signature A).overlap change monic)

private theorem attaching_stable {d : Nat} (point : (Attaching change).At d) :
    ∃ named : (Attaching change).At (d+1), (attaching change).apply named = (cylinder Y).line ((attaching change).apply point) := by
  induction point using Quot.ind with
  | mk point =>
    cases point with
    | inl boundary =>
      let given : (Boundary Y).At d := boundary
      let moved : (Boundary Y).At (d+1) := ⟨(cylinder Y).line given.val, cylinder_boundary Y given.val given.property⟩
      exact ⟨(includeFace (onFace change) (onOld (X := X))).apply moved, rfl⟩
    | inr old =>
      exact ⟨(includeOld (onFace change) (onOld (X := X))).apply ((cylinder X).line old), cylinder_change change old⟩

private abbrev attachingCap := (cap Y).thenMap (includeFace (onFace change) (onOld (X := X)))

/-- Both the cap-plus-wall and the complete image of the older boxes
    are preserved, so the original attaching union is a deformation
    retract of the whole new cylinder. -/
def attachingInverse (monic : Mono change.val) :
    Inverse (toVertex (Attaching change)) (toVertex (BoxCylinder Y)) ⟨attaching change, rfl⟩ :=
  inverseOfStable (attaching change) (attaching_mono change monic)
    (cylinder Y) (attachingCap change) (cylinder_lower Y) (cylinder_upper Y) (attaching_stable change)

theorem attachingWeak (monic : Mono change.val) {test : Tests.{u}} (laws : Laws test) :
    test.weak (attaching change) :=
  inverse_weak laws (attachingInverse change monic)

end AttachingUnion

open SignatureNativePrefixRecursiveCellStep (assigned)
open SignatureNativePrefixCellAttachment (seed)

/-- The actual box successor is weak by the pushout law. No weakness
    hypothesis about the incoming stage map is needed. -/
theorem advanceWeak {test : Tests.{u}} (laws : Laws test)
    (pushouts : SignatureNativePrefixRecursiveCellAcyclic.Laws (fun {_ _} map => test.weak map))
    (stage : Stage (signature A)) :
    test.weak stage.advance.inclusion.val := by
  let onFace := ((signature A).guard.map stage.inclusion).val
  let onOld := ((signature A).includeGuard stage.before).val
  let boundary := ((signature A).boundary stage.after).val
  let previous := stage.operation.val
  let agrees := ((signature A).boundary_natural stage.inclusion).trans stage.boundary_eq.symm
  let glue := assigned onFace onOld boundary previous agrees
  change test.weak (seed (attaching stage.inclusion) glue)
  exact pushouts.pushout (IsPushout.literal (attaching stage.inclusion) glue)
    (attaching_mono stage.inclusion stage.preserves) (attachingWeak stage.inclusion stage.preserves laws)

end
end NatCubical.Glue.Sections.SignatureNativeRelativeKanBoxWeak
