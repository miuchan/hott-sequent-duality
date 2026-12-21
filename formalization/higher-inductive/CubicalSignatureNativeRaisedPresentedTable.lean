import CubicalSignatureNativeRaisedPresentedFactor
import CubicalSignatureNativeRaisedDependentTableCharts

namespace NatCubical.Glue.Sections.SignatureNativeRaisedPresentedTable

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeRelativeKanSmallness (raised raisedMap)
open SignatureNativeRaisedTableSupport (raiseObject)
open SignatureNativeRaisedStructuralCharts (Chart)
open SignatureNativeRaisedStructuralGuards (ParameterMatch)
open SignatureNativeRaisedDependentTableCharts (tableChart)
open SignatureNativeRaisedPresentedComparison (Presented observe observe_amalgam observe_project observe_restrict)
open SignatureNativeRaisedPresentedFactor (observe_injective)
open SignatureNativePrefixRecursiveCellTower (Object Move Endofunctor)
open SignatureNativePrefixRecursiveFixedGuards (Parameter PreservesMonos)
open SignatureNativePrefixRawArityMonos (table)
open SignatureNativePrefixRelativeMapSpaces (snd)
open SignatureNativePrefixTableContinuity (Probe)
open SignatureNativeArityMotionTables (Tables)
open DependentProduct (Section)

universe u

noncomputable section

section Index

variable {A Q K : Context.{u}} {F : Endofunctor A} (q : Map Q K) (slots : Parameter F Q) {X : Object A}

private theorem readsTable {d e : Nat} {left right : (Tables q (snd A Q)).At d} (same : left = right)
    (sub : CubeSub d e) (slot : Q.At e)
    (leftAt : q.apply slot = K.restrict left.1 sub) (rightAt : q.apply slot = K.restrict right.1 sub) :
    left.2.apply sub slot leftAt = right.2.apply sub slot rightAt := by
  cases same
  rfl

private theorem reads_index {d e : Nat} (point : ((table q F slots).obj X).total.At d)
    (sub : CubeSub d e) (slot : Q.At e)
    (named : q.apply slot = K.restrict point.val.2.1 sub)
    (expected : q.apply slot = K.restrict point.val.1.2 sub) :
    (F.obj X).project.apply (point.val.2.2.apply sub slot named) = A.restrict point.val.1.1 sub :=
  congrArg Prod.fst (readsTable q point.property sub slot named expected)

end Index

variable {A Q K : Context.{u}} {F : Endofunctor A} {G : Endofunctor (raised A)}
  (body : Chart F G) (q : Map Q K) (old : Parameter F Q) (upper : Parameter G (raised Q))
  (slots : ParameterMatch body old upper) (mono : PreservesMonos G) (has : Presented body)

include slots in
private theorem observe_slot {X : Object A} {Y : Object (raised A)} (view : Move (raiseObject X) Y)
    {d : Nat} (point : (F.obj X).total.At d) :
    (upper.map Y).apply (observe body view point) = ULift.up ((old.map X).apply point) :=
  (congrArg (fun map => map.apply ((body.name X).val.apply ⟨point⟩)) (upper.natural view)).trans
    (congrArg (fun map => map.apply ⟨point⟩) (slots X))

include mono has in
/-- The actual dependent table has an old representative over the
same result and parameter. Its original generalized probes index the
old common image. Monicity reflects every original slot restriction
and congruence equation to that image. -/
theorem tabulate : Presented (tableChart body q old upper slots) := by
  intro Y d point
  let base := point.val.2.1.down
  let I := Probe q base
  let request (i : I) := point.val.2.2.apply i.sub ⟨i.slot⟩ (congrArg ULift.up i.over)
  let chosen (i : I) := Classical.choice (has Y (request i))
  let pieces (i : I) := (chosen i).old
  let views (i : I) := (chosen i).view
  let common := SignatureNativeRaisedProbeAmalgam.object pieces views
  let embed := SignatureNativeRaisedProbeAmalgam.embed pieces views
  let includeName (i : I) := SignatureNativeRaisedProbeAmalgam.insert pieces views i
  let actual (i : I) := (F.map (includeName i)).val.apply (chosen i).input
  have showed (i : I) : observe body embed (actual i) = request i :=
    (observe_amalgam body pieces views i (chosen i).input).trans (chosen i).reads
  have reflect := observe_injective body mono embed (SignatureNativeRaisedProbeAmalgam.embed_mono pieces views)
  let oldTable : Section q (old.map common) base := {
    apply sub slot fits := actual ⟨_, sub, slot, fits⟩
    atArgument sub slot fits := by
      let source : I := ⟨_, sub, slot, fits⟩
      exact congrArg ULift.down ((observe_slot body old upper slots embed (actual source)).symm.trans
        ((congrArg (upper.map Y).apply (showed source)).trans
          (point.val.2.2.atArgument sub ⟨slot⟩ (congrArg ULift.up fits))))
    natural sub slot fits next later := by
      let first : I := ⟨_, sub, slot, fits⟩
      let after : I := ⟨_, sub.thenDo next, Q.restrict slot next, later⟩
      apply reflect _
      exact (observe_restrict body embed (actual first) next).symm.trans
        ((congrArg (fun value => (G.obj Y).total.restrict value next) (showed first)).trans
          ((point.val.2.2.natural sub ⟨slot⟩ (congrArg ULift.up fits) next (congrArg ULift.up later)).trans
            (showed after).symm))
    congruent {e sub next} same slot fits later := by
      let first : I := ⟨e, sub, slot, fits⟩
      let after : I := ⟨e, next, slot, later⟩
      apply reflect _
      exact (showed first).trans ((point.val.2.2.congruent same ⟨slot⟩ (congrArg ULift.up fits) (congrArg ULift.up later)).trans
        (showed after).symm) }
  let named : ((table q F old).obj common).total.At d := by
    refine ⟨((point.val.1.1.down, point.val.1.2.down), ⟨base, oldTable⟩), ?_⟩
    have baseReads := congrArg ULift.down (congrArg Sigma.fst point.property)
    apply Sigma.ext baseReads
    apply Section.dependent_ext baseReads
    intro e sub slot fits expected
    let selected : I := ⟨e, sub, slot, fits⟩
    refine Prod.ext ?_ (oldTable.atArgument sub slot fits)
    exact congrArg ULift.down ((observe_project body embed (actual selected)).symm.trans
      ((congrArg (G.obj Y).project.apply (showed selected)).trans
        (reads_index (raisedMap q) upper point sub ⟨slot⟩ (congrArg ULift.up fits) (congrArg ULift.up expected))))
  refine ⟨⟨common, embed, named, ?_⟩⟩
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · rfl
  refine Sigma.ext rfl (heq_of_eq (Section.ext ?_))
  intro e sub slot fits
  exact showed ⟨e, sub, slot.down, congrArg ULift.down fits⟩

end
end NatCubical.Glue.Sections.SignatureNativeRaisedPresentedTable
