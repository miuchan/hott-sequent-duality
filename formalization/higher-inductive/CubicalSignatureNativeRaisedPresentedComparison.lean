import CubicalSignatureNativeRaisedProbeAmalgam
import CubicalSignatureNativeRawSubstitutionExpressions

namespace NatCubical.Glue.Sections.SignatureNativeRaisedPresentedComparison

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeRelativeKanSmallness (raised)
open SignatureNativeRaisedTableSupport (raiseObject raiseMove)
open SignatureNativeRaisedStructuralCharts (Chart)
open SignatureNativeRaisedStructuralGuards (ComparisonMatch)
open SignatureNativePrefixRecursiveCellTower (Object Move Endofunctor)
open SignatureNativePrefixRecursiveFixedGuards (PreservesMonos)
open SignatureNativePrefixRawArityMonos (Comparison)
open SignatureNativeRawSubstitutionExpressions (comparison_ext)

universe u

noncomputable section

variable {A : Context.{u}} {F : Endofunctor A} {G : Endofunctor (raised A)}

/-- Transport one actual old arity cube to a named upper carrier. -/
def observe (chart : Chart F G) {X : Object A} {Y : Object (raised A)}
    (view : Move (raiseObject X) Y) {d : Nat} (point : (F.obj X).total.At d) : (G.obj Y).total.At d :=
  (G.map view).val.apply ((chart.name X).val.apply ⟨point⟩)

theorem observe_project (chart : Chart F G) {X : Object A} {Y : Object (raised A)}
    (view : Move (raiseObject X) Y) {d : Nat} (point : (F.obj X).total.At d) :
    (G.obj Y).project.apply (observe chart view point) = ULift.up ((F.obj X).project.apply point) :=
  (congrArg (fun map => map.apply ((chart.name X).val.apply ⟨point⟩)) (G.map view).property).trans
    (congrArg (fun map => map.apply ⟨point⟩) (chart.name X).property)

theorem observe_restrict (chart : Chart F G) {X : Object A} {Y : Object (raised A)}
    (view : Move (raiseObject X) Y) {d e : Nat} (point : (F.obj X).total.At d) (sub : CubeSub d e) :
    (G.obj Y).total.restrict (observe chart view point) sub = observe chart view ((F.obj X).total.restrict point sub) :=
  ((G.map view).val.natural ((chart.name X).val.apply ⟨point⟩) sub).trans
    (congrArg (G.map view).val.apply ((chart.name X).val.natural ⟨point⟩ sub))

theorem observe_then (chart : Chart F G) {X : Object A} {Y Z : Object (raised A)}
    (view : Move (raiseObject X) Y) (move : Move Y Z) {d : Nat} (point : (F.obj X).total.At d) :
    (G.map move).val.apply (observe chart view point) = observe chart (view.thenDo move) point :=
  (congrArg (fun map => map.val.apply ((chart.name X).val.apply ⟨point⟩)) (G.map_comp view move)).symm

theorem observe_old (chart : Chart F G) {X Z : Object A} {Y : Object (raised A)}
    (old : Move X Z) (view : Move (raiseObject Z) Y) {d : Nat} (point : (F.obj X).total.At d) :
    observe chart ((raiseMove old).thenDo view) point = observe chart view ((F.map old).val.apply point) :=
  (observe_then chart (raiseMove old) view point).symm.trans (congrArg (G.map view).val.apply (chart.natural_at old ⟨point⟩))

theorem observe_amalgam (chart : Chart F G) {I : Type (u+1)} {Y : Object (raised A)}
    (pieces : I → Object A) (views : ∀ i, Move (raiseObject (pieces i)) Y)
    (i : I) {d : Nat} (point : (F.obj (pieces i)).total.At d) :
    observe chart (SignatureNativeRaisedProbeAmalgam.embed pieces views)
      ((F.map (SignatureNativeRaisedProbeAmalgam.insert pieces views i)).val.apply point) = observe chart (views i) point :=
  (observe_old chart (SignatureNativeRaisedProbeAmalgam.insert pieces views i)
    (SignatureNativeRaisedProbeAmalgam.embed pieces views) point).symm.trans
    (congrArg (fun view => observe chart view point) (SignatureNativeRaisedProbeAmalgam.factor pieces views i))

/-- An upper arity cube is presented by a whole original arity cube
and a genuine map from its old carrier into the upper model. -/
structure Witness (chart : Chart F G) {Y : Object (raised A)} {d : Nat} (point : (G.obj Y).total.At d) where
  old : Object A
  view : Move (raiseObject old) Y
  input : (F.obj old).total.At d
  reads : observe chart view input = point

def Presented (chart : Chart F G) : Prop :=
  ∀ (Y : Object (raised A)) {d : Nat} (point : (G.obj Y).total.At d), Nonempty (Witness chart point)

namespace Witness

variable {chart : Chart F G} {Y : Object (raised A)} {d : Nat} {point : (G.obj Y).total.At d}
  (witness : Witness chart point)

def restrict {e : Nat} (sub : CubeSub d e) : Witness chart ((G.obj Y).total.restrict point sub) :=
  ⟨witness.old, witness.view, (F.obj witness.old).total.restrict witness.input sub,
    (observe_restrict chart witness.view witness.input sub).symm.trans
      (congrArg (fun value => (G.obj Y).total.restrict value sub) witness.reads)⟩

def thenMove {Z : Object (raised A)} (move : Move Y Z) : Witness chart ((G.map move).val.apply point) :=
  ⟨witness.old, witness.view.thenDo move, witness.input,
    (observe_then chart witness.view move witness.input).symm.trans (congrArg (G.map move).val.apply witness.reads)⟩

end Witness

section Promote

variable {H : Endofunctor A} {L : Endofunctor (raised A)} (chart : Chart F G) (target : Chart H L)
  (monic : PreservesMonos G) (presented : Presented chart) (oldMap : Comparison F H)

private def candidate {Y : Object (raised A)} {d : Nat} {point : (G.obj Y).total.At d}
    (witness : Witness chart point) : (L.obj Y).total.At d :=
  observe target witness.view ((oldMap.value witness.old).val.apply witness.input)

private abbrev Side := ULift.{u+1,0} Bool

include monic in
private theorem candidates_equal {Y : Object (raised A)} {d : Nat} {point : (G.obj Y).total.At d}
    (before after : Witness chart point) : candidate chart target oldMap before = candidate chart target oldMap after := by
  let witness (i : Side.{u}) : Witness chart point := if i.down then after else before
  let pieces (i : Side.{u}) := (witness i).old
  let views (i : Side.{u}) := (witness i).view
  let common := SignatureNativeRaisedProbeAmalgam.object pieces views
  let embed := SignatureNativeRaisedProbeAmalgam.embed pieces views
  let join (i : Side.{u}) := SignatureNativeRaisedProbeAmalgam.insert pieces views i
  let there (i : Side.{u}) := (F.map (join i)).val.apply (witness i).input
  have reads (i : Side.{u}) : observe chart embed (there i) = point :=
    (observe_amalgam chart pieces views i (witness i).input).trans (witness i).reads
  have upper : (chart.name common).val.apply ⟨there ⟨false⟩⟩ = (chart.name common).val.apply ⟨there ⟨true⟩⟩ :=
    monic embed (SignatureNativeRaisedProbeAmalgam.embed_mono pieces views) d ((reads ⟨false⟩).trans (reads ⟨true⟩).symm)
  have same : there ⟨false⟩ = there ⟨true⟩ :=
    congrArg ULift.down ((chart.name_read_at common ⟨there ⟨false⟩⟩).symm.trans
      ((congrArg (chart.read common).val.apply upper).trans (chart.name_read_at common ⟨there ⟨true⟩⟩)))
  have out (i : Side.{u}) : observe target embed ((oldMap.value common).val.apply (there i)) =
      candidate chart target oldMap (witness i) :=
    (congrArg (observe target embed)
      (congrArg (fun move => move.val.apply (witness i).input) (oldMap.natural (join i))).symm).trans
      (observe_amalgam target pieces views i ((oldMap.value (witness i).old).val.apply (witness i).input))
  exact (out ⟨false⟩).symm.trans
    ((congrArg (fun value => observe target embed ((oldMap.value common).val.apply value)) same).trans (out ⟨true⟩))

private def value (Y : Object (raised A)) {d : Nat} (point : (G.obj Y).total.At d) : (L.obj Y).total.At d :=
  candidate chart target oldMap (Classical.choice (presented Y point))

include monic in
private theorem value_reads {Y : Object (raised A)} {d : Nat} {point : (G.obj Y).total.At d}
    (witness : Witness chart point) :
    value chart target presented oldMap Y point = candidate chart target oldMap witness :=
  candidates_equal chart target monic oldMap _ witness

private theorem candidate_over {Y : Object (raised A)} {d : Nat} {point : (G.obj Y).total.At d}
    (witness : Witness chart point) : (L.obj Y).project.apply (candidate chart target oldMap witness) = (G.obj Y).project.apply point :=
  (observe_project target witness.view ((oldMap.value witness.old).val.apply witness.input)).trans
    ((congrArg (fun map => ULift.up (map.apply witness.input)) (oldMap.value witness.old).property).trans
      ((observe_project chart witness.view witness.input).symm.trans (congrArg (G.obj Y).project.apply witness.reads)))

/-- Every natural comparison out of a presented, mono-preserving
promoted source has a natural extension. The common old quotient
proves exact independence of the chosen old representative. -/
def promote : Comparison G L where
  value Y := ⟨⟨value chart target presented oldMap Y, fun point sub => by
    let named := Classical.choice (presented Y point)
    exact (observe_restrict target named.view ((oldMap.value named.old).val.apply named.input) sub).trans
      ((congrArg (observe target named.view) ((oldMap.value named.old).val.natural named.input sub)).trans
        (value_reads chart target monic presented oldMap (named.restrict sub)).symm)⟩,
    Map.equal_of_apply_eq fun point => candidate_over chart target oldMap (Classical.choice (presented Y point))⟩
  natural {Y _} move := Subtype.ext (Map.equal_of_apply_eq fun point => by
    let named := Classical.choice (presented Y point)
    exact (observe_then target named.view move ((oldMap.value named.old).val.apply named.input)).trans
      (value_reads chart target monic presented oldMap (named.thenMove move)).symm)

private theorem observe_identity (chart : Chart F G) (X : Object A) {d : Nat} (point : (F.obj X).total.At d) :
    observe chart (Move.id (raiseObject X)) point = (chart.name X).val.apply ⟨point⟩ :=
  congrArg (fun move => move.val.apply ((chart.name X).val.apply ⟨point⟩)) (G.map_id (raiseObject X))

/-- The new map reads the original comparison strictly at every
raised original carrier. -/
theorem promote_reads : ComparisonMatch chart target oldMap (promote chart target monic presented oldMap) := by
  intro X
  apply Subtype.ext
  apply Map.equal_of_apply_eq
  intro d point
  let named : Witness chart ((chart.name X).val.apply point) :=
    ⟨X, Move.id _, point.down, observe_identity chart X point.down⟩
  exact (value_reads chart target monic presented oldMap named).trans
    (observe_identity target X ((oldMap.value X).val.apply point.down))

/-- The same density determines the higher comparison uniquely. -/
theorem promote_unique (other : Comparison G L) (reads : ComparisonMatch chart target oldMap other) :
    other = promote chart target monic presented oldMap := by
  apply comparison_ext
  intro Y
  apply Subtype.ext
  apply Map.equal_of_apply_eq
  intro d point
  let named := Classical.choice (presented Y point)
  exact (congrArg (other.value Y).val.apply named.reads).symm.trans
    ((congrArg (fun move => move.val.apply ((chart.name named.old).val.apply ⟨named.input⟩))
      (other.natural named.view)).symm.trans
      (congrArg (L.map named.view).val.apply (congrArg (fun move => move.val.apply ⟨named.input⟩) (reads named.old))))

end Promote

end
end NatCubical.Glue.Sections.SignatureNativeRaisedPresentedComparison
