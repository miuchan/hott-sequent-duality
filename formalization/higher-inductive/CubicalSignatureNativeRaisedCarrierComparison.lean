import CubicalSignatureNativeRaisedStructuralComparisons
import CubicalSignatureNativeRawSubstitutionExpressions

namespace NatCubical.Glue.Sections.SignatureNativeRaisedCarrierComparison

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeRelativeKanSmallness (raised)
open SignatureNativeRaisedTableSupport (raiseObject raiseMove)
open SignatureNativeRaisedStructuralCharts (Chart carrier)
open SignatureNativeRaisedStructuralGuards (ComparisonMatch)
open SignatureNativePrefixRecursiveCellTower (Object Move Endofunctor)
open SignatureNativePrefixRawArityMonos (Comparison variableArity)

universe u

noncomputable section

variable {A : Context.{u}} {F : Endofunctor A} {G : Endofunctor (raised A)}
  (chart : Chart F G) (source : Comparison (variableArity A) F)

private def probe (d : Nat) : Context.{u} where
  At e := ULift.{u+1,0} ((representable d).At e)
  restrict point sub := ⟨(representable d).restrict point.down sub⟩
  identity point := congrArg ULift.up ((representable d).identity point.down)
  compose point first next := congrArg ULift.up ((representable d).compose point.down first next)
  congruent {_ _} point {_ _} same := congrArg ULift.up ((representable d).congruent point.down same)

private abbrev lower {d : Nat} : Map (probe.{u} d) (representable d) := ⟨ULift.down, fun _ _ => rfl⟩
private abbrev lowest {d : Nat} : Map (raised (probe.{u} d)) (representable d) := ⟨fun p => p.down.down, fun _ _ => rfl⟩

private def namedObject {d : Nat} (base : A.At d) : Object A :=
  ⟨probe d, lower.thenMap (nameMap base)⟩

private def oldName (X : Object A) {d : Nat} (point : X.total.At d) :
    Move (namedObject (X.project.apply point)) X :=
  ⟨lower.thenMap (nameMap point), congrArg lower.thenMap (nameMap_natural X.project point)⟩

private def nameAt (Y : Object (raised A)) {d : Nat} (base : A.At d) (point : Y.total.At d)
    (over : Y.project.apply point = ULift.up base) : Move (raiseObject (namedObject base)) Y :=
  ⟨lowest.thenMap (nameMap point), (congrArg lowest.thenMap (nameMap_natural Y.project point)).trans
    ((congrArg (fun a => lowest.thenMap (nameMap a)) over).trans (Map.equal_of_apply_eq fun point => by
      cases point with
      | up point =>
        cases point with
        | up point => induction point using Quot.ind <;> rfl))⟩

private def probeChange {d e : Nat} (base : A.At d) (sub : CubeSub d e) :
    Move (namedObject (A.restrict base sub)) (namedObject base) :=
  ⟨⟨fun point => ⟨(cubeMap sub).apply point.down⟩, fun point move => congrArg ULift.up ((cubeMap sub).natural point.down move)⟩,
    (congrArg lower.thenMap (nameMap_restrict base sub)).symm⟩

private theorem nameAt_restrict (Y : Object (raised A)) {d e : Nat} (base : A.At d) (point : Y.total.At d)
    (over : Y.project.apply point = ULift.up base) (sub : CubeSub d e)
    (restricted : Y.project.apply (Y.total.restrict point sub) = ULift.up (A.restrict base sub)) :
    nameAt Y (A.restrict base sub) (Y.total.restrict point sub) restricted =
      (raiseMove (probeChange base sub)).thenDo (nameAt Y base point over) :=
  Subtype.ext (congrArg lowest.thenMap (nameMap_restrict point sub))

private def namedValue {d : Nat} (base : A.At d) : (F.obj (namedObject base)).total.At d :=
  (source.value (namedObject base)).val.apply ⟨genericCube d⟩

private theorem namedValue_restrict {d e : Nat} (base : A.At d) (sub : CubeSub d e) :
    (F.obj (namedObject base)).total.restrict (namedValue source base) sub =
      (F.map (probeChange base sub)).val.apply (namedValue source (A.restrict base sub)) :=
  ((source.value (namedObject base)).val.natural ⟨genericCube d⟩ sub).trans
    ((congrArg (fun value => (source.value (namedObject base)).val.apply ⟨value⟩) (Russell.generic_restrict sub)).trans
      (congrArg (fun move => move.val.apply ⟨genericCube e⟩) (source.natural (probeChange base sub))).symm)

private def valueAt (Y : Object (raised A)) {d : Nat} (base : A.At d) (point : Y.total.At d)
    (over : Y.project.apply point = ULift.up base) : (G.obj Y).total.At d :=
  (G.map (nameAt Y base point over)).val.apply ((chart.name (namedObject base)).val.apply ⟨namedValue source base⟩)

private theorem valueAt_over (Y : Object (raised A)) {d : Nat} (base : A.At d) (point : Y.total.At d)
    (over : Y.project.apply point = ULift.up base) :
    (G.obj Y).project.apply (valueAt chart source Y base point over) = Y.project.apply point := by
  let old := namedObject base
  let value := namedValue source base
  let named := (chart.name old).val.apply ⟨value⟩
  exact (congrArg (fun map => map.apply named) (G.map (nameAt Y base point over)).property).trans
    ((congrArg (fun map => map.apply ⟨value⟩) (chart.name old).property).trans
      ((congrArg (fun map => ULift.up (map.apply ⟨genericCube d⟩)) (source.value old).property).trans
        ((congrArg ULift.up (nameMap_generic base)).trans over.symm)))

private theorem value_sensitive (Y : Object (raised A)) {d : Nat} (point : Y.total.At d)
    {before next : A.At d} (same : before = next)
    (first : Y.project.apply point = ULift.up before) (second : Y.project.apply point = ULift.up next) :
    valueAt chart source Y before point first = valueAt chart source Y next point second := by
  cases same
  rfl

private theorem valueAt_restrict (Y : Object (raised A)) {d e : Nat} (base : A.At d) (point : Y.total.At d)
    (over : Y.project.apply point = ULift.up base) (sub : CubeSub d e)
    (restricted : Y.project.apply (Y.total.restrict point sub) = ULift.up (A.restrict base sub)) :
    (G.obj Y).total.restrict (valueAt chart source Y base point over) sub =
      valueAt chart source Y (A.restrict base sub) (Y.total.restrict point sub) restricted := by
  let incoming := nameAt Y base point over
  let initial := namedObject base
  let named := (chart.name initial).val.apply ⟨namedValue source base⟩
  let step := probeChange base sub
  let earlier := (chart.name (namedObject (A.restrict base sub))).val.apply ⟨namedValue source (A.restrict base sub)⟩
  have moved : (G.obj (raiseObject initial)).total.restrict named sub =
      (G.map (raiseMove step)).val.apply earlier :=
    ((chart.name initial).val.natural ⟨namedValue source base⟩ sub).trans
      ((congrArg (fun value => (chart.name initial).val.apply ⟨value⟩) (namedValue_restrict source base sub)).trans
        (chart.natural_at step ⟨namedValue source (A.restrict base sub)⟩).symm)
  exact ((G.map incoming).val.natural named sub).trans
    ((congrArg (G.map incoming).val.apply moved).trans
      ((congrArg (fun move => move.val.apply earlier) (G.map_comp (raiseMove step) incoming)).symm.trans
        (congrArg (fun move => (G.map move).val.apply earlier) (nameAt_restrict Y base point over sub restricted).symm)))

private theorem nameAt_comp {Y Z : Object (raised A)} (move : Move Y Z) {d : Nat} (base : A.At d)
    (point : Y.total.At d) (over : Y.project.apply point = ULift.up base)
    (newOver : Z.project.apply (move.val.apply point) = ULift.up base) :
    (nameAt Y base point over).thenDo move = nameAt Z base (move.val.apply point) newOver :=
  Subtype.ext (congrArg lowest.thenMap (nameMap_natural move.val point))

/-- An original carrier comparison extends to the raised universe by
evaluation in the represented old slice over its actual result cube.
Only the target arity needs a promotion chart. -/
def promote : Comparison (variableArity (raised A)) G where
  value Y := ⟨⟨fun point => valueAt chart source Y (Y.project.apply point).down point rfl,
    fun point sub => by
      let base := (Y.project.apply point).down
      have same := congrArg ULift.down (Y.project.natural point sub)
      exact (valueAt_restrict chart source Y base point rfl sub (Y.project.natural point sub).symm).trans
        (value_sensitive chart source Y (Y.total.restrict point sub) same (Y.project.natural point sub).symm rfl)⟩,
    Map.equal_of_apply_eq fun point => valueAt_over chart source Y (Y.project.apply point).down point rfl⟩
  natural {Y Z} move := Subtype.ext (Map.equal_of_apply_eq fun point => by
    let base := (Y.project.apply point).down
    let name := nameAt Y base point rfl
    let value := (chart.name (namedObject base)).val.apply ⟨namedValue source base⟩
    have fits : Z.project.apply (move.val.apply point) = ULift.up base :=
      congrArg (fun map => map.apply point) move.property
    exact ((congrArg (fun map => map.val.apply value) (G.map_comp name move)).symm.trans
      (congrArg (fun next => (G.map next).val.apply value) (nameAt_comp move base point rfl fits))).trans
        (value_sensitive chart source Z (move.val.apply point) (congrArg ULift.down fits).symm fits rfl))

/-- The promoted arbitrary carrier comparison computes the original
semantic map exactly on each actual raised original carrier. -/
theorem promote_reads : ComparisonMatch (carrier A) chart source (promote chart source) := by
  intro X
  apply Subtype.ext
  apply Map.equal_of_apply_eq
  intro d point
  let base := X.project.apply point.down
  let old := namedObject base
  have name : nameAt (raiseObject X) base point rfl = raiseMove (oldName X point.down) := by
    apply Subtype.ext
    apply Map.equal_of_apply_eq
    intro e probe
    cases probe with
    | up probe =>
      cases probe with
      | up probe => induction probe using Quot.ind <;> rfl
  exact (congrArg (fun move => (G.map move).val.apply ((chart.name old).val.apply ⟨namedValue source base⟩)) name).trans
    ((chart.natural_at (oldName X point.down) ⟨namedValue source base⟩).trans
      (congrArg (fun value => (chart.name X).val.apply ⟨value⟩)
        ((congrArg (fun move => move.val.apply ⟨genericCube d⟩) (source.natural (oldName X point.down))).trans
          (congrArg (source.value X).val.apply (nameMap_generic point.down)))))

/-- For represented carrier inputs, the exact old reading determines
the full promoted natural map at every upper carrier. -/
theorem promote_unique (candidate : Comparison (variableArity (raised A)) G)
    (reads : ComparisonMatch (carrier A) chart source candidate) : candidate = promote chart source := by
  apply SignatureNativeRawSubstitutionExpressions.comparison_ext
  intro Y
  apply Subtype.ext
  apply Map.equal_of_apply_eq
  intro d point
  let base := (Y.project.apply point).down
  let old := namedObject base
  let input := nameAt Y base point rfl
  let generic : (raiseObject old).total.At d := ⟨⟨genericCube d⟩⟩
  have lands : input.val.apply generic = point := nameMap_generic point
  have natural := congrArg (fun move => move.val.apply generic) (candidate.natural input)
  have oldValue := congrArg (fun move => move.val.apply generic) (reads old)
  exact (congrArg (candidate.value Y).val.apply lands).symm.trans
    (natural.symm.trans (congrArg (G.map input).val.apply oldValue))

end
end NatCubical.Glue.Sections.SignatureNativeRaisedCarrierComparison
