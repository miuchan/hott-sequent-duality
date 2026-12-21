import CubicalSignatureAlgebraMapPathComposition

namespace NatCubical.Glue.Sections.RelativeMapHomotopy

open BoundSides (CubeSub)
open SquareAxes (closeJ)

universe u v

variable {source middle target : Presheaf.{u}} {context nextContext : Presheaf.{v}}
  {overSource : Map source context} {overMiddle : Map middle context} {overTarget : Map target nextContext}
  {base : Map context nextContext} (maps : FamilyMap overMiddle overTarget base)

/-- Postcomposition of the actual relative path, allowing the
    endpoint family map to change its code and its base. -/
def postcomposePath (path : RelativeMapHomotopy overSource overMiddle) :
    RelativeMapHomotopy (overSource.thenMap base) overTarget where
  line point := maps.value.apply (path.line point)
  lineAt point := (maps.over (path.line point)).trans
    ((congrArg base.apply (path.lineAt point)).trans (base.natural (overSource.apply point) CubeSub.weaken).symm)
  natural point sub := (maps.value.natural (path.line point) sub.lift).trans (congrArg maps.value.apply (path.natural point sub))

def postcomposeEnd (sectionValue : FamilyMap overSource overMiddle (Map.identityMap context)) :
    FamilyMap (overSource.thenMap base) overTarget (Map.identityMap nextContext) :=
  ⟨sectionValue.value.thenMap maps.value, fun point =>
    (maps.over (sectionValue.value.apply point)).trans (congrArg base.apply (sectionValue.over point))⟩

theorem postcomposePath_end (path : RelativeMapHomotopy overSource overMiddle) (side : Bool) :
    (postcomposePath maps path).atEnd side = postcomposeEnd maps (path.atEnd side) :=
  FamilyMap.equal_of_value_eq fun point => maps.value.natural (path.line point) (CubeSub.close side)

variable (first next : RelativeMapHomotopy overSource overMiddle) (joins : first.atEnd true = next.atEnd false)

include joins in
theorem postcomposeJoin : (postcomposePath maps first).atEnd true = (postcomposePath maps next).atEnd false :=
  (postcomposePath_end maps first true).trans
    ((congrArg (postcomposeEnd maps) joins).trans (postcomposePath_end maps next false).symm)

include joins in
private theorem joinCube {d : Nat} (point : source.At d) :
    middle.restrict (first.line point) (CubeSub.close true) = middle.restrict (next.line point) (CubeSub.close false) :=
  congrArg (fun map => map.value.apply point) joins

variable (sourceKan : Kan Cofibrations.original overMiddle) (targetKan : Kan Cofibrations.original overTarget)

/-- Compare target-selected concatenation with postcomposition of
    source-selected concatenation by mapping the entire source filler.
    The comparison needs no preservation of the chosen compositions. -/
def postcomposeComparison : CoherenceSquare (overSource.thenMap base) overTarget where
  square point := Kan.concatenatePostcompose maps sourceKan targetKan (overSource.apply point)
    (first.line point) (next.line point) (first.lineAt point) (next.lineAt point) (joinCube first next joins point)
  over point := Kan.concatenatePostcompose_at maps sourceKan targetKan (overSource.apply point) _ _ _ _ _
  natural point sub := Kan.concatenatePostcompose_natural maps sourceKan targetKan (overSource.apply point) _ _ _ _ _ sub
    (overSource.natural point sub) (first.natural point sub) (next.natural point sub)

private theorem line_eq {f : Map source nextContext} {before after : RelativeMapHomotopy f overTarget}
    (same : @before.line = @after.line) : before = after := by
  cases before
  cases after
  cases same
  rfl

theorem postcomposeComparison_zero : (postcomposeComparison maps first next joins sourceKan targetKan).atEnd false =
    concatenate targetKan (postcomposePath maps first) (postcomposePath maps next) (postcomposeJoin maps first next joins) := by
  apply line_eq
  funext degree point
  exact Kan.concatenatePostcompose_zero maps sourceKan targetKan (overSource.apply point) _ _ _ _ _

theorem postcomposeComparison_one : (postcomposeComparison maps first next joins sourceKan targetKan).atEnd true =
    postcomposePath maps (concatenate sourceKan first next joins) := by
  apply line_eq
  funext degree point
  exact Kan.concatenatePostcompose_one maps sourceKan targetKan (overSource.apply point) _ _ _ _ _

theorem postcomposeComparison_fixed (side : Bool) {d : Nat} (point : source.At d) :
    target.restrict ((postcomposeComparison maps first next joins sourceKan targetKan).square point) (closeJ d side) =
      target.restrict ((if side then (postcomposePath maps next).atEnd true else (postcomposePath maps first).atEnd false).value.apply point)
        CubeSub.weaken := by
  cases side
  · exact Kan.concatenatePostcompose_fixed maps sourceKan targetKan (overSource.apply point) _ _ _ _ _ false
  · exact Kan.concatenatePostcompose_fixed maps sourceKan targetKan (overSource.apply point) _ _ _ _ _ true

theorem postcomposeComparison_precompose {earlier : Presheaf.{u}} (change : Map earlier source) :
    (postcomposeComparison maps first next joins sourceKan targetKan).precompose change =
      postcomposeComparison maps (first.precompose change) (next.precompose change) (congrArg (precomposeEnd change) joins)
        sourceKan targetKan := rfl

end NatCubical.Glue.Sections.RelativeMapHomotopy
