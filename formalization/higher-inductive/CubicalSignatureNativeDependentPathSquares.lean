import CubicalSignatureNativePrefixPaths

namespace NatCubical.Glue.Sections.SignatureNativeDependentPathSquares

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeDependentSorts (Model Arrow)
open SignatureNativeDependentMappingPaths (model index leftIndex rightIndex indexGraph indexTrajectory
  indexTrajectory_lower indexTrajectory_upper indexGraph_left indexGraph_trajectory left right graph
  graph_left trajectory_lower trajectory_index trajectory_graph totalTrajectory)
open SignatureNativeUniverseMappingPaths (trajectory readTriples model_family pack unpack unpack_pack)
open SignatureNativeDependentPathNames (name name_index name_left name_right name_trajectory)
open SignatureNativePointedMappingPaths (factor factor_first factor_last factor_over factor_trajectory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths
  (paths endpoint applyPaths)

universe u

noncomputable section

variable {B : Context.{u}} {X Y U V : Model B} {f : Arrow X Y} {g : Arrow U V}
  (source : Arrow X U) (target : Arrow Y V) (square : f.thenMap target = source.thenMap g)

private abbrev firstIndex := (leftIndex f).value.thenMap source.index.value
private abbrev baseIndex := (index f).family.projection

private theorem index_fit : (firstIndex (f := f) source).thenMap U.index.family.projection = baseIndex (f := f) :=
  Map.equal_of_apply_eq fun point => (source.index.over ((leftIndex f).value.apply point)).trans ((leftIndex f).over point)

private def indexLine : RelativeMapHomotopy (baseIndex (f := f)) V.index.family.projection where
  line point := target.index.value.apply ((indexTrajectory f).apply point)
  lineAt point := (target.index.over ((indexTrajectory f).apply point)).trans
    (((trajectory f.index).lineAt ((readTriples f.index).value.apply point)).trans
      (congrArg (B.restrict · CubeSub.weaken) ((readTriples f.index).over point)))
  natural point sub := (target.index.value.natural ((indexTrajectory f).apply point) sub.lift).trans
    (congrArg target.index.value.apply ((indexTrajectory f).natural point sub))

include square in
private theorem index_start : ((indexLine (f := f) target).atEnd false).value =
    (firstIndex (f := f) source).thenMap g.index.value := by
  apply Map.equal_of_apply_eq
  intro d point
  exact (target.index.value.natural ((indexTrajectory f).apply point) (CubeSub.close false)).trans
    ((congrArg (fun map : Map (index f).family.total Y.index.family.total => target.index.value.apply (map.apply point))
      (indexTrajectory_lower f)).trans
      (congrArg (fun arrow : Arrow X V => arrow.index.value.apply ((leftIndex f).value.apply point)) square))

/-- The actual native index map applies the two legs of the given square
    to the original source index and complete target index trajectory. -/
def mapIndex : SignatureNativeUniverseRoofs.Arrow (index f) (index g) :=
  ⟨factor g.index (baseIndex (f := f)) (firstIndex (f := f) source) (index_fit source)
    (indexLine (f := f) target) (index_start source target square),
    fun point => congrArg (fun map => map.apply point) (factor_over g.index (baseIndex (f := f))
      (firstIndex (f := f) source) (index_fit source) (indexLine (f := f) target) (index_start source target square))⟩

theorem mapIndex_left : (mapIndex source target square).thenFamily (leftIndex g) = (leftIndex f).thenFamily source.index :=
  FamilyMap.equal_of_value_eq fun point => congrArg (fun map => map.apply point) (factor_first g.index (baseIndex (f := f))
    (firstIndex (f := f) source) (index_fit source) (indexLine (f := f) target) (index_start source target square))

theorem mapIndex_trajectory : (mapIndex source target square).value.thenMap (indexTrajectory g) =
    (indexTrajectory f).thenMap (applyPaths target.index.value) :=
  Map.equal_of_apply_eq (factor_trajectory g.index (baseIndex (f := f)) (firstIndex (f := f) source)
    (index_fit source) (indexLine (f := f) target) (index_start source target square))

theorem mapIndex_right : (mapIndex source target square).thenFamily (rightIndex g) = (rightIndex f).thenFamily target.index := by
  apply FamilyMap.equal_of_value_eq
  intro d point
  exact (congrArg (fun map => map.apply ((mapIndex source target square).value.apply point)) (indexTrajectory_upper g)).symm.trans
    ((congrArg (fun map => V.index.family.total.restrict (map.apply point) (CubeSub.close true))
      (mapIndex_trajectory source target square)).trans
      ((target.index.value.natural ((indexTrajectory f).apply point) (CubeSub.close true)).trans
        (congrArg target.index.value.apply (congrArg (fun map => map.apply point) (indexTrajectory_upper f)))))

private abbrev selectedIndex := (model f).projection.value.thenMap (mapIndex source target square).value
private abbrev selectedSource := (left f).total.value.thenMap source.total.value
private abbrev selectedLine := (totalTrajectory f).thenMap (applyPaths target.total.value)

private theorem total_fit : (selectedSource (f := f) source).thenMap U.projection.value =
    (selectedIndex source target square).thenMap (leftIndex g).value := by
  apply Map.equal_of_apply_eq
  intro d point
  exact (source.commutes_at ((left f).total.value.apply point)).symm.trans
    ((congrArg source.index.value.apply ((left f).commutes_at point).symm).trans
      (congrArg (fun arrow => arrow.value.apply ((model f).projection.value.apply point))
        (mapIndex_left source target square)).symm)

include square in
private theorem total_start : (selectedLine (f := f) target).thenMap (endpoint V.total.family.total false) =
    (selectedSource (f := f) source).thenMap g.total.value := by
  apply Map.equal_of_apply_eq
  intro d point
  exact (target.total.value.natural ((totalTrajectory f).apply point) (CubeSub.close false)).trans
    ((congrArg (fun map : Map (model f).total.family.total Y.total.family.total => target.total.value.apply (map.apply point))
      (trajectory_lower f)).trans
      (congrArg (fun arrow : Arrow X V => arrow.total.value.apply ((left f).total.value.apply point)) square))

private theorem total_line : (selectedLine (f := f) target).thenMap (applyPaths V.projection.value) =
    (selectedIndex source target square).thenMap (indexTrajectory g) := by
  apply Map.equal_of_apply_eq
  intro d point
  exact (target.commutes_at ((totalTrajectory f).apply point)).symm.trans
    ((congrArg target.index.value.apply (trajectory_index f point)).trans
      (congrArg (fun map => map.apply ((model f).projection.value.apply point))
        (mapIndex_trajectory source target square)).symm)

private def named : Map (model f).total.family.total (model g).total.family.total :=
  SignatureNativeDependentPathNames.name (S := (model f).total.family.total) g
    (selectedIndex (f := f) (g := g) source target square) (selectedSource (f := f) source) (selectedLine (f := f) target)
    (total_fit source target square) (total_start source target square) (total_line source target square)

private theorem named_index : (named source target square).thenMap (model g).projection.value =
    selectedIndex source target square := name_index g _ _ _ _ _ _

private theorem named_left : (named source target square).thenMap (left g).total.value = selectedSource (f := f) source :=
  name_left g _ _ _ _ _ _

/-- A strict commutative square acts on the actual native path diagrams,
    retaining the full index path and the full total trajectory. -/
def map : Arrow (model f) (model g) where
  index := mapIndex source target square
  total := ⟨named source target square, fun point =>
    (((left g).total.over ((named source target square).apply point)).symm.trans
      ((congrArg U.total.family.projection.apply (congrArg (fun names => names.apply point) (named_left source target square))).trans
        ((source.total.over ((left f).total.value.apply point)).trans ((left f).total.over point))))⟩
  commutes := FamilyMap.equal_of_value_eq fun point => (congrArg (fun names => names.apply point) (named_index source target square)).symm

theorem map_left : (map source target square).thenMap (left g) = (left f).thenMap source :=
  Arrow.ext (mapIndex_left source target square)
    (FamilyMap.equal_of_value_eq fun point => congrArg (fun names => names.apply point) (named_left source target square))

theorem map_trajectory : (map source target square).total.value.thenMap (totalTrajectory g) =
    (totalTrajectory f).thenMap (applyPaths target.total.value) := name_trajectory g _ _ _ _ _ _

theorem map_right : (map source target square).thenMap (right g) = (right f).thenMap target := by
  apply Arrow.ext (mapIndex_right source target square)
  apply FamilyMap.equal_of_value_eq
  intro d point
  exact (congrArg (fun name => name.apply point) (name_right (S := (model f).total.family.total) g
    (selectedIndex (f := f) (g := g) source target square)
    (selectedSource (f := f) source) (selectedLine (f := f) target) (total_fit source target square)
    (total_start source target square) (total_line source target square))).trans
    ((target.total.value.natural ((totalTrajectory f).apply point) (CubeSub.close true)).trans
      (congrArg target.total.value.apply (congrArg (fun name => name.apply point) (SignatureNativeDependentMappingPaths.trajectory_upper f))))

section Ext

private def retag {M N : SignatureNativeUniverseRoofs.Model B} (same : M = N) :
    SignatureNativeUniverseRoofs.Arrow M N := by
  cases same
  exact FamilyMap.identityFamily M.family.projection

private theorem retag_injective {M N : SignatureNativeUniverseRoofs.Model B} (same : M = N) {d : Nat} :
    Function.Injective (@(retag same).value.apply d) := by
  cases same
  exact fun _ _ proof => proof

/-- The original left endpoint and the whole trajectory determine the
    actual point of the small native index path. -/
theorem index_ext_at (g : Arrow U V) {d : Nat} {one next : (index g).family.total.At d}
    (sameLeft : (leftIndex g).value.apply one = (leftIndex g).value.apply next)
    (sameLine : (indexTrajectory g).apply one = (indexTrajectory g).apply next) : one = next := by
  apply retag_injective (model_family g.index)
  let a := (readTriples g.index).value.apply one
  let b := (readTriples g.index).value.apply next
  have reads : (pack g.index).apply a = (pack g.index).apply b := Subtype.ext (Prod.ext sameLeft sameLine)
  exact (unpack_pack g.index a).symm.trans ((congrArg (unpack g.index).apply reads).trans (unpack_pack g.index b))

/-- The two levels of literal whole path data detect strict maps into
    the original native path apex. -/
theorem arrow_ext (g : Arrow U V) {W : Model B} {one next : Arrow W (model g)}
    (sameLeft : one.thenMap (left g) = next.thenMap (left g))
    (sameIndex : one.index.value.thenMap (indexTrajectory g) = next.index.value.thenMap (indexTrajectory g))
    (sameTotal : one.total.value.thenMap (totalTrajectory g) = next.total.value.thenMap (totalTrajectory g)) : one = next := by
  have indices : one.index = next.index := FamilyMap.equal_of_value_eq fun point => index_ext_at g
    (congrArg (fun arrow => arrow.index.value.apply point) sameLeft) (congrArg (fun map => map.apply point) sameIndex)
  refine Arrow.ext indices (FamilyMap.equal_of_value_eq fun point => SignatureNativeDependentPathNames.ext_at g ?_ ?_ ?_)
  · exact (one.commutes_at point).symm.trans ((congrArg (fun arrow => arrow.value.apply (W.projection.value.apply point))
      indices).trans (next.commutes_at point))
  · exact congrArg (fun arrow => arrow.total.value.apply point) sameLeft
  · exact congrArg (fun map => map.apply point) sameTotal

end Ext

theorem map_graph : (graph f).thenMap (map source target square) = source.thenMap (graph g) := by
  apply arrow_ext g
  · apply Arrow.ext <;> apply FamilyMap.equal_of_value_eq <;> intro d point
    · exact (congrArg (fun arrow => arrow.index.value.apply ((graph f).index.value.apply point))
        (map_left source target square)).trans
        ((congrArg (fun arrow => source.index.value.apply (arrow.index.value.apply point)) (graph_left f)).trans
          (congrArg (fun arrow => arrow.index.value.apply (source.index.value.apply point)) (graph_left g)).symm)
    · exact (congrArg (fun arrow => arrow.total.value.apply ((graph f).total.value.apply point))
        (map_left source target square)).trans
        ((congrArg (fun arrow => source.total.value.apply (arrow.total.value.apply point)) (graph_left f)).trans
          (congrArg (fun arrow => arrow.total.value.apply (source.total.value.apply point)) (graph_left g)).symm)
  · apply Map.equal_of_apply_eq
    intro d point
    exact (congrArg (fun map => map.apply ((indexGraph f).value.apply point)) (mapIndex_trajectory source target square)).trans
      ((congrArg target.index.value.apply (indexGraph_trajectory f point)).trans
        ((target.index.value.natural (f.index.value.apply point) CubeSub.weaken).symm.trans
          ((congrArg (fun arrow : Arrow X V => V.index.family.total.restrict (arrow.index.value.apply point) CubeSub.weaken) square).trans
            (indexGraph_trajectory g (source.index.value.apply point)).symm)))
  · apply Map.equal_of_apply_eq
    intro d point
    exact (congrArg (fun map => map.apply ((graph f).total.value.apply point)) (map_trajectory source target square)).trans
      ((congrArg target.total.value.apply (trajectory_graph f point)).trans
        ((target.total.value.natural (f.total.value.apply point) CubeSub.weaken).symm.trans
          ((congrArg (fun arrow : Arrow X V => V.total.family.total.restrict (arrow.total.value.apply point) CubeSub.weaken) square).trans
            (trajectory_graph g (source.total.value.apply point)).symm)))

theorem map_id (f : Arrow X Y)
    (unit : f.thenMap (Arrow.id Y) = (Arrow.id X).thenMap f) :
    map (Arrow.id X) (Arrow.id Y) unit = Arrow.id (model f) := by
  apply arrow_ext f
  · exact map_left (Arrow.id X) (Arrow.id Y) unit
  · exact mapIndex_trajectory (Arrow.id X) (Arrow.id Y) unit
  · exact map_trajectory (Arrow.id X) (Arrow.id Y) unit

section Composition

variable {K L : Model B} {h : Arrow K L} (nextSource : Arrow U K) (nextTarget : Arrow V L)
  (nextSquare : g.thenMap nextTarget = nextSource.thenMap h)
  (outer : f.thenMap (target.thenMap nextTarget) = (source.thenMap nextSource).thenMap h)

/-- Composition of native path squares is strict under the same
    actual index and total path observations. -/
theorem map_comp : (map source target square).thenMap (map nextSource nextTarget nextSquare) =
    map (source.thenMap nextSource) (target.thenMap nextTarget) outer := by
  apply arrow_ext h
  · apply Arrow.ext <;> apply FamilyMap.equal_of_value_eq <;> intro d point
    · exact (congrArg (fun arrow => arrow.index.value.apply ((map source target square).index.value.apply point))
        (map_left nextSource nextTarget nextSquare)).trans
        ((congrArg (fun arrow => nextSource.index.value.apply (arrow.index.value.apply point)) (map_left source target square)).trans
          (congrArg (fun arrow => arrow.index.value.apply point) (map_left (source.thenMap nextSource) (target.thenMap nextTarget) outer)).symm)
    · exact (congrArg (fun arrow => arrow.total.value.apply ((map source target square).total.value.apply point))
        (map_left nextSource nextTarget nextSquare)).trans
        ((congrArg (fun arrow => nextSource.total.value.apply (arrow.total.value.apply point)) (map_left source target square)).trans
          (congrArg (fun arrow => arrow.total.value.apply point) (map_left (source.thenMap nextSource) (target.thenMap nextTarget) outer)).symm)
  · apply Map.equal_of_apply_eq
    intro d point
    exact (congrArg (fun probe => probe.apply ((map source target square).index.value.apply point))
      (mapIndex_trajectory nextSource nextTarget nextSquare)).trans
      ((congrArg (fun map => nextTarget.index.value.apply (map.apply point)) (mapIndex_trajectory source target square)).trans
        (congrArg (fun map => map.apply point) (mapIndex_trajectory (source.thenMap nextSource) (target.thenMap nextTarget) outer)).symm)
  · apply Map.equal_of_apply_eq
    intro d point
    exact (congrArg (fun probe => probe.apply ((map source target square).total.value.apply point))
      (map_trajectory nextSource nextTarget nextSquare)).trans
      ((congrArg (fun map => nextTarget.total.value.apply (map.apply point)) (map_trajectory source target square)).trans
        (congrArg (fun map => map.apply point) (map_trajectory (source.thenMap nextSource) (target.thenMap nextTarget) outer)).symm)

end Composition

end
end NatCubical.Glue.Sections.SignatureNativeDependentPathSquares
