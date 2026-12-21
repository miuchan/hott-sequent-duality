import CubicalSignatureNativeDependentPathSquares

namespace NatCubical.Glue.Sections.SignatureNativeDependentPathReversal

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeDependentSorts (Model Arrow Marked category)
open SignatureNativeDependentMappingPaths (model index leftIndex rightIndex indexTrajectory indexTrajectory_lower indexTrajectory_upper
  left right left_marked graph graph_left graph_right indexGraph_trajectory
  totalTrajectory trajectory_lower trajectory_upper trajectory_index trajectory_graph)
open SignatureNativeUniverseMappingPaths (trajectory readTriples)
open SignatureNativeDependentPathNames (name name_index name_left name_right name_trajectory)
open SignatureNativePointedMappingPaths (factor factor_first factor_last factor_over factor_trajectory)
open SignatureNativeDependentPathSquares (arrow_ext map map_left map_right mapIndex_trajectory map_trajectory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths
  (paths endpoint applyPaths)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Inverse)

universe u

noncomputable section

variable {B : Context.{u}} (X : Model B)

private abbrev idX := Arrow.id X
private abbrev Q := model (idX X)

def flip (E : Context.{u}) : Map (paths E) (paths E) where
  apply {d} point := E.restrict point (reverseLineSub d)
  natural point sub := restrict_reverseLine_lift E point sub

private def wholeIndex : RelativeMapHomotopy (Q X).index.family.projection X.index.family.projection where
  line point := (indexTrajectory (idX X)).apply point
  lineAt point := ((trajectory (idX X).index).lineAt ((readTriples (idX X).index).value.apply point)).trans
    (congrArg (B.restrict · CubeSub.weaken) ((readTriples (idX X).index).over point))
  natural := (indexTrajectory (idX X)).natural

private abbrev base := (Q X).index.family.projection
private abbrev start := (rightIndex (idX X)).value
private abbrev indexFlip := (wholeIndex X).reverse

private theorem index_fits : (start X).thenMap X.index.family.projection = base X :=
  Map.equal_of_apply_eq (rightIndex (idX X)).over

private theorem index_lower : ((indexFlip X).atEnd false).value = (start X).thenMap (idX X).index.value :=
  Map.equal_of_apply_eq fun point => ((wholeIndex X).reverse_end point false).trans
    (congrArg (fun map => map.apply point) (indexTrajectory_upper (idX X)))

private def reverseIndex : SignatureNativeUniverseRoofs.Arrow (Q X).index (Q X).index :=
  ⟨factor (idX X).index (base X) (start X) (index_fits X) (indexFlip X) (index_lower X),
    fun point => congrArg (fun map => map.apply point)
      (factor_over (idX X).index (base X) (start X) (index_fits X) (indexFlip X) (index_lower X))⟩

private theorem reverseIndex_left : (reverseIndex X).thenFamily (leftIndex (idX X)) = rightIndex (idX X) :=
  FamilyMap.equal_of_value_eq fun point => congrArg (fun map => map.apply point)
    (factor_first (idX X).index (base X) (start X) (index_fits X) (indexFlip X) (index_lower X))

private theorem reverseIndex_right : (reverseIndex X).thenFamily (rightIndex (idX X)) = leftIndex (idX X) :=
  FamilyMap.equal_of_value_eq fun point => (congrArg (fun map => map.apply point)
    (factor_last (idX X).index (base X) (start X) (index_fits X) (indexFlip X) (index_lower X))).trans
    (((wholeIndex X).reverse_end point true).trans
      (congrArg (fun map => map.apply point) (indexTrajectory_lower (idX X))))

private theorem reverseIndex_trajectory : (reverseIndex X).value.thenMap (indexTrajectory (idX X)) =
    (indexTrajectory (idX X)).thenMap (flip X.index.family.total) :=
  Map.equal_of_apply_eq (factor_trajectory (idX X).index (base X) (start X) (index_fits X) (indexFlip X) (index_lower X))

private abbrev namedIndex := (Q X).projection.value.thenMap (reverseIndex X).value
private abbrev namedStart := (right (idX X)).total.value
private abbrev namedLine := (totalTrajectory (idX X)).thenMap (flip X.total.family.total)

private theorem total_fits : (namedStart X).thenMap X.projection.value = (namedIndex X).thenMap (leftIndex (idX X)).value :=
  Map.equal_of_apply_eq fun point => ((right (idX X)).commutes_at point).symm.trans
    (congrArg (fun map => map.value.apply ((Q X).projection.value.apply point)) (reverseIndex_left X)).symm

private theorem total_lower : (namedLine X).thenMap (endpoint X.total.family.total false) =
    (namedStart X).thenMap (idX X).total.value :=
  Map.equal_of_apply_eq fun point => (restrict_reverseLine_close X.total.family.total ((totalTrajectory (idX X)).apply point) false).trans
    (congrArg (fun map => map.apply point) (trajectory_upper (idX X)))

private theorem total_line : (namedLine X).thenMap (applyPaths X.projection.value) = (namedIndex X).thenMap (indexTrajectory (idX X)) :=
  Map.equal_of_apply_eq fun {d} point => (X.projection.value.natural ((totalTrajectory (idX X)).apply point) (reverseLineSub d)).symm.trans
    ((congrArg (X.index.family.total.restrict · (reverseLineSub d)) (trajectory_index (idX X) point)).trans
      (congrArg (fun map => map.apply ((Q X).projection.value.apply point)) (reverseIndex_trajectory X)).symm)

private def reverseName : Map (Q X).total.family.total (Q X).total.family.total :=
  name (idX X) (namedIndex X) (namedStart X) (namedLine X) (total_fits X) (total_lower X) (total_line X)

private theorem named_left : (reverseName X).thenMap (left (idX X)).total.value = namedStart X :=
  name_left (idX X) (namedIndex X) (namedStart X) (namedLine X) (total_fits X) (total_lower X) (total_line X)

/-- Reverse the target coordinate of the original native path, using
    its actual upper endpoint as the new cap. -/
def reverse : Arrow (Q X) (Q X) where
  index := reverseIndex X
  total := ⟨reverseName X, fun point => ((left (idX X)).total.over ((reverseName X).apply point)).symm.trans
    ((congrArg (fun map => X.total.family.projection.apply (map.apply point)) (named_left X)).trans
      ((right (idX X)).total.over point))⟩
  commutes := FamilyMap.equal_of_value_eq fun point => (congrArg (fun map => map.apply point)
    (name_index (idX X) (namedIndex X) (namedStart X) (namedLine X) (total_fits X) (total_lower X) (total_line X))).symm

theorem reverse_left : (reverse X).thenMap (left (idX X)) = right (idX X) :=
  Arrow.ext (reverseIndex_left X) (FamilyMap.equal_of_value_eq fun point => congrArg (fun map => map.apply point) (named_left X))

theorem reverse_right : (reverse X).thenMap (right (idX X)) = left (idX X) :=
  Arrow.ext (reverseIndex_right X) (FamilyMap.equal_of_value_eq fun point =>
    (congrArg (fun map => map.apply point) (name_right (idX X) (namedIndex X) (namedStart X) (namedLine X)
      (total_fits X) (total_lower X) (total_line X))).trans
      ((restrict_reverseLine_close X.total.family.total ((totalTrajectory (idX X)).apply point) true).trans
        (congrArg (fun map => map.apply point) (trajectory_lower (idX X)))))

theorem reverse_indexTrajectory : (reverse X).index.value.thenMap (indexTrajectory (idX X)) =
    (indexTrajectory (idX X)).thenMap (flip X.index.family.total) := reverseIndex_trajectory X

theorem reverse_totalTrajectory : (reverse X).total.value.thenMap (totalTrajectory (idX X)) =
    (totalTrajectory (idX X)).thenMap (flip X.total.family.total) :=
  name_trajectory (idX X) (namedIndex X) (namedStart X) (namedLine X) (total_fits X) (total_lower X) (total_line X)

theorem reverse_graph : (graph (idX X)).thenMap (reverse X) = graph (idX X) := by
  apply arrow_ext (idX X)
  · apply Arrow.ext <;> apply FamilyMap.equal_of_value_eq <;> intro d point
    · exact (congrArg (fun arrow => arrow.index.value.apply ((graph (idX X)).index.value.apply point)) (reverse_left X)).trans
        ((congrArg (fun arrow => arrow.index.value.apply point) (graph_right (idX X))).trans
          (congrArg (fun arrow => arrow.index.value.apply point) (graph_left (idX X))).symm)
    · exact (congrArg (fun arrow => arrow.total.value.apply ((graph (idX X)).total.value.apply point)) (reverse_left X)).trans
        ((congrArg (fun arrow => arrow.total.value.apply point) (graph_right (idX X))).trans
          (congrArg (fun arrow => arrow.total.value.apply point) (graph_left (idX X))).symm)
  · apply Map.equal_of_apply_eq
    intro d point
    exact (congrArg (fun map => map.apply ((graph (idX X)).index.value.apply point)) (reverse_indexTrajectory X)).trans
      ((congrArg (flip X.index.family.total).apply (indexGraph_trajectory (idX X) point)).trans
        (((X.index.family.total.compose point CubeSub.weaken (reverseLineSub d)).trans
          (congrArg (X.index.family.total.restrict point) (reverseLine_weaken d))).trans
            (indexGraph_trajectory (idX X) point).symm))
  · apply Map.equal_of_apply_eq
    intro d point
    exact (congrArg (fun map => map.apply ((graph (idX X)).total.value.apply point)) (reverse_totalTrajectory X)).trans
      ((congrArg (flip X.total.family.total).apply (trajectory_graph (idX X) point)).trans
        (((X.total.family.total.compose point CubeSub.weaken (reverseLineSub d)).trans
          (congrArg (X.total.family.total.restrict point) (reverseLine_weaken d))).trans
            (trajectory_graph (idX X) point).symm))

section Naturality

variable {Y : Model B} (f : Arrow X Y) (square : (idX X).thenMap f = f.thenMap (idX Y))

/-- Reversal commutes strictly with the actual path square of a native
    arrow between identity diagrams. -/
theorem reverse_natural : (reverse X).thenMap (map f f square) = (map f f square).thenMap (reverse Y) := by
  apply arrow_ext (idX Y)
  · apply Arrow.ext <;> apply FamilyMap.equal_of_value_eq <;> intro d point
    · exact (congrArg (fun arrow => arrow.index.value.apply ((reverse X).index.value.apply point)) (map_left f f square)).trans
        ((congrArg (fun arrow => f.index.value.apply (arrow.index.value.apply point)) (reverse_left X)).trans
          ((congrArg (fun arrow => arrow.index.value.apply point) (map_right f f square)).symm.trans
            (congrArg (fun arrow => arrow.index.value.apply ((map f f square).index.value.apply point)) (reverse_left Y)).symm))
    · exact (congrArg (fun arrow => arrow.total.value.apply ((reverse X).total.value.apply point)) (map_left f f square)).trans
        ((congrArg (fun arrow => f.total.value.apply (arrow.total.value.apply point)) (reverse_left X)).trans
          ((congrArg (fun arrow => arrow.total.value.apply point) (map_right f f square)).symm.trans
            (congrArg (fun arrow => arrow.total.value.apply ((map f f square).total.value.apply point)) (reverse_left Y)).symm))
  · apply Map.equal_of_apply_eq
    intro d point
    exact (congrArg (fun probe => probe.apply ((reverse X).index.value.apply point)) (mapIndex_trajectory f f square)).trans
      ((congrArg (fun probe => f.index.value.apply (probe.apply point)) (reverse_indexTrajectory X)).trans
        ((f.index.value.natural ((indexTrajectory (idX X)).apply point) (reverseLineSub d)).symm.trans
          ((congrArg (fun probe : Map (Q X).index.family.total (paths Y.index.family.total) =>
            (flip Y.index.family.total).apply (probe.apply point)) (mapIndex_trajectory f f square)).symm.trans
            (congrArg (fun probe => probe.apply ((map f f square).index.value.apply point)) (reverse_indexTrajectory Y)).symm)))
  · apply Map.equal_of_apply_eq
    intro d point
    exact (congrArg (fun probe => probe.apply ((reverse X).total.value.apply point)) (map_trajectory f f square)).trans
      ((congrArg (fun probe => f.total.value.apply (probe.apply point)) (reverse_totalTrajectory X)).trans
        ((f.total.value.natural ((totalTrajectory (idX X)).apply point) (reverseLineSub d)).symm.trans
          ((congrArg (fun probe : Map (Q X).total.family.total (paths Y.total.family.total) =>
            (flip Y.total.family.total).apply (probe.apply point)) (map_trajectory f f square)).symm.trans
            (congrArg (fun probe => probe.apply ((map f f square).total.value.apply point)) (reverse_totalTrajectory Y)).symm)))

end Naturality

theorem reverse_involutive : (reverse X).thenMap (reverse X) = Arrow.id (Q X) := by
  apply arrow_ext (idX X)
  · apply Arrow.ext <;> apply FamilyMap.equal_of_value_eq <;> intro d point
    · exact (congrArg (fun arrow => arrow.index.value.apply ((reverse X).index.value.apply point)) (reverse_left X)).trans
        (congrArg (fun arrow => arrow.index.value.apply point) (reverse_right X))
    · exact (congrArg (fun arrow => arrow.total.value.apply ((reverse X).total.value.apply point)) (reverse_left X)).trans
        (congrArg (fun arrow => arrow.total.value.apply point) (reverse_right X))
  · apply Map.equal_of_apply_eq
    intro d point
    exact (congrArg (fun map => map.apply ((reverse X).index.value.apply point)) (reverse_indexTrajectory X)).trans
      ((congrArg (fun map : Map (Q X).index.family.total (paths X.index.family.total) =>
        (flip X.index.family.total).apply (map.apply point)) (reverse_indexTrajectory X)).trans
        (restrict_reverseLine_twice X.index.family.total ((indexTrajectory (idX X)).apply point)))
  · apply Map.equal_of_apply_eq
    intro d point
    exact (congrArg (fun map => map.apply ((reverse X).total.value.apply point)) (reverse_totalTrajectory X)).trans
      ((congrArg (fun map : Map (Q X).total.family.total (paths X.total.family.total) =>
        (flip X.total.family.total).apply (map.apply point)) (reverse_totalTrajectory X)).trans
        (restrict_reverseLine_twice X.total.family.total ((totalTrajectory (idX X)).apply point)))

def reverseInverse : Inverse (E := category B) (reverse X) :=
  ⟨reverse X, reverse_involutive X, reverse_involutive X⟩

/-- Both projections of a native identity path are original marks. -/
theorem upperMarked : Marked (right (idX X)) :=
  (reverse_left X) ▸ Marked.thenMap (reverse X) (left (idX X)) (Marked.ofInverse (reverseInverse X)) (left_marked (idX X))

end
end NatCubical.Glue.Sections.SignatureNativeDependentPathReversal
