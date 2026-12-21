import CubicalSignatureNativeMovingIndexClockTable

namespace NatCubical.Glue.Sections.SignatureNativeSplitLabelClock

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixPaths (Name)
open SignatureNativeDependentSortDisplays (ofDisplay sigmaIso)
open SignatureNativePrefixDisplayPresentation (native)
open SignatureNativeNonSingletonEndpointUniformExample (labels)
open SignatureNativeBooleanPathBodyGraph (tablePaths)
open SignatureNativePiClockComparison (evaluate evaluate_pre clocked lowerDrop lowerDropLift argumentClock)
open SignatureNativePiClockReindex (originalClock)
open SignatureNativeCodeLinePullbacks (Cylinder)
open SignatureNativeCodeLineGeometry (cylinderMap)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open CubicalMaps (Iso)
open BrownMappingPaths (paths endpoint applyPaths)
open BrownDenominators (UniformFillers)
open DependentProduct (matchingArgument)

noncomputable section
set_option maxHeartbeats 1800000

variable {B : Context.{0}} (I : Fibrant.{1,0} B)

abbrev source := ofDisplay I (tablePaths I.family.total)
abbrev target := SignatureNativeMovingIndexClockTable.model I
abbrev base := Prefix.native B
abbrev targetId := SignatureNativeMovingIndexClockTable.identity I
abbrev targetPath := SignatureNativeMovingIndexClockTable.path I
abbrev Source := (source I).total.family.total
abbrev Target := (target I).total.family.total

/-- The actual strict map forgets one source table of Boolean tags while
    keeping the full varying index and the retained member table. -/
def rawForget : Map (Source I) (Target I) where
  apply point := ⟨point.1, ⟨point.2.1, fun vertex => (point.2.2 vertex).1⟩⟩
  natural _ _ := rfl

def forget : SignatureNativeDependentSorts.Arrow (source I) (target I) where
  index := (targetId I).index
  total := ⟨rawForget I, fun _ => rfl⟩
  commutes := FamilyMap.equal_of_value_eq fun _ => rfl

abbrev sourcePath := (base (B := B)).paths (forget I)
abbrev SourcePath := (sourcePath I).apex.total.family.total
abbrev TargetPath := (targetPath I).apex.total.family.total

private abbrev lhs := (sourcePath I).left.total.value
private abbrev rhs := (targetPath I).left.total.value

private def eraseName :
    Name ((base (B := B)).carrier.map (targetId I)) ((base (B := B)).carrier.map (targetPath I).left)
      (targetPath I).indexLine (SourcePath I) where
  value := (lhs I).thenMap (rawForget I)
  line := (sourcePath I).totalLine
  index := (sourcePath I).apex.projection.value
  over := Map.equal_of_apply_eq fun point => ((sourcePath I).left.commutes_at point).symm
  starts := (sourcePath I).total_lower
  projects := (sourcePath I).projects

/-- The image in the actual native identity path changes only the lower
    cap. Its original index and the complete target trajectory are kept. -/
def erase : Map (SourcePath I) (TargetPath I) := (targetPath I).read (eraseName I)

theorem erase_index :
    (erase I).thenMap (targetPath I).apex.projection.value = (sourcePath I).apex.projection.value :=
  (targetPath I).read_index (eraseName I)

theorem erase_cap :
    (erase I).thenMap (rhs I) = (lhs I).thenMap (rawForget I) := (targetPath I).read_left (eraseName I)

theorem erase_trajectory :
    (erase I).thenMap (targetPath I).totalLine = (sourcePath I).totalLine :=
  (targetPath I).read_line (eraseName I)

private abbrev Hidden := labels (TargetPath I)

private abbrev sourceChart := sigmaIso I (tablePaths I.family.total)
private abbrev oldLabel := (Hidden I).family.projection.thenMap (rhs I)

private def capChart : Map (Hidden I).family.total (tablePaths I.family.total).family.total where
  apply point :=
    let original := (oldLabel I).apply point
    ⟨(target I).projection.value.apply original, fun vertex => (original.2.2 vertex, point.2 vertex)⟩
  natural point sub :=
    Sigma.ext (((oldLabel I).thenMap (target I).projection.value).natural point sub)
      (heq_of_eq (funext fun vertex =>
        congrArg (fun member : (Target I).At _ => (member.2.2 vertex, point.2 (VertexLabelKernel.pre sub vertex)))
          ((oldLabel I).natural point sub)))

private abbrev originalCap := (capChart I).thenMap (sourceChart I).forward

private theorem originalCap_forget :
    (originalCap I).thenMap (rawForget I) = (Hidden I).family.projection.thenMap (rhs I) :=
  Map.equal_of_apply_eq fun _ => rfl

private def rebuildName :
    Name ((base (B := B)).carrier.map (forget I)) ((base (B := B)).carrier.map (sourcePath I).left)
      (sourcePath I).indexLine (Hidden I).family.total where
  value := originalCap I
  line := (Hidden I).family.projection.thenMap (targetPath I).totalLine
  index := (Hidden I).family.projection.thenMap (targetPath I).apex.projection.value
  over := Map.equal_of_apply_eq fun point => ((targetPath I).left.commutes_at point.1).symm
  starts := (congrArg (Hidden I).family.projection.thenMap (targetPath I).total_lower).trans (originalCap_forget I).symm
  projects := congrArg (Hidden I).family.projection.thenMap (targetPath I).projects

private def rebuild : Map (Hidden I).family.total (SourcePath I) := (sourcePath I).read (rebuildName I)

private theorem rebuild_index :
    (rebuild I).thenMap (sourcePath I).apex.projection.value =
      (Hidden I).family.projection.thenMap (targetPath I).apex.projection.value :=
  (sourcePath I).read_index (rebuildName I)

private theorem rebuild_cap : (rebuild I).thenMap (lhs I) = originalCap I :=
  (sourcePath I).read_left (rebuildName I)

private theorem rebuild_trajectory :
    (rebuild I).thenMap (sourcePath I).totalLine = (Hidden I).family.projection.thenMap (targetPath I).totalLine :=
  (sourcePath I).read_line (rebuildName I)

private def splitPath : Map (SourcePath I) (Hidden I).family.total where
  apply point := ⟨(erase I).apply point, fun vertex => ((lhs I).apply point).2.2 vertex |>.2⟩
  natural point sub := Sigma.ext ((erase I).natural point sub) (heq_of_eq (funext fun vertex =>
    congrArg (fun member : (Source I).At _ => (member.2.2 vertex).2) ((lhs I).natural point sub)))

private theorem rebuild_erase :
    (rebuild I).thenMap (erase I) = (Hidden I).family.projection := by
  apply (targetPath I).ext
  · exact (congrArg (rebuild I).thenMap (erase_index I)).trans (rebuild_index I)
  · exact (congrArg (rebuild I).thenMap (erase_cap I)).trans
      ((congrArg (fun map => map.thenMap (rawForget I)) (rebuild_cap I)).trans (originalCap_forget I))
  · exact (congrArg (rebuild I).thenMap (erase_trajectory I)).trans (rebuild_trajectory I)

private theorem split_rebuild {d : Nat} (point : (Hidden I).family.total.At d) :
    (splitPath I).apply ((rebuild I).apply point) = point :=
  Sigma.ext (congrArg (fun map => map.apply point) (rebuild_erase I))
    (heq_of_eq (funext fun vertex => congrArg (fun value : (Source I).At d => (value.2.2 vertex).2)
      (congrArg (fun map => map.apply point) (rebuild_cap I))))

private theorem originalCap_split :
    (splitPath I).thenMap (originalCap I) = lhs I := by
  apply Map.equal_of_apply_eq
  intro d point
  have same := congrArg (fun map => map.apply point) (erase_cap I)
  have reads : (rhs I).apply ((splitPath I).apply point).1 = (rawForget I).apply ((lhs I).apply point) := same
  have cap : (capChart I).apply ((splitPath I).apply point) =
      (sourceChart I).backward.apply ((lhs I).apply point) :=
    Sigma.ext (congrArg (target I).projection.value.apply reads)
      (heq_of_eq (funext fun vertex =>
        congrArg (fun item : (Target I).At d => (item.2.2 vertex, (((lhs I).apply point).2.2 vertex).2)) reads))
  exact (congrArg (sourceChart I).forward.apply cap).trans
    ((sourceChart I).forward_backward ((lhs I).apply point))

private theorem rebuild_split : (splitPath I).thenMap (rebuild I) = Map.identityMap (SourcePath I) := by
  apply (sourcePath I).ext
  · exact (congrArg (splitPath I).thenMap (rebuild_index I)).trans (erase_index I)
  · exact (congrArg (splitPath I).thenMap (rebuild_cap I)).trans (originalCap_split I)
  · exact (congrArg (splitPath I).thenMap (rebuild_trajectory I)).trans (erase_trajectory I)

/-- Exact native factorization of the source path as a target identity
    path together with its independent hidden cap table. -/
def pathChart : Iso (SourcePath I) (Hidden I).family.total :=
  ⟨splitPath I, rebuild I, fun point => congrArg (fun map => map.apply point) (rebuild_split I), split_rebuild I⟩

theorem pathChart_reads : (pathChart I).forward.thenMap (Hidden I).family.projection = erase I := rfl

/-- Each actual original index has separate Boolean-tagged caps with the
    same target value. -/
def capAt (index : I.family.total.At 0) (tag : Bool) : (Source I).At 0 :=
  (sourceChart I).forward.apply ⟨index, fun _ => (false, tag)⟩

theorem forget_caps (index : I.family.total.At 0) :
    (rawForget I).apply (capAt I index false) = (rawForget I).apply (capAt I index true) := rfl

theorem caps_distinct (index : I.family.total.At 0) : capAt I index false ≠ capAt I index true :=
  fun same => Bool.noConfusion (congrArg (fun point : (Source I).At 0 => (point.2.2 Fin.elim0).2) same)

theorem forget_not_injective (index : I.family.total.At 0) :
    ¬ Function.Injective (@(rawForget I).apply 0) :=
  fun inject => caps_distinct I index (inject (forget_caps I index))

end
end NatCubical.Glue.Sections.SignatureNativeSplitLabelClock
