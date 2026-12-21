import CubicalSignatureNativeDependentMappingPaths

namespace NatCubical.Glue.Sections.SignatureNativeDependentPathNames

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeDependentSorts (Model Arrow)
open SignatureNativeDependentSortDisplays (pack unpack unpack_pack pack_unpack)
open SignatureNativeDependentMappingPaths
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths
  (paths endpoint constant applyPaths)

universe u v w

noncomputable section

variable {B : Context.{u}} {X Y : Model B} (f : Arrow X Y)

section Name

variable {S : Presheaf.{v}} (a : Map S (index f).family.total) (x : Map S X.total.family.total)
  (gamma : Map S (paths Y.total.family.total))
  (atIndex : x.thenMap X.projection.value = a.thenMap (leftIndex f).value)
  (lower : gamma.thenMap (endpoint Y.total.family.total false) = x.thenMap f.total.value)
  (atLine : gamma.thenMap (applyPaths Y.projection.value) = a.thenMap (indexTrajectory f))

private def sitePair : Map S (siteMatching f) where
  apply point := ⟨(x.apply point, a.apply point), (congrArg (fun map => map.apply point) atIndex).symm⟩
  natural point sub := Subtype.ext (Prod.ext (x.natural point sub) (a.natural point sub))

private def site : Map S (Site f) := (sitePair f a x atIndex).thenMap (sourceMatchingIso f).backward

private theorem site_index {d : Nat} (point : S.At d) :
    (siteIndex f).apply ((site f a x atIndex).apply point) = a.apply point :=
  congrArg (fun pair => pair.val.2) ((sourceMatchingIso f).forward_backward ((sitePair f a x atIndex).apply point))

private theorem site_left {d : Nat} (point : S.At d) :
    (siteValue f).apply ((site f a x atIndex).apply point) = x.apply point :=
  congrArg (fun pair => pair.val.1) ((sourceMatchingIso f).forward_backward ((sitePair f a x atIndex).apply point))

private abbrev packedLine := gamma.thenMap (applyPaths (pack Y))

include lower in
private theorem packedLine_lower {d : Nat} (point : S.At d) :
    (endpoint (targetFamily (Y := Y)).family.total false).apply ((packedLine gamma).apply point) =
      ((line f).endInclude (targetFamily (Y := Y)) false).value.apply ((cap f).apply ((site f a x atIndex).apply point)) :=
  ((pack Y).natural (gamma.apply point) (CubeSub.close false)).trans
    ((congrArg (pack Y).apply (congrArg (fun map : Map S Y.total.family.total => map.apply point) lower)).trans
      ((congrArg (f.total.value.thenMap (pack Y)).apply (site_left f a x atIndex point)).symm.trans
        (cap_read f ((site f a x atIndex).apply point)).symm))

include atLine in
private theorem packedLine_index {d : Nat} (point : S.At d) :
    ((packedLine gamma).apply point).1 = (line f).line ((site f a x atIndex).apply point) :=
  (congrArg (fun map => map.apply point) atLine).trans
    (congrArg (indexTrajectory f).apply (site_index f a x atIndex point)).symm

private abbrev Lower := SignatureNativeMovingLowerPaths.lowerLiteral (line f) (targetFamily (Y := Y)) (cap f) (cap_at f)

private def lowerPair : Map S (Lower f) where
  apply point := ⟨((site f a x atIndex).apply point, (packedLine gamma).apply point),
    Subtype.ext (Prod.ext (packedLine_lower f a x gamma atIndex lower point)
      (packedLine_index f a x gamma atIndex atLine point))⟩
  natural point sub := Subtype.ext (Prod.ext ((site f a x atIndex).natural point sub)
    ((packedLine gamma).natural point sub))

private abbrev lowerNamed : Map S (PathTotal f) :=
  (lowerPair f a x gamma atIndex lower atLine).thenMap
    (SignatureNativeMovingLowerPaths.lowerUnpack (line f) (targetFamily (Y := Y)) (cap f) (cap_at f))

private theorem lowerNamed_site {d : Nat} (point : S.At d) :
    ((lowerNamed f a x gamma atIndex lower atLine).apply point).1 = (site f a x atIndex).apply point :=
  congrArg (fun pair => pair.val.1)
    (SignatureNativeMovingLowerPaths.lowerPack_unpack (line f) (targetFamily (Y := Y)) (cap f) (cap_at f)
      ((lowerPair f a x gamma atIndex lower atLine).apply point))

private theorem lowerNamed_trajectory {d : Nat} (point : S.At d) :
    (SignatureNativeMovingLowerPaths.trajectory (line f) (targetFamily (Y := Y)) (cap f)).apply
      ((lowerNamed f a x gamma atIndex lower atLine).apply point) = (packedLine gamma).apply point :=
  congrArg (fun pair => pair.val.2)
    (SignatureNativeMovingLowerPaths.lowerPack_unpack (line f) (targetFamily (Y := Y)) (cap f) (cap_at f)
      ((lowerPair f a x gamma atIndex lower atLine).apply point))

/-- Name the actual small mapping path at arbitrary generalized probes,
    retaining the original index path, lower source value and target trajectory. -/
def name : Map S (model f).total.family.total :=
  (lowerNamed f a x gamma atIndex lower atLine).thenMap (apexIso f).backward

theorem name_index : (name f a x gamma atIndex lower atLine).thenMap (model f).projection.value = a :=
  Map.equal_of_apply_eq fun point =>
    (congrArg (siteIndex f).apply (lowerNamed_site f a x gamma atIndex lower atLine point)).trans
      (site_index f a x atIndex point)

theorem name_left : (name f a x gamma atIndex lower atLine).thenMap (left f).total.value = x :=
  Map.equal_of_apply_eq fun point =>
    (congrArg (siteValue f).apply (lowerNamed_site f a x gamma atIndex lower atLine point)).trans
      (site_left f a x atIndex point)

theorem name_trajectory : (name f a x gamma atIndex lower atLine).thenMap (totalTrajectory f) = gamma :=
  Map.equal_of_apply_eq fun point =>
    (congrArg (unpack Y).apply (lowerNamed_trajectory f a x gamma atIndex lower atLine point)).trans
      (unpack_pack Y (gamma.apply point))

theorem name_right :
    (name f a x gamma atIndex lower atLine).thenMap (right f).total.value =
      gamma.thenMap (endpoint Y.total.family.total true) :=
  Map.equal_of_apply_eq fun point =>
    (congrArg (fun map => map.apply ((name f a x gamma atIndex lower atLine).apply point)) (trajectory_upper f)).symm.trans
      (congrArg (endpoint Y.total.family.total true).apply
        (congrArg (fun map => map.apply point) (name_trajectory f a x gamma atIndex lower atLine)))

end Name

theorem ext_at {d : Nat} {first next : (model f).total.family.total.At d}
    (atIndex : (model f).projection.value.apply first = (model f).projection.value.apply next)
    (atLeft : (left f).total.value.apply first = (left f).total.value.apply next)
    (atLine : (totalTrajectory f).apply first = (totalTrajectory f).apply next) : first = next := by
  let one := (apexIso f).forward.apply first
  let two := (apexIso f).forward.apply next
  let original := SignatureNativeMovingLowerPaths.trajectory (line f) (targetFamily (Y := Y)) (cap f)
  have source : one.1 = two.1 :=
    ((sourceMatchingIso f).backward_forward one.1).symm.trans
      ((congrArg (sourceMatchingIso f).backward.apply (Subtype.ext (Prod.ext atLeft atIndex))).trans
        ((sourceMatchingIso f).backward_forward two.1))
  have whole : original.apply one = original.apply two :=
    (pack_unpack Y (original.apply one)).symm.trans
      ((congrArg (pack Y).apply atLine).trans (pack_unpack Y (original.apply two)))
  have names : one = two :=
    SignatureNativeMovingLowerPaths.ext (line f) (targetFamily (Y := Y)) (cap f) source whole
  exact ((apexIso f).backward_forward first).symm.trans
    ((congrArg (apexIso f).backward.apply names).trans ((apexIso f).backward_forward next))

/-- All three literal reads jointly determine a natural name. -/
theorem ext {S : Presheaf.{v}} {first next : Map S (model f).total.family.total}
    (atIndex : first.thenMap (model f).projection.value = next.thenMap (model f).projection.value)
    (atLeft : first.thenMap (left f).total.value = next.thenMap (left f).total.value)
    (atLine : first.thenMap (totalTrajectory f) = next.thenMap (totalTrajectory f)) : first = next :=
  Map.equal_of_apply_eq fun point => ext_at f
    (congrArg (fun map => map.apply point) atIndex)
    (congrArg (fun map => map.apply point) atLeft)
    (congrArg (fun map => map.apply point) atLine)

section Read

variable {S : Presheaf.{v}} (map : Map S (model f).total.family.total)

theorem reads_fit_index :
    (map.thenMap (left f).total.value).thenMap X.projection.value =
      (map.thenMap (model f).projection.value).thenMap (leftIndex f).value :=
  Map.equal_of_apply_eq fun point => ((left f).commutes_at (map.apply point)).symm

theorem reads_fit_lower :
    (map.thenMap (totalTrajectory f)).thenMap (endpoint Y.total.family.total false) =
      (map.thenMap (left f).total.value).thenMap f.total.value :=
  Map.equal_of_apply_eq fun point => congrArg (fun move => move.apply (map.apply point)) (trajectory_lower f)

theorem reads_fit_trajectory :
    (map.thenMap (totalTrajectory f)).thenMap (applyPaths Y.projection.value) =
      (map.thenMap (model f).projection.value).thenMap (indexTrajectory f) :=
  Map.equal_of_apply_eq fun point => trajectory_index f (map.apply point)

theorem name_read :
    name f (map.thenMap (model f).projection.value) (map.thenMap (left f).total.value)
      (map.thenMap (totalTrajectory f)) (reads_fit_index f map) (reads_fit_lower f map) (reads_fit_trajectory f map) = map :=
  ext f (name_index f _ _ _ _ _ _) (name_left f _ _ _ _ _ _) (name_trajectory f _ _ _ _ _ _)

end Read

section Precomposition

variable {R : Presheaf.{w}} {S : Presheaf.{v}} (change : Map R S)
  (a : Map S (index f).family.total) (x : Map S X.total.family.total)
  (gamma : Map S (paths Y.total.family.total))
  (atIndex : x.thenMap X.projection.value = a.thenMap (leftIndex f).value)
  (lower : gamma.thenMap (endpoint Y.total.family.total false) = x.thenMap f.total.value)
  (atLine : gamma.thenMap (applyPaths Y.projection.value) = a.thenMap (indexTrajectory f))

/-- Naming commutes with every actual substitution of the probe presheaf. -/
theorem name_precompose :
    change.thenMap (name f a x gamma atIndex lower atLine) =
      name f (change.thenMap a) (change.thenMap x) (change.thenMap gamma)
        (congrArg change.thenMap atIndex) (congrArg change.thenMap lower) (congrArg change.thenMap atLine) := by
  apply ext f
  · exact (congrArg change.thenMap (name_index f a x gamma atIndex lower atLine)).trans (name_index f _ _ _ _ _ _).symm
  · exact (congrArg change.thenMap (name_left f a x gamma atIndex lower atLine)).trans (name_left f _ _ _ _ _ _).symm
  · exact (congrArg change.thenMap (name_trajectory f a x gamma atIndex lower atLine)).trans (name_trajectory f _ _ _ _ _ _).symm

end Precomposition

section Graph

abbrev graphIndexName : Map X.total.family.total (index f).family.total :=
  X.projection.value.thenMap (indexGraph f).value

abbrev graphTrajectoryName : Map X.total.family.total (paths Y.total.family.total) :=
  f.total.value.thenMap (constant Y.total.family.total)

theorem graph_index_fit :
    (Map.identityMap X.total.family.total).thenMap X.projection.value =
      (graphIndexName f).thenMap (leftIndex f).value :=
  Map.equal_of_apply_eq fun point =>
    (congrArg (fun arrow => arrow.value.apply (X.projection.value.apply point)) (indexGraph_left f)).symm

theorem graph_lower_fit :
    (graphTrajectoryName f).thenMap (endpoint Y.total.family.total false) =
      (Map.identityMap X.total.family.total).thenMap f.total.value :=
  Map.equal_of_apply_eq fun point => restrict_weaken_close Y.total.family.total (f.total.value.apply point) false

theorem graph_line_fit :
    (graphTrajectoryName f).thenMap (applyPaths Y.projection.value) =
      (graphIndexName f).thenMap (indexTrajectory f) :=
  Map.equal_of_apply_eq fun point =>
    ((Y.projection.value.natural (f.total.value.apply point) CubeSub.weaken).symm.trans
      (congrArg (fun value => Y.index.family.total.restrict value CubeSub.weaken) (f.commutes_at point).symm)).trans
      (indexGraph_trajectory f (X.projection.value.apply point)).symm

/-- At the constant target trajectory and the original source, the general
    name is the exact existing strict graph. -/
theorem name_graph :
    name f (graphIndexName f) (Map.identityMap X.total.family.total) (graphTrajectoryName f)
      (graph_index_fit f) (graph_lower_fit f) (graph_line_fit f) = (graph f).total.value := by
  apply ext f
  · exact (name_index f _ _ _ _ _ _).trans (Map.equal_of_apply_eq fun point => (graph f).commutes_at point)
  · exact (name_left f _ _ _ _ _ _).trans
      (Map.equal_of_apply_eq fun point => (congrArg (fun arrow => arrow.total.value.apply point) (graph_left f)).symm)
  · exact (name_trajectory f _ _ _ _ _ _).trans
      (Map.equal_of_apply_eq fun point => (trajectory_graph f point).symm)

end Graph

end
end NatCubical.Glue.Sections.SignatureNativeDependentPathNames
