import CubicalSignatureNativePrefixCodeLineEndpointPaths

namespace NatCubical.Glue.Sections.SignatureNativePrefixCodeLineEndpointSubstitution

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixCodeLineEndpointPaths (ExactPaths interpretedArrow readSame)
open SignatureNativePrefixUniversePaths
  (apex left right graph trajectory apex_ext graph_left trajectory_upper trajectory_graph)
open SignatureNativePrefixCodeLinePairPath (apex_reindex apex_reindex_left apex_reindex_trajectory)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open BrownMappingPaths (applyPaths endpoint constant)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {A D : Shape P} (E : Endpoint D) (site : Morphism A D)

/-- The Cartesian inclusion of the substituted endpoint into the original display. -/
abbrev includeFamily (X : C.Obj) := (E.family X).family.reindexFamilyMap (site.map X)
private abbrev atLift (X : C.Obj) := (E.family X).family.reindexLift (site.map X)

variable {X Y : C.Obj} (f : C.Hom X Y)

private theorem changeFits {d : Nat} (point : ((E.family X).reindex (site.map X)).family.total.At d) :
    (E.family Y).family.projection.apply ((E.change f).value.apply ((includeFamily E site X).value.apply point)) =
      (site.map Y).apply ((A.change f).apply point.1) :=
  ((E.change f).over ((includeFamily E site X).value.apply point)).trans
    (congrArg (fun m => m.apply point.1) (site.natural f))

def change : FamilyMap ((E.family X).reindex (site.map X)).family.projection
    ((E.family Y).reindex (site.map Y)).family.projection (A.change f) :=
  ⟨liftMap (atLift E site Y) (((E.family X).reindex (site.map X)).family.projection.thenMap (A.change f))
      ((includeFamily E site X).value.thenMap (E.change f).value) (changeFits E site f),
    fun point => (atLift E site Y).lift_parameter _ _ (changeFits E site f point)⟩

theorem change_reads : (change E site f).value.thenMap (includeFamily E site Y).value =
    (includeFamily E site X).value.thenMap (E.change f).value :=
  Map.equal_of_apply_eq fun point => (atLift E site Y).lift_value _ _ (changeFits E site f point)

/-- Evaluate an endpoint at a substituted arity. Its actual payload map is
    the Cartesian lift of the original family's payload map. -/
def reindex : Endpoint A where
  family X := (E.family X).reindex (site.map X)
  change f := change E site f
  map_id X := by
    apply Map.equal_of_apply_eq
    intro d point
    apply (atLift E site X).ext
    · exact ((change E site (C.id X)).over point).trans
        (congrArg (fun m => m.apply point.1) (A.change_id X))
    · exact (congrArg (fun m => m.apply point) (change_reads E site (C.id X))).trans
        (congrArg (fun m => m.apply ((includeFamily E site X).value.apply point)) (E.map_id X))
  map_comp {X Y Z} f g := by
    apply Map.equal_of_apply_eq
    intro d point
    let middle := (change E site f).value.apply point
    apply (atLift E site Z).ext
    · exact ((change E site (C.thenDo f g)).over point).trans
        ((congrArg (fun m => m.apply point.1) (A.change_comp f g)).trans
          (((change E site g).over middle).trans
            (congrArg (A.change g).apply ((change E site f).over point))).symm)
    · exact (congrArg (fun m => m.apply point) (change_reads E site (C.thenDo f g))).trans
        ((congrArg (fun m => m.apply ((includeFamily E site X).value.apply point)) (E.map_comp f g)).trans
          (((congrArg (fun m => m.apply middle) (change_reads E site g))).trans
            (congrArg (E.change g).value.apply (congrArg (fun m => m.apply point) (change_reads E site f)))).symm)

private theorem comparison :
    (apex (interpretedArrow E f)).family.reindex (site.map (P f).apex) =
      (apex (interpretedArrow (reindex E site) f)).family :=
  apex_reindex site f (E.family X) (E.family Y) (E.change f) (change E site f) (change_reads E site f)

private abbrev apexMap := (apex (interpretedArrow E f)).family.family.realizedMap (site.map (P f).apex)
  (congrArg Fibrant.family (comparison E site f))

private abbrev apexLift := (apex (interpretedArrow E f)).family.family.realizedLift (site.map (P f).apex)
  (congrArg Fibrant.family (comparison E site f))

private theorem apexLower : (apexMap E site f).value.thenMap (left (interpretedArrow E f)).value.value =
    (left (interpretedArrow (reindex E site) f)).value.value.thenMap (includeFamily E site X).value :=
  apex_reindex_left site f (E.family X) (E.family Y) (E.change f) (change E site f) (change_reads E site f)

private theorem apexLine : (apexMap E site f).value.thenMap (trajectory (interpretedArrow E f)) =
    (trajectory (interpretedArrow (reindex E site) f)).thenMap (applyPaths (includeFamily E site Y).value) :=
  apex_reindex_trajectory site f (E.family X) (E.family Y) (E.change f) (change E site f) (change_reads E site f)

private theorem maps_endpoint {V W : Context.{u}} (move : Map V W) :
    (applyPaths move).thenMap (endpoint W true) = (endpoint V true).thenMap move :=
  Map.equal_of_apply_eq fun point => move.natural point (BoundSides.CubeSub.close true)

private theorem maps_constant {V W : Context.{u}} (move : Map V W) :
    (constant V).thenMap (applyPaths move) = move.thenMap (constant W) :=
  Map.equal_of_apply_eq fun point => (move.natural point BoundSides.CubeSub.weaken).symm

private theorem apexUpper : (apexMap E site f).value.thenMap (right (interpretedArrow E f)).value.value =
    (right (interpretedArrow (reindex E site) f)).value.value.thenMap (includeFamily E site Y).value := by
  exact (congrArg (apexMap E site f).value.thenMap (trajectory_upper (interpretedArrow E f)).symm).trans
    ((congrArg (fun move => move.thenMap (endpoint _ true)) (apexLine E site f)).trans
      ((congrArg (trajectory (interpretedArrow (reindex E site) f)).thenMap
        (maps_endpoint (includeFamily E site Y).value)).trans
        (congrArg (fun move => move.thenMap (includeFamily E site Y).value) (trajectory_upper (interpretedArrow (reindex E site) f)))))

private theorem apexGraph : (graph (interpretedArrow (reindex E site) f)).value.value.thenMap (apexMap E site f).value =
    (includeFamily E site X).value.thenMap (graph (interpretedArrow E f)).value.value := by
  let high := interpretedArrow E f
  let low := interpretedArrow (reindex E site) f
  have lower : ((graph low).value.value.thenMap (apexMap E site f).value).thenMap (left high).value.value =
      ((includeFamily E site X).value.thenMap (graph high).value.value).thenMap (left high).value.value :=
    (congrArg (graph low).value.value.thenMap (apexLower E site f)).trans
      ((congrArg (fun move => move.thenMap (includeFamily E site X).value) (congrArg (fun arrow => arrow.value.value) (graph_left low))).trans
        (congrArg (includeFamily E site X).value.thenMap (congrArg (fun arrow => arrow.value.value) (graph_left high)).symm))
  have whole : ((graph low).value.value.thenMap (apexMap E site f).value).thenMap (trajectory high) =
      ((includeFamily E site X).value.thenMap (graph high).value.value).thenMap (trajectory high) :=
    (congrArg (graph low).value.value.thenMap (apexLine E site f)).trans
      ((congrArg (fun move => move.thenMap (applyPaths (includeFamily E site Y).value)) (trajectory_graph low)).trans
        ((congrArg low.value.value.thenMap
          (maps_constant (includeFamily E site Y).value)).trans
          ((congrArg (fun move => move.thenMap (constant _)) (change_reads E site f)).trans
            (congrArg (includeFamily E site X).value.thenMap (trajectory_graph high).symm))))
  apply Map.equal_of_apply_eq
  intro d point
  apply apex_ext high
  · have lowOver := (graph low).value.over point
    have highOver := (graph high).value.over ((includeFamily E site X).value.apply point)
    exact ((apexMap E site f).over ((graph low).value.value.apply point)).trans
      ((congrArg (site.map (P f).apex).apply lowOver).trans
        ((congrArg (fun move => move.apply point.1) (site.natural (P f).graph)).symm.trans highOver.symm))
  · exact congrArg (fun move => move.apply point) lower
  · exact congrArg (fun move => move.apply point) whole

private theorem readSame_projects {V : Context.{u}} {M N : Fibrant.{u+1,u} V} (same : M = N) :
    (readSame same).thenMap M.family.projection = N.family.projection := by
  cases same
  rfl

private theorem renameReindexed {V W : Context.{u}} (move : Map V W)
    {M N : Fibrant.{u+1,u} W} {L : Fibrant.{u+1,u} V}
    (base : M.reindex move = L) (same : M = N) :
    (readSame (base.symm.trans (congrArg (fun F => F.reindex move) same))).thenMap
        (M.family.realizedMap move (congrArg Fibrant.family base)).value =
      (N.family.reindexFamilyMap move).value.thenMap (readSame same) := by
  cases base
  cases same
  rfl

variable (exactE : ExactPaths E)

include exactE in
private theorem substitutionFamily : (apex (interpretedArrow (reindex E site) f)).family =
    (reindex E site).family (P f).apex :=
  (comparison E site f).symm.trans (congrArg (fun F => F.reindex (site.map (P f).apex)) (exactE.family f))

private theorem renameApex : (readSame (substitutionFamily E site f exactE)).thenMap (apexMap E site f).value =
    (includeFamily E site (P f).apex).value.thenMap (readSame (exactE.family f)) :=
  renameReindexed (site.map (P f).apex) (comparison E site f) (exactE.family f)

private theorem legRead {T : C.Obj} (leg : C.Hom (P f).apex T)
    (high : FamilyMap (apex (interpretedArrow E f)).projection (E.family T).family.projection (D.change leg))
    (low : FamilyMap (apex (interpretedArrow (reindex E site) f)).projection
      ((reindex E site).family T).family.projection (A.change leg))
    (square : (apexMap E site f).value.thenMap high.value = low.value.thenMap (includeFamily E site T).value)
    (named : (readSame (exactE.family f)).thenMap high.value = (E.change leg).value) :
    (readSame (substitutionFamily E site f exactE)).thenMap low.value = (change E site leg).value := by
  have reads : ((readSame (substitutionFamily E site f exactE)).thenMap low.value).thenMap
      (includeFamily E site T).value = (change E site leg).value.thenMap (includeFamily E site T).value :=
    (congrArg (readSame (substitutionFamily E site f exactE)).thenMap square.symm).trans
      ((congrArg (fun move => move.thenMap high.value) (renameApex E site f exactE)).trans
        ((congrArg (includeFamily E site (P f).apex).value.thenMap named).trans (change_reads E site leg).symm))
  apply Map.equal_of_apply_eq
  intro d point
  apply (atLift E site T).ext
  · have projected : (apex (interpretedArrow (reindex E site) f)).projection.apply
        ((readSame (substitutionFamily E site f exactE)).apply point) = point.1 :=
      congrArg (fun move => move.apply point) (readSame_projects (substitutionFamily E site f exactE))
    exact (low.over ((readSame (substitutionFamily E site f exactE)).apply point)).trans
      ((congrArg (A.change leg).apply projected).trans ((change E site leg).over point).symm)
  · exact congrArg (fun move => move.apply point) reads

private theorem graphRead : ((change E site (P f).graph).value.thenMap (readSame (substitutionFamily E site f exactE))) =
    (graph (interpretedArrow (reindex E site) f)).value.value := by
  let name := change E site (P f).graph
  let draw := graph (interpretedArrow (reindex E site) f)
  have reads : (name.value.thenMap (readSame (substitutionFamily E site f exactE))).thenMap (apexMap E site f).value =
      draw.value.value.thenMap (apexMap E site f).value :=
    (congrArg name.value.thenMap (renameApex E site f exactE)).trans
      ((congrArg (fun move => move.thenMap (readSame (exactE.family f))) (change_reads E site (P f).graph)).trans
        ((congrArg (includeFamily E site X).value.thenMap (exactE.graph f)).trans (apexGraph E site f).symm))
  apply Map.equal_of_apply_eq
  intro d point
  apply (apexLift E site f).ext
  · exact (congrArg (fun move => move.apply (name.value.apply point))
      (readSame_projects (substitutionFamily E site f exactE))).trans ((name.over point).trans (draw.value.over point).symm)
  · exact congrArg (fun move => move.apply point) reads

include exactE in
/-- A model-dependent arity substitution preserves the exact whole-path
    reading, with its selected Kan operation and all three earlier maps. -/
theorem exactPaths : ExactPaths (reindex E site) where
  family f := substitutionFamily E site f exactE
  lower f := legRead E site f exactE (P f).left (left (interpretedArrow E f)).value
    (left (interpretedArrow (reindex E site) f)).value (apexLower E site f) (exactE.lower f)
  upper f := legRead E site f exactE (P f).right (right (interpretedArrow E f)).value
    (right (interpretedArrow (reindex E site) f)).value (apexUpper E site f) (exactE.upper f)
  graph f := graphRead E site f exactE

end
end NatCubical.Glue.Sections.SignatureNativePrefixCodeLineEndpointSubstitution
