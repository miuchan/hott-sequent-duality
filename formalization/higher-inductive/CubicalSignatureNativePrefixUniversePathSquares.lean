import CubicalSignatureNativePrefixUniverseShapes
import CubicalSignatureNativeGeneratedPathSquares
import CubicalSignatureKaposiKovacsDisplayedExternal

namespace NatCubical.Glue.Sections.SignatureNativePrefixUniversePathSquares

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixUniverseModels (Model Arrow)
open SignatureNativePrefixUniversePaths
  (apex line sourceFamily readSource lowerCap lowerCap_over lowerCap_reads lifted
    trajectory trajectory_projects trajectory_lower trajectory_upper trajectory_graph left right graph graph_left)
open SignatureNativeGeneratedPathSquares (Compatible)
open SignatureKaposiKovacsDisplayedExternal (liftMap)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open BrownMappingPaths (paths applyPaths endpoint constant)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {S : Shape P} {X Y U V : Model S} {f : Arrow X Y} {g : Arrow U V}
  (a : Arrow X U) (b : Arrow Y V)

/-- The exact old square acts on the selected arity and retains its
    original whole motion, including both prescribed ends. -/
structure Square where
  old : C.Hom (P f.old).apex (P g.old).apex
  atSource : C.thenDo old (P g.old).left = C.thenDo (P f.old).left a.old
  atTarget : C.thenDo old (P g.old).right = C.thenDo (P f.old).right b.old
  arity : Compatible f.old g.old b.old old S

namespace Square

variable {a b} (square : Square (f := f) (g := g) a b) (commutes : f.thenMap b = a.thenMap g)

private abbrev parameter := (apex f).projection.thenMap (S.change square.old)
private abbrev selectedSource (a : Arrow X U) := (left f).value.value.thenMap a.value.value
private abbrev whole (b : Arrow Y V) := (trajectory f).thenMap (applyPaths b.value.value)

private theorem stage_fit {d : Nat} (point : (apex f).total.At d) :
    U.projection.apply ((selectedSource (f := f) a).apply point) =
      (S.change (P g.old).left).apply ((parameter square).apply point) := by
  have common := ((S.change_comp square.old (P g.old).left).symm.trans
    (congrArg S.change square.atSource)).trans (S.change_comp (P f.old).left a.old)
  exact (a.value.over ((left f).value.value.apply point)).trans
    ((congrArg (S.change a.old).apply ((left f).value.over point)).trans
      (congrArg (fun map => map.apply ((apex f).projection.apply point)) common).symm)

private abbrev sourceLift := U.family.family.reindexLift (S.change (P g.old).left)

private def stage : Map (apex f).total (sourceFamily g).family.total :=
  liftMap (sourceLift (g := g)) (parameter square) (selectedSource (f := f) a) (stage_fit square)

private theorem stage_over {d : Nat} (point : (apex f).total.At d) :
    (sourceFamily g).family.projection.apply ((stage square).apply point) = (parameter square).apply point :=
  (sourceLift (g := g)).lift_parameter _ _ (stage_fit square point)

private theorem stage_reads {d : Nat} (point : (apex f).total.At d) :
    (readSource g).apply ((stage square).apply point) = (selectedSource (f := f) a).apply point :=
  (sourceLift (g := g)).lift_value _ _ (stage_fit square point)

private theorem whole_over {d : Nat} (point : (apex f).total.At d) :
    ((whole (f := f) b).apply point).1 = (line g).line ((stage square).apply point) :=
  (b.value.over ((trajectory f).apply point)).trans
    ((congrArg (S.change b.old).apply
      (congrArg (fun map => map.apply point) (trajectory_projects f))).trans
      ((congrArg (fun map => map.apply ((apex f).projection.apply point)) square.arity).symm.trans
        (congrArg (S.motion g.old).apply (stage_over square point)).symm))

include commutes in
private theorem whole_lower {d : Nat} (point : (apex f).total.At d) :
    (endpoint V.total false).apply ((whole (f := f) b).apply point) =
      ((line g).endInclude V.family false).value.apply ((lowerCap g).apply ((stage square).apply point)) :=
  (b.value.value.natural ((trajectory f).apply point) (CubeSub.close false)).trans
    ((congrArg b.value.value.apply (congrArg (fun map : Map (apex f).total Y.total => map.apply point) (trajectory_lower f))).trans
      ((congrArg (fun arrow : Arrow X V => arrow.value.value.apply ((left f).value.value.apply point)) commutes).trans
        ((congrArg g.value.value.apply (stage_reads square point)).symm.trans
          (lowerCap_reads g ((stage square).apply point)).symm)))

private abbrev namePath :=
  (SignatureNativeMovingLowerPaths.nameMap (line g) V.family (lowerCap g) (lowerCap_over g)
    (stage square) (whole (f := f) b) (whole_over square) (whole_lower square commutes)).value

private abbrev flatten {d : Nat} (point : (lifted g).family.total.At d) : (apex g).total.At d :=
  ⟨point.1.1, ⟨point.1.2, point.2⟩⟩

/-- Lift the whole relative path in the declared universe. The source
    coordinate is read through the actual Cartesian arity change. -/
def lift : Arrow (apex f) (apex g) where
  old := square.old
  value := ⟨⟨fun point => flatten ((namePath square commutes).apply point),
    fun point sub => congrArg (fun named : (lifted g).family.total.At _ => flatten named)
      ((namePath square commutes).natural point sub)⟩, stage_over square⟩

theorem lift_left : (lift square commutes).thenMap (left g) = (left f).thenMap a :=
  Arrow.ext square.atSource (Map.equal_of_apply_eq (stage_reads square))

/-- The target map is applied to the full native trajectory, before
    the upper evaluation and in every exterior cube. -/
theorem lift_trajectory : (lift square commutes).value.value.thenMap (trajectory g) = whole (f := f) b :=
  Map.equal_of_apply_eq (SignatureNativeMovingLowerPaths.nameMap_trajectory (line g) V.family (lowerCap g)
    (lowerCap_over g) (stage square) (whole (f := f) b) (whole_over square) (whole_lower square commutes))

theorem lift_right : (lift square commutes).thenMap (right g) = (right f).thenMap b := by
  apply Arrow.ext square.atTarget
  apply Map.equal_of_apply_eq
  intro d point
  exact (congrArg (fun map => map.apply ((lift square commutes).value.value.apply point)) (trajectory_upper g)).symm.trans
    ((congrArg (endpoint V.total true).apply (congrArg (fun map : Map (apex f).total (paths V.total) => map.apply point) (lift_trajectory square commutes))).trans
      ((b.value.value.natural ((trajectory f).apply point) (CubeSub.close true)).trans
        (congrArg b.value.value.apply (congrArg (fun map : Map (apex f).total Y.total => map.apply point) (trajectory_upper f)))))

/-- A declared total reads the whole new motion as its arity motion;
    hence the checked square acts on this new shape as well. -/
theorem declaredTotal_compatible :
    Compatible (P := SignatureNativePrefixUniverseShapes.paths S) f g b (lift square commutes)
      (SignatureNativePrefixUniverseShapes.declaredTotal S) :=
  lift_trajectory square commutes

/-- Previously evaluated arities inherit their exact old square. -/
theorem weaken_compatible {T : Shape P} (compatible : Compatible f.old g.old b.old square.old T) :
    Compatible (P := SignatureNativePrefixUniverseShapes.paths S) f g b (lift square commutes)
      (SignatureNativePrefixUniverseShapes.weaken S T) :=
  compatible

private abbrev nested := ((sourceFamily g).family.sigmaNested (lifted g).family).value

/-- The old arity, actual source value and complete lift determine the
    whole displayed member of the newly declared path. -/
theorem apex_ext {d : Nat} {first next : (apex g).total.At d}
    (sameBase : (apex g).projection.apply first = (apex g).projection.apply next)
    (sameSource : (left g).value.value.apply first = (left g).value.value.apply next)
    (sameLine : (trajectory g).apply first = (trajectory g).apply next) : first = next := by
  have staged : ((nested (g := g)).apply first).1 = ((nested (g := g)).apply next).1 :=
    (sourceLift (g := g)).ext sameBase sameSource
  exact congrArg (fun point : (lifted g).family.total.At d => flatten point)
    (SignatureNativeMovingLowerPaths.ext (line g) V.family (lowerCap g) staged sameLine)

/-- Both actual reads together with the complete trajectory detect
    strict maps into the declared mapping path object. -/
theorem arrow_ext {W : Model S} {first next : Arrow W (apex g)}
    (sameOld : first.old = next.old)
    (sameSource : first.thenMap (left g) = next.thenMap (left g))
    (sameLine : first.value.value.thenMap (trajectory g) = next.value.value.thenMap (trajectory g)) :
    first = next :=
  Arrow.ext sameOld (Map.equal_of_apply_eq fun point => apex_ext (g := g)
    ((first.value.over point).trans ((congrArg (fun arrow => (S.change arrow).apply (W.projection.apply point)) sameOld).trans
      (next.value.over point).symm))
    (congrArg (fun arrow => arrow.value.value.apply point) sameSource)
    (congrArg (fun map => map.apply point) sameLine))

/-- The strict map of path diagrams preserves the graph exactly
    when its original old square does. -/
theorem lift_graph (oldGraph : C.thenDo (P f.old).graph square.old = C.thenDo a.old (P g.old).graph) :
    (graph f).thenMap (lift square commutes) = a.thenMap (graph g) := by
  apply arrow_ext (g := g) oldGraph
  · have sourceOld := ((C.assoc _ _ _).trans (congrArg (C.thenDo (P f.old).graph) square.atSource)).trans
      ((C.assoc _ _ _).symm.trans ((congrArg (fun arrow => C.thenDo arrow a.old) (P f.old).graph_left).trans
        ((C.id_then _).trans ((C.then_id _).symm.trans
          (congrArg (C.thenDo a.old) (P g.old).graph_left.symm)))))
    apply Arrow.ext (sourceOld.trans (C.assoc _ _ _).symm)
    apply Map.equal_of_apply_eq
    intro d point
    exact (congrArg (fun arrow => arrow.value.value.apply ((graph f).value.value.apply point)) (lift_left square commutes)).trans
      ((congrArg (fun arrow => a.value.value.apply (arrow.value.value.apply point)) (graph_left f)).trans
        (congrArg (fun arrow => arrow.value.value.apply (a.value.value.apply point)) (graph_left g)).symm)
  · apply Map.equal_of_apply_eq
    intro d point
    exact (congrArg (fun route : Map (apex f).total (paths V.total) => route.apply ((graph f).value.value.apply point))
      (lift_trajectory square commutes)).trans
      ((congrArg b.value.value.apply (congrArg (fun route : Map X.total (paths Y.total) => route.apply point)
        (trajectory_graph f))).trans
        ((b.value.value.natural (f.value.value.apply point) CubeSub.weaken).symm.trans
          ((congrArg (fun arrow : Arrow X V => V.total.restrict (arrow.value.value.apply point) CubeSub.weaken) commutes).trans
            (congrArg (fun route : Map U.total (paths V.total) => route.apply (a.value.value.apply point))
              (trajectory_graph g)).symm)))

/-- The comparison over an old identity square is the actual identity
    of the new path apex. -/
theorem lift_identity
    (identity : Square (f := f) (g := f) (Arrow.id X) (Arrow.id Y))
    (commutes : f.thenMap (Arrow.id Y) = (Arrow.id X).thenMap f)
    (oldIdentity : identity.old = C.id (P f.old).apex) :
    identity.lift commutes = Arrow.id (apex f) := by
  apply arrow_ext (g := f) oldIdentity
  · exact (identity.lift_left commutes).trans (Arrow.ext ((C.then_id _).trans (C.id_then _).symm) rfl)
  · exact identity.lift_trajectory commutes

/-- Lifted comparisons compose whenever the earlier comparisons do.
    This checks strict functoriality on the complete relative path. -/
theorem lift_then {W Z : Model S} {h : Arrow W Z}
    {c : Arrow U W} {d : Arrow V Z}
    (next : Square (f := g) (g := h) c d) (nextCommutes : g.thenMap d = c.thenMap h)
    (combined : Square (f := f) (g := h) (a.thenMap c) (b.thenMap d))
    (combinedCommutes : f.thenMap (b.thenMap d) = (a.thenMap c).thenMap h)
    (oldComposition : C.thenDo square.old next.old = combined.old) :
    (lift square commutes).thenMap (next.lift nextCommutes) = combined.lift combinedCommutes := by
  apply arrow_ext (g := h) oldComposition
  · apply Arrow.ext (congrArg (fun arrow => C.thenDo arrow (P h.old).left) oldComposition)
    apply Map.equal_of_apply_eq
    intro rank point
    exact (congrArg (fun arrow => arrow.value.value.apply ((lift square commutes).value.value.apply point))
      (next.lift_left nextCommutes)).trans
      ((congrArg c.value.value.apply (congrArg (fun arrow => arrow.value.value.apply point) (lift_left square commutes))).trans
        (congrArg (fun arrow => arrow.value.value.apply point) (combined.lift_left combinedCommutes)).symm)
  · apply Map.equal_of_apply_eq
    intro rank point
    exact (congrArg (fun route : Map (apex g).total (paths Z.total) =>
      route.apply ((lift square commutes).value.value.apply point)) (next.lift_trajectory nextCommutes)).trans
      ((congrArg d.value.value.apply (congrArg (fun route : Map (apex f).total (paths V.total) => route.apply point)
        (lift_trajectory square commutes))).trans
        (congrArg (fun route : Map (apex f).total (paths Z.total) => route.apply point)
          (combined.lift_trajectory combinedCommutes)).symm)

end Square

end
end NatCubical.Glue.Sections.SignatureNativePrefixUniversePathSquares
