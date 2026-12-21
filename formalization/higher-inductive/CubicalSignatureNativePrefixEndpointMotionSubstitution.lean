import CubicalSignatureNativePrefixEndpointTotals
import CubicalSignatureNativePrefixCodeLineEndpointSubstitution

namespace NatCubical.Glue.Sections.SignatureNativePrefixEndpointMotionSubstitution

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex includeFamily change_reads)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open BrownMappingPaths (paths applyPaths endpoint constant)
open BoundSides (CubeSub)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {A D : Shape P} (old : Endpoint D) (sub : Morphism A D) (motion : Motions old)

private abbrev next := reindex old sub
private abbrev retain (X : C.Obj) := (includeFamily old sub X).value
private abbrev liftAt (X : C.Obj) := (old.family X).family.reindexLift (sub.map X)

section Arrow

variable {X Y : C.Obj} (f : C.Hom X Y)

private abbrev source := ((next old sub).family (P f).apex).family
private abbrev target := ((next old sub).family Y).family
private abbrev base := (source old sub f).projection.thenMap (A.motion f)
private abbrev original := (retain old sub (P f).apex).thenMap (motion.value f)

private theorem fits {d : Nat} (point : (source old sub f).total.At d) :
    (old.family Y).family.projection.apply ((original old sub motion f).apply point) =
      (sub.map Y).apply ((base old sub f).apply point) :=
  (congrArg (fun map => map.apply ((retain old sub (P f).apex).apply point)) (motion.projects f)).trans
    ((congrArg (D.motion f).apply ((includeFamily old sub (P f).apex).over point)).trans
      (congrArg (fun map => map.apply point.1) (sub.preserves f)))

private def whole : Map (source old sub f).total (paths (target old sub (Y := Y)).total) where
  apply point := (liftAt old sub Y).lift ((base old sub f).apply point)
    ((original old sub motion f).apply point) (fits old sub motion f point)
  natural point exterior := by
    let current := (liftAt old sub Y).lift ((base old sub f).apply point)
      ((original old sub motion f).apply point) (fits old sub motion f point)
    have atBase : (target old sub (Y := Y)).projection.apply current = (base old sub f).apply point :=
      (liftAt old sub Y).lift_parameter _ _ (fits old sub motion f point)
    have atName : (retain old sub Y).apply current = (original old sub motion f).apply point :=
      (liftAt old sub Y).lift_value _ _ (fits old sub motion f point)
    apply (liftAt old sub Y).ext
    · exact ((target old sub (Y := Y)).projection.natural current exterior.lift).symm.trans
        ((congrArg (fun cube => (A.space Y).restrict cube exterior.lift) atBase).trans
          (((base old sub f).natural point exterior).trans ((liftAt old sub Y).lift_parameter _ _ _).symm))
    · exact ((retain old sub Y).natural current exterior.lift).symm.trans
        ((congrArg (fun cube => (old.family Y).family.total.restrict cube exterior.lift) atName).trans
          (((original old sub motion f).natural point exterior).trans ((liftAt old sub Y).lift_value _ _ _).symm))

private theorem whole_base {d : Nat} (point : (source old sub f).total.At d) :
    (target old sub (Y := Y)).projection.apply ((whole old sub motion f).apply point) =
      (base old sub f).apply point :=
  (liftAt old sub Y).lift_parameter _ _ (fits old sub motion f point)

private theorem whole_name {d : Nat} (point : (source old sub f).total.At d) :
    (retain old sub Y).apply ((whole old sub motion f).apply point) =
      (original old sub motion f).apply point :=
  (liftAt old sub Y).lift_value _ _ (fits old sub motion f point)

private theorem signed (side : Bool) (named : Map (source old sub f).total (target old sub (Y := Y)).total)
    (atBase : (base old sub f).thenMap (endpoint (A.space Y) side) = named.thenMap (target old sub (Y := Y)).projection)
    (atName : (original old sub motion f).thenMap (endpoint (old.family Y).family.total side) = named.thenMap (retain old sub Y)) :
    (whole old sub motion f).thenMap (endpoint _ side) = named := by
  apply Map.equal_of_apply_eq
  intro d point
  let path := (whole old sub motion f).apply point
  apply (liftAt old sub Y).ext
  · exact ((target old sub (Y := Y)).projection.natural path (CubeSub.close side)).symm.trans
      ((congrArg (endpoint (A.space Y) side).apply (whole_base old sub motion f point)).trans
        (congrArg (fun map => map.apply point) atBase))
  · exact ((retain old sub Y).natural path (CubeSub.close side)).symm.trans
      ((congrArg (endpoint (old.family Y).family.total side).apply (whole_name old sub motion f point)).trans
        (congrArg (fun map => map.apply point) atName))

private theorem lower :
    (whole old sub motion f).thenMap (endpoint _ false) =
      ((next old sub).change (P f).left).value.thenMap ((next old sub).change f).value := by
  apply signed old sub motion f false
  · apply Map.equal_of_apply_eq
    intro d point
    let midpoint := ((next old sub).change (P f).left).value.apply point
    exact (congrArg (fun map => map.apply point.1) (A.motion_lower f)).trans
      ((congrArg (A.change f).apply (((next old sub).change (P f).left).over point).symm).trans
        (((next old sub).change f).over midpoint).symm)
  · exact (congrArg (retain old sub (P f).apex).thenMap (motion.lower f)).trans
      ((congrArg (fun map => map.thenMap (old.change f).value) (change_reads old sub (P f).left).symm).trans
        (congrArg (((next old sub).change (P f).left).value).thenMap (change_reads old sub f).symm))

private theorem upper :
    (whole old sub motion f).thenMap (endpoint _ true) = ((next old sub).change (P f).right).value := by
  apply signed old sub motion f true
  · exact Map.equal_of_apply_eq fun point =>
      (congrArg (fun map => map.apply point.1) (A.motion_upper f)).trans
        (((next old sub).change (P f).right).over point).symm
  · exact (congrArg (retain old sub (P f).apex).thenMap (motion.upper f)).trans
      (change_reads old sub (P f).right).symm

private theorem graph :
    (((next old sub).change (P f).graph).value).thenMap (whole old sub motion f) =
      ((next old sub).change f).value.thenMap (constant _) := by
  apply Map.equal_of_apply_eq
  intro d point
  let drawn := ((next old sub).change (P f).graph).value.apply point
  let final := ((next old sub).change f).value.apply point
  apply (liftAt old sub Y).ext
  · exact (whole_base old sub motion f drawn).trans
      ((congrArg (A.motion f).apply (((next old sub).change (P f).graph).over point)).trans
        ((congrArg (fun map => map.apply point.1) (A.motion_graph f)).trans
          ((congrArg (constant (A.space Y)).apply (((next old sub).change f).over point).symm).trans
            ((target old sub (Y := Y)).projection.natural final CubeSub.weaken))))
  · have drawnReads : (retain old sub (P f).apex).apply drawn =
        (old.change (P f).graph).value.apply ((retain old sub X).apply point) :=
      congrArg (fun map => map.apply point) (change_reads old sub (P f).graph)
    have finalReads : (retain old sub Y).apply final = (old.change f).value.apply ((retain old sub X).apply point) :=
      congrArg (fun map => map.apply point) (change_reads old sub f)
    have oldGraph := congrArg (fun map => map.apply ((retain old sub X).apply point)) (motion.graph f)
    exact (whole_name old sub motion f drawn).trans
      ((congrArg (motion.value f).apply drawnReads).trans
        (oldGraph.trans ((congrArg (constant (old.family Y).family.total).apply finalReads.symm).trans
          ((retain old sub Y).natural final CubeSub.weaken))))

end Arrow

/-- A strict natural substitution transports the actual whole trajectory
    by Cartesian lifting along its chosen arity map. -/
def reindexMotions : Motions (reindex old sub) where
  value := whole old sub motion
  projects f := Map.equal_of_apply_eq (whole_base old sub motion f)
  lower := lower old sub motion
  upper := upper old sub motion
  graph := graph old sub motion

theorem reindexMotions_reads {X Y : C.Obj} (f : C.Hom X Y) :
    ((reindexMotions old sub motion).value f).thenMap (applyPaths (includeFamily old sub Y).value) =
      (includeFamily old sub (P f).apex).value.thenMap (motion.value f) :=
  Map.equal_of_apply_eq (whole_name old sub motion f)

end
end NatCubical.Glue.Sections.SignatureNativePrefixEndpointMotionSubstitution
