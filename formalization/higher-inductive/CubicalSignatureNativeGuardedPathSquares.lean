import CubicalSignatureNativePrefixGuardedEndpointPaths

namespace NatCubical.Glue.Sections.SignatureNativeGuardedPathSquares

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions projection)
open SignatureNativePrefixEndpointPathNames (Naming)
open SignatureNativePrefixGuardedEndpoints (Rule Model Arrow pathModel pathLeft pathRight pathGraph pathValue_full)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open BrownMappingPaths (applyPaths)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {D : Shape P} {entry : Endpoint D} {motion : Motions entry} {rule : Rule entry motion}
  {X Y X' Y' : Model rule} {f : Arrow X Y} {g : Arrow X' Y'} (a : Arrow X X') (b : Arrow Y Y')

/-- The comparison of the two old mapping paths retains the actual
    cap and the whole input and result trajectories. -/
structure Square where
  old : C.Hom (P f.old).apex (P g.old).apex
  atSource : C.thenDo old (P g.old).left = C.thenDo (P f.old).left a.old
  atTarget : C.thenDo old (P g.old).right = C.thenDo (P f.old).right b.old
  input : (rule.input.change old).thenMap (rule.input.motion g.old) =
    (rule.input.motion f.old).thenMap (applyPaths (rule.input.change b.old))
  result : (entry.change old).value.thenMap (motion.value g.old) =
    (motion.value f.old).thenMap (applyPaths (entry.change b.old).value)

namespace Square

variable {a b} (square : Square (f := f) (g := g) a b) (names : Naming entry motion)

private abbrev first := (pathModel names f).value.thenMap (entry.change square.old).value
private abbrev next := (rule.input.change square.old).thenMap (pathModel names g).value

private theorem readIndex : (first square names).thenMap (entry.family (P g.old).apex).family.projection =
    (next square names).thenMap (entry.family (P g.old).apex).family.projection :=
  (congrArg (pathModel names f).value.thenMap ((projection entry motion).natural square.old).symm).trans
    ((congrArg (fun map => map.thenMap (D.change square.old)) (pathModel names f).over).trans
      ((rule.result.natural square.old).trans
        (congrArg (rule.input.change square.old).thenMap (pathModel names g).over).symm))

private theorem readSource : (first square names).thenMap (entry.change (P g.old).left).value =
    (next square names).thenMap (entry.change (P g.old).left).value := by
  have resultCap := ((entry.map_comp square.old (P g.old).left).symm.trans
    (congrArg (fun arrow => (entry.change arrow).value) square.atSource)).trans
      (entry.map_comp (P f.old).left a.old)
  have inputCap := ((rule.input.change_comp square.old (P g.old).left).symm.trans
    (congrArg (fun arrow => rule.input.change arrow) square.atSource)).trans
      (rule.input.change_comp (P f.old).left a.old)
  exact (congrArg (pathModel names f).value.thenMap resultCap).trans
    ((congrArg (fun map => map.thenMap (entry.change a.old).value) (pathLeft names f).preserves).trans
      ((congrArg (rule.input.change (P f.old).left).thenMap a.preserves).trans
        ((congrArg (fun map => map.thenMap X'.value) inputCap.symm).trans
          (congrArg (rule.input.change square.old).thenMap (pathLeft names g).preserves).symm)))

private theorem readFull : (first square names).thenMap (motion.value g.old) =
    (next square names).thenMap (motion.value g.old) :=
  (congrArg (pathModel names f).value.thenMap square.result).trans
    ((congrArg (fun map => map.thenMap (applyPaths (entry.change b.old).value)) (pathValue_full names f)).trans
      ((congrArg (fun map => (rule.input.motion f.old).thenMap (applyPaths map)) b.preserves).trans
        ((congrArg (fun map => map.thenMap (applyPaths Y'.value)) square.input.symm).trans
          (congrArg (rule.input.change square.old).thenMap (pathValue_full names g)).symm)))

/-- The exact old square lifts to the actual guarded path models.
    The proof compares all three original naming coordinates. -/
def lift : Arrow (pathModel names f) (pathModel names g) where
  old := square.old
  preserves := Map.equal_of_apply_eq fun point => names.ext g.old
    (congrArg (fun map => map.apply point) (readIndex square names))
    (congrArg (fun map => map.apply point) (readSource square names))
    (congrArg (fun map => map.apply point) (readFull square names))

theorem lift_left : (lift square names).thenMap (pathLeft names g) = (pathLeft names f).thenMap a :=
  Arrow.ext square.atSource

theorem lift_right : (lift square names).thenMap (pathRight names g) = (pathRight names f).thenMap b :=
  Arrow.ext square.atTarget

theorem lift_graph (graph : C.thenDo (P f.old).graph square.old = C.thenDo a.old (P g.old).graph) :
    (pathGraph names f).thenMap (lift square names) = a.thenMap (pathGraph names g) :=
  Arrow.ext graph

end Square

end
end NatCubical.Glue.Sections.SignatureNativeGuardedPathSquares
