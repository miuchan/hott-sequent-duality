import CubicalSignatureMixedRealization
import CubicalSignatureCubicalElementColumns

namespace NatCubical.Glue.Sections.SignatureCubicalElementHomotopy

open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofNerves
open Nerve (OrdinalMap constantTime)
open SignatureMixedRealization (Mixed)
open SignatureSimplicialRealization (Simplicial)
open SignatureCubicalElementColumns (bisimplicial map)

universe u

variable {X Y : Mixed.{u}} {f g : Mixed.Map X Y} (motion : Mixed.Homotopy f g)

/-- At one simplicial time, the homotopy is an actual cubical map,
    with its original restrictions on all exterior probes. -/
def atTime {n : Nat} (time : OrdinalMap n 1) : Map (X.grade n) (Y.grade n) where
  apply {rank} value := (motion.level rank).value value time
  natural value sub := motion.cubes value time sub

theorem atZero (n : Nat) : atTime motion (constantTime n false) = f.grade n :=
  Map.equal_of_apply_eq fun {rank} value => (motion.level rank).zero value

theorem atOne (n : Nat) : atTime motion (constantTime n true) = g.grade n :=
  Map.equal_of_apply_eq fun {rank} value => (motion.level rank).one value

theorem atTime_ordinal {m n : Nat} (shape : OrdinalMap m n) (time : OrdinalMap n 1) :
    (X.restrict shape).thenMap (atTime motion (shape.comp time)) =
      (atTime motion time).thenMap (Y.restrict shape) :=
  Map.equal_of_apply_eq fun {rank} value => (motion.level rank).natural shape value time

/-- The two actions on a chain of cubical elements agree when the
    ordinal substitution acts in both the chain and the mixed degree. -/
theorem diagonal_natural {m n : Nat} (shape : OrdinalMap m n) (time : OrdinalMap n 1)
    (simplex : Nerve.Simplex (SignatureCubicalElements.category (X.grade n)) n) :
    Nerve.map (SignatureCubicalElements.map (atTime motion (shape.comp time)))
      (Nerve.restrict (Nerve.map (SignatureCubicalElements.map (X.restrict shape)) simplex) shape) =
    Nerve.restrict
      (Nerve.map (SignatureCubicalElements.map (Y.restrict shape))
        (Nerve.map (SignatureCubicalElements.map (atTime motion time)) simplex)) shape := by
  exact (congrArg (fun arrow => Nerve.map (SignatureCubicalElements.map arrow) (Nerve.restrict simplex shape))
    (atTime_ordinal motion shape time))

/-- Realize a mixed homotopy as an actual diagonal simplicial
    homotopy of the corresponding cubical categories of elements. -/
def diagonal : Simplicial.Homotopy (map f).diagonal (map g).diagonal where
  value simplex time := Nerve.map (SignatureCubicalElements.map (atTime motion time)) simplex
  zero {n} simplex := congrArg (fun arrow => Nerve.map (SignatureCubicalElements.map arrow) simplex) (atZero motion n)
  one {n} simplex := congrArg (fun arrow => Nerve.map (SignatureCubicalElements.map arrow) simplex) (atOne motion n)
  natural shape simplex time := diagonal_natural motion shape time simplex

end NatCubical.Glue.Sections.SignatureCubicalElementHomotopy
