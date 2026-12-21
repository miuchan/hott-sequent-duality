import CubicalSignatureNativeProfileRightProper
import CubicalSignatureSmallDisplayedRequestPullback

namespace NatCubical.Glue.Sections.SignatureNativeProfilePullbacks

open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Arrow)
open SignatureNativeGuardedCellModelsPullbacks (TotalPullback)
open SignatureNativeRelativeMappingPathContraction (QuasiInverse)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPathFibration (pullbackKan)
open CubicalMaps (Iso)

universe u
noncomputable section

variable {K : Context.{u}} {A B C : Fibrant.{u+1,u} K}
  (map : Arrow A C) (over : Arrow B C) (chosen : Kan Cofibrations.original over.value)

private theorem agrees :
    over.value.thenMap C.family.projection = B.family.projection :=
  Map.equal_of_apply_eq over.over

private abbrev fibre :=
  SignatureSmallDisplayedRequestPullback.display B.family over.value C.family.projection map.value

private abbrev fibreChart :=
  SignatureSmallDisplayedRequestPullback.chart B.family over.value C.family.projection (agrees over) map.value

private def fibration : Fibrant.{u+1,u} A.family.total where
  family := fibre map over
  kan := (fibreChart map over).readKan _ (pullbackKan over.value map.value chosen)

abbrev model := A.sigma (fibration map over chosen)

private abbrev nested := (A.family.sigmaNested (fibre map over)).value

private def flatten : Map (fibre map over).total (model map over chosen).family.total :=
  ⟨fun point => ⟨point.1.1, ⟨point.1.2, point.2⟩⟩, fun _ _ => rfl⟩

private def productChart : Iso (model map over chosen).family.total (fibre map over).total :=
  ⟨nested map over, flatten map over chosen, fun _ => rfl, fun _ => rfl⟩

def left : Arrow (model map over chosen) A :=
  ⟨(nested map over).thenMap (fibre map over).projection, fun _ => rfl⟩

def right : Arrow (model map over chosen) B :=
  ⟨(nested map over).thenMap
    (SignatureSmallDisplayedRequestPullback.toOriginal B.family over.value C.family.projection map.value),
    fun point => (map.over ((nested map over).apply point).1)⟩

def leftKan : Kan Cofibrations.original (left map over chosen).value :=
  (productChart map over chosen).readKan _ (fibration map over chosen).kan

/-- The two named maps over the original profile have the actual
    presheaf pullback universal property in every cubical degree. -/
def total : TotalPullback map.value over.value (left map over chosen).value (right map over chosen).value where
  square := congrArg (nested map over).thenMap
    (SignatureSmallDisplayedRequestPullback.square B.family over.value C.family.projection map.value)
  unpack := (fibreChart map over).backward.thenMap (flatten map over chosen)
  unpack_left := (SignatureSmallDisplayedRequestPullback.pullback B.family over.value C.family.projection
    (agrees over) map.value).unpack_left
  unpack_right := (SignatureSmallDisplayedRequestPullback.pullback B.family over.value C.family.projection
    (agrees over) map.value).unpack_right
  unpack_pair point :=
    (congrArg (flatten map over chosen).apply
      ((fibreChart map over).backward_forward ((nested map over).apply point))).trans rfl

section Probes

variable {R : Fibrant.{u+1,u} K} (a : Arrow R A) (b : Arrow R B) (square : a.thenFamily map = b.thenFamily over)

private abbrev reads := congrArg FamilyMap.value square

/-- A compatible pair names a unique map of actual displayed families. -/
def lift : Arrow R (model map over chosen) where
  value := (total map over chosen).lift a.value b.value (reads map over a b square)
  over point := (congrArg (fun name => (name.apply point).1)
    ((total map over chosen).lift_left a.value b.value (reads map over a b square))).trans (a.over point)

theorem lift_left : (lift map over chosen a b square).thenFamily (left map over chosen) = a :=
  FamilyMap.equal_of_value_eq fun point => congrArg (fun name => name.apply point)
    ((total map over chosen).lift_left a.value b.value (reads map over a b square))

theorem lift_right : (lift map over chosen a b square).thenFamily (right map over chosen) = b :=
  FamilyMap.equal_of_value_eq fun point => congrArg (fun name => name.apply point)
    ((total map over chosen).lift_right a.value b.value (reads map over a b square))

theorem hom_ext {first next : Arrow R (model map over chosen)}
    (leftEqual : first.thenFamily (left map over chosen) = next.thenFamily (left map over chosen))
    (rightEqual : first.thenFamily (right map over chosen) = next.thenFamily (right map over chosen)) : first = next :=
  FamilyMap.equal_of_value_eq fun point => congrArg (fun name => name.apply point)
    ((total map over chosen).hom_ext (congrArg FamilyMap.value leftEqual) (congrArg FamilyMap.value rightEqual))

end Probes

section Cancellation

variable {X Y Z : Fibrant.{u+1,u} K} {f : Arrow X Y} {g : Arrow Y Z}

/-- Cancel a relative homotopy equivalence on the right without
    weakening the original profile in either homotopy. -/
def cancelRight (last : QuasiInverse g) (whole : QuasiInverse (f.thenFamily g)) : QuasiInverse f := by
  let inverse := g.thenFamily whole.inverse
  let opening := (last.unit.pre (inverse.thenFamily f)).reverse
  let correcting := (whole.counit.pre g).post last.inverse
  exact ⟨inverse, whole.unit,
    (opening.append Y.kan correcting).append Y.kan last.unit⟩

end Cancellation
end
end NatCubical.Glue.Sections.SignatureNativeProfilePullbacks
