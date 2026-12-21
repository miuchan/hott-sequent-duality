import CubicalSignatureNativeGuardedCellModelsPullbacks
import CubicalSignatureBrownMappingPathFibration

namespace NatCubical.Glue.Sections.SignatureNativeFibrantPullbacks

open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Model Arrow pairedDisplay pairedLeft pairedRight pack unpack pack_unpack unpack_pack)
open SignatureNativeGuardedCellModelsPullbacks (TotalPullback)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers
  (Pullback)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPathFibration
  (pullbackKan)

universe u

noncomputable section

variable {B : Context.{u}} {X Y Z : Model B} (a : Arrow X Z) (b : Arrow Y Z)

def literalIso : Iso (pairedDisplay a b).total (b.value.pullback a.value) :=
  ⟨pack a b, unpack a b, unpack_pack a b, pack_unpack a b⟩

def presheafPullback : TotalPullback a.value b.value (pairedLeft a b) (pairedRight a b) where
  square := Map.equal_of_apply_eq fun value => value.2.agrees.symm
  unpack := unpack a b
  unpack_left := Map.equal_of_apply_eq fun point => congrArg (fun data => data.val.1) (pack_unpack a b point)
  unpack_right := Map.equal_of_apply_eq fun point => congrArg (fun data => data.val.2) (pack_unpack a b point)
  unpack_pair := unpack_pack a b

/-- The actual small pullback acquires a relative Kan structure from the original right leg. -/
def legKan (chosen : Kan Cofibrations.original b.value) : Kan Cofibrations.original (pairedLeft a b) := by
  let iso := literalIso a b
  have over : iso.over (pairedLeft a b) = b.value.pullbackProjection a.value :=
    (presheafPullback a b).unpack_left
  exact iso.readKan _ (over.symm ▸ pullbackKan b.value a.value chosen)

variable (chosen : Kan Cofibrations.original b.value)

def model : Model B :=
  ⟨pairedDisplay a b, DependentSum.composedKan X.kan (legKan a b chosen)⟩

def left : Arrow (model a b chosen) X := ⟨pairedLeft a b, fun _ => rfl⟩

def right : Arrow (model a b chosen) Y := ⟨pairedRight a b, fun _ => rfl⟩

variable {T : Model B} (p : Arrow T X) (q : Arrow T Y) (agrees : p.thenFamily a = q.thenFamily b)

def lift : Arrow T (model a b chosen) :=
  ⟨(presheafPullback a b).lift p.value q.value (congrArg FamilyMap.value agrees), fun probe => by
    have read := congrArg (fun (map : Map T.family.total X.family.total) => map.apply probe)
      ((presheafPullback a b).lift_left p.value q.value (congrArg FamilyMap.value agrees))
    exact (congrArg X.family.projection.apply read).trans (p.over probe)⟩

/-- The chosen small pullback represents the actual presheaf pullback for any Kan right leg. -/
def chosenPullback :
    Pullback (D := SignatureNativeUniverseRoofs.category B) a b where
  apex := model a b chosen
  left := left a b chosen
  right := right a b chosen
  square := FamilyMap.equal_of_value_eq fun value => value.2.agrees.symm
  lift := lift a b chosen
  lift_left p q agrees := FamilyMap.equal_of_value_eq fun point =>
    congrArg (fun map => map.apply point) ((presheafPullback a b).lift_left p.value q.value (congrArg FamilyMap.value agrees))
  lift_right p q agrees := FamilyMap.equal_of_value_eq fun point =>
    congrArg (fun map => map.apply point) ((presheafPullback a b).lift_right p.value q.value (congrArg FamilyMap.value agrees))
  unique p q agrees other first next := FamilyMap.equal_of_value_eq fun point =>
    congrArg (fun map => map.apply point) ((presheafPullback a b).lift_unique p.value q.value
      (congrArg FamilyMap.value agrees) other.value (congrArg FamilyMap.value first) (congrArg FamilyMap.value next))

end
end NatCubical.Glue.Sections.SignatureNativeFibrantPullbacks
