import CubicalSignatureNativeTorusHornClockInvariant

namespace NatCubical.Glue.Sections.SignatureNativeTorusHornClockQuotient

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeTorusHornClockInvariant (squeeze)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

universe u v

section Split

variable {A : Presheaf.{u}} (retag : Map A A)

/-- Generalized cubes fixed by a proposed canonical representative. -/
def Fixed : Presheaf.{u} :=
  (⟨fun {d} (point : A.At d) => retag.apply point = point,
    fun point sub => (retag.natural _ sub).symm.trans (congrArg (fun p => A.restrict p sub) point)⟩ : Face A).context

def embed : Map (Fixed retag) A := ⟨Subtype.val, fun _ _ => rfl⟩

variable (idempotent : retag.thenMap retag = retag)

def quotient : Map A (Fixed retag) where
  apply point := ⟨retag.apply point, congrArg (fun map => map.apply point) idempotent⟩
  natural point sub := Subtype.ext (retag.natural point sub)

theorem quotient_embed : (quotient retag idempotent).thenMap (embed retag) = retag := rfl

theorem embed_quotient : (embed retag).thenMap (quotient retag idempotent) = Map.identityMap _ :=
  Map.equal_of_apply_eq fun point => Subtype.ext point.property

variable {B : Presheaf.{v}} (f : Map A B)

/-- An invariant name descends through the split quotient, which
    keeps the fixed representative of every original probe. -/
theorem factors (invariant : retag.thenMap f = f) :
    (quotient retag idempotent).thenMap ((embed retag).thenMap f) = f :=
  invariant

theorem factor_unique {first next : Map (Fixed retag) B}
    (same : (quotient retag idempotent).thenMap first = (quotient retag idempotent).thenMap next) :
    first = next :=
  Map.equal_of_apply_eq fun probe =>
    (congrArg first.apply (Subtype.ext probe.property)).symm.trans
      ((congrArg (fun map => map.apply ((embed retag).apply probe)) same).trans
        (congrArg next.apply (Subtype.ext probe.property)))

end Split

/-- Squeezing the fresh time cube twice is the same original
    generalized cube as squeezing it once. -/
theorem squeeze_idempotent : CubeEquivalent (squeeze.thenDo squeeze) squeeze := by
  intro coordinate valuation
  refine Fin.cases rfl (fun name => ?_) coordinate
  have chosen : name = 0 := Subsingleton.elim _ _
  subst name
  change
    ((valuation (1, true) && (valuation (0, true) || valuation (0, false))) &&
      (valuation (0, true) || valuation (0, false))) =
    (valuation (1, true) && (valuation (0, true) || valuation (0, false)))
  rw [Bool.and_assoc, Bool.and_self]

abbrev cubeSqueeze := cubeMap squeeze

theorem cubeSqueeze_idempotent : cubeSqueeze.thenMap cubeSqueeze = cubeSqueeze :=
  (cubeMap_compose squeeze squeeze).symm.trans (cubeMap_congruent squeeze_idempotent)

/-- The structural quotient of the squeeze relation is a concrete
    retract of the ambient representable two-cube. -/
abbrev SqueezedSquare := Fixed cubeSqueeze

abbrev squash : Map (representable 2) SqueezedSquare := quotient cubeSqueeze cubeSqueeze_idempotent

abbrev includeSqueezed : Map SqueezedSquare (representable 2) := embed cubeSqueeze

theorem squash_include : squash.thenMap includeSqueezed = cubeSqueeze := rfl

theorem include_squash : includeSqueezed.thenMap squash = Map.identityMap SqueezedSquare :=
  embed_quotient cubeSqueeze cubeSqueeze_idempotent

end NatCubical.Glue.Sections.SignatureNativeTorusHornClockQuotient
