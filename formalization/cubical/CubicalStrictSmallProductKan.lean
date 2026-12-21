import CubicalStrictSmallProductCoordinates
import CubicalStrictSmallPathKan

namespace NatCubical.Glue.Sections.StrictSmallProductKan

open SmallDisplayedProducts (Member displayed presentation fibrant code reindexIso reindexedMap reindexedLift reindexed_preserves
  decodeMap decodeMap_encodeMap)

universe w x u v k

variable {context : Presheaf.{w}} {next : Presheaf.{x}} (change : Map next context)
  (domain : Fibrant.{w,u} context) (body : Fibrant.{max w u,v} domain.family.total)

set_option hygiene false in
local notation "Domain" => domain.reindex change
set_option hygiene false in
local notation "Body" => body.reindex (domain.family.reindexFamilyMap change).value

/-- Align the compact product with the raw Pi operation. Literal
fibre and encoding comparisons then compare the chosen Kan structures. -/
private theorem reindex_fibrant_of_encoding
    (fibres : ∀ {d} (parameter : next.At d),
      Member domain.family body.family (change.apply parameter) = Member (Domain).family (Body).family parameter)
    (members : ∀ {d} (parameter : next.At d)
      (first : Member domain.family body.family (change.apply parameter))
      (shifted : Member (Domain).family (Body).family parameter), HEq first shifted →
        (⟨change.apply parameter, first.encode⟩ : (domain.pi body).family.total.At d) =
          (domain.reindexedPiMap body change).value.apply ⟨parameter, shifted.encode⟩) :
    (fibrant domain body).reindex change = fibrant (Domain) (Body) :=
  Fibrant.reindex_equal_of_presentations change
    (displayed domain.family body.family) (displayed (Domain).family (Body).family)
    (presentation domain.family body.family) (presentation (Domain).family (Body).family)
    (domain.pi body).kan ((Domain).pi (Body)).kan (domain.reindexedPiMap body change)
    (domain.reindexedPi_preserves body change) fibres members

/-- The compact Π commutes strictly with canonical substitution,
including all restrictions and the chosen Kan composition. -/
theorem reindex_fibrant : (fibrant domain body).reindex change = fibrant (Domain) (Body) :=
  reindex_fibrant_of_encoding change domain body
    (StrictSmallProductCoordinates.fibre_eq change domain.family body.family)
    (StrictSmallProductCoordinates.encoding_along change domain.family body.family)

/-- Classification preserves the strict change of the actual small product. -/
theorem reindex_code (codomain : Fibrant.{max w u,u} domain.family.total) :
    code (Domain) (codomain.reindex (domain.family.reindexFamilyMap change).value) =
      change.thenMap (code domain codomain) :=
  (congrArg Fibrant.classify (reindex_fibrant change domain codomain)).symm.trans
    (StrictSmallDisplayedPaths.classify_change (fibrant domain codomain) change)

private theorem cast_total {base : Presheaf.{x}} {old new : Fibrant.{x,k} base} (equal : old = new)
    {d : Nat} (member : new.family.total.At d) :
    cast (congrArg (fun family => family.family.total.At d) equal.symm) member =
      (⟨member.1, cast (congrArg (fun family => family.family.fibre member.1) equal.symm) member.2⟩ : old.family.total.At d) := by
  cases equal
  rfl

/-- The forward map of the existing canonical isomorphism is the
transport given by the strict family equality. -/
theorem reindexIso_forward_cast {d : Nat} (member : (fibrant (Domain) (Body)).family.total.At d) :
    (reindexIso change domain body).forward.value.apply member =
      cast (congrArg (fun family => family.family.total.At d) (reindex_fibrant change domain body).symm) member := by
  let old := fibrant domain body
  let shifted := fibrant (Domain) (Body)
  let same := reindex_fibrant change domain body
  rw [cast_total same]
  apply (old.family.reindexLift change).ext
  · exact (reindexIso change domain body).forward.over member
  · change (old.family.reindexFamilyMap change).value.apply ((reindexIso change domain body).forward.value.apply member) = _
    rw [show (old.family.reindexFamilyMap change).value.apply ((reindexIso change domain body).forward.value.apply member) =
        (reindexedMap change domain body).value.apply member from
      Fibrant.reindexIso_forward_project (reindexedMap change domain body) (reindexedLift change domain body)
        (reindexed_preserves change domain body) member]
    let first := cast (congrArg (fun family : Fibrant.{x,max u v} next => family.family.fibre member.1) same.symm) member.2
    have compared : HEq first member.2 := cast_heq _ _
    have exactEncoding := StrictSmallProductCoordinates.encoding_along change domain.family body.family member.1 first member.2 compared
    exact (congrArg (decodeMap domain.family body.family).apply exactEncoding).symm.trans
      (decodeMap_encodeMap domain.family body.family ⟨change.apply member.1, first⟩)

end NatCubical.Glue.Sections.StrictSmallProductKan
