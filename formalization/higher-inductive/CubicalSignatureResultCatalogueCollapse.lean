import CubicalSignatureInferredResultSorts
import CubicalSignatureKaposiKovacsDisplayedComputedPositiveCodeGeometry

namespace NatCubical.Glue.Sections.SignatureResultCatalogueCollapse

open SignatureIdentityCompiler (Context)
open SignatureSurface (Host)
open SignatureInferredResultSorts
open SignatureKaposiKovacsDisplayedComputedPositiveCodeExample (units)
open SignatureKaposiKovacsDisplayedComputedDoubleProductApplyExample (base naturals terminalMap)
open PrincipalMatching PrincipalMatching.DecodedConstructors
open DeclarativeRaw.Named (Names)

noncomputable section

/-- Two discrete external parameter values. Restricting to one point
    can identify codes that disagree on the other. -/
def twoPoints : Context.{0} where
  At _ := ULift Bool
  restrict point _ := point
  identity _ := rfl
  compose _ _ _ := rfl
  congruent := by intros; rfl

def includePoint (point : Bool) : Map base twoPoints := ⟨fun _ => ⟨point⟩, fun _ _ => rfl⟩

private abbrev natCode := (naturals base).classify
private abbrev unitCode := (units base).classify

def allNat : Map twoPoints russellUniverse.{0} :=
  (⟨fun _ => ⟨()⟩, fun _ _ => rfl⟩ : Map twoPoints base).thenMap natCode

def varying : Map twoPoints russellUniverse.{0} where
  apply {d} point := if point.down then (unitCode.apply (d := d) ⟨()⟩) else (natCode.apply (d := d) ⟨()⟩)
  natural := by
    intro d e point sub
    rcases point with ⟨point⟩
    cases point
    · exact natCode.natural ⟨()⟩ sub
    · exact unitCode.natural ⟨()⟩ sub

private theorem nat_ne_unit : natCode ≠ unitCode := by
  intro same
  have families : naturals base = units base :=
    (Russell.decodeFibrant_classify _).symm.trans
      ((congrArg Russell.decodeFibrant same).trans (Russell.decodeFibrant_classify _))
  have fibres : Nat = Unit := congrArg (fun family : Fibrant.{1,0} base => family.family.fibre (d := 0) ⟨()⟩) families
  have sameNat := congrArg (cast fibres.symm) (Unit.ext (cast fibres (0 : Nat)) (cast fibres (1 : Nat)))
  simp at sameNat

private theorem allNat_ne_varying : allNat ≠ varying := by
  intro same
  have seen := congrArg (fun code => (includePoint true).thenMap code) same
  have first : (includePoint true).thenMap allNat = natCode := by
    apply Map.equal_of_apply_eq
    rintro d ⟨⟨⟩⟩
    rfl
  have second : (includePoint true).thenMap varying = unitCode := by
    apply Map.equal_of_apply_eq
    rintro d ⟨⟨⟩⟩
    rfl
  exact nat_ne_unit (first.symm.trans (seen.trans second))

private theorem collapse : (includePoint false).thenMap allNat = (includePoint false).thenMap varying := rfl

def sorts : SortCategory.{0,0} where
  Obj := Bool
  Hom _ _ := Unit
  id _ := ()
  thenDo _ _ := ()
  id_then _ := Subsingleton.elim _ _
  then_id _ := Subsingleton.elim _ _
  assoc _ _ _ := rfl

def carrier : Diagram.{0,0,0} sorts where
  carrier _ := PresheafNat.terminal
  arrow _ := Map.identityMap PresheafNat.terminal
  identity _ := rfl
  compose _ _ _ := rfl

def names : Names Bool sorts.Obj where
  lookup token := some token
  denotes token sort := token = sort
  exact _ _ := ⟨Option.some.inj, fun accepted => congrArg some accepted⟩

def host : Host.{0} where
  lookup := fun _ _ => none
  names := fun _ _ _ => False
  lookup_exact := by intros; simp
  converts := Eq
  decide := fun _ _ => Classical.propDecidable _
  sound := id

private def first : Candidate names carrier twoPoints := ⟨false, false, rfl, allNat, terminalMap _⟩
private def second : Candidate names carrier twoPoints := ⟨true, true, rfl, varying, terminalMap _⟩

def catalogue : List (Candidate names carrier twoPoints) := [first, second]
abbrev sortEq : DecidableEq sorts.Obj := inferInstanceAs (DecidableEq Bool)

/-- Only the constant Nat candidate matches in the original context. -/
theorem accepted_before : (resolve host allNat sortEq catalogue).isSome := by
  apply (resolve_iff host allNat sortEq catalogue).mpr
  refine ⟨first, List.mem_cons_self, rfl, ?_⟩
  intro candidate member conversion
  rcases List.mem_cons.mp member with rfl | tail
  · rfl
  · have same := List.mem_singleton.mp tail
    subst candidate
    exact (allNat_ne_varying conversion).elim

/-- The same ordered catalogue now has two matching structural sorts.
    The original resolver rejects the reindexed source. -/
theorem rejects_after :
    resolve host ((includePoint false).thenMap allNat) sortEq
      (catalogue.map (fun entry => entry.reindex (includePoint false))) = none :=
  rejects_ambiguous host ((includePoint false).thenMap allNat) sortEq _
    (first := first.reindex (includePoint false)) (next := second.reindex (includePoint false))
    (List.mem_map.mpr ⟨first, List.mem_cons_self, rfl⟩)
    (List.mem_map.mpr ⟨second, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩)
    rfl collapse (show (false : Bool) ≠ true from by decide)

end

end NatCubical.Glue.Sections.SignatureResultCatalogueCollapse
