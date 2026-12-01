import CubicalFibrantReindexIso
import CubicalRussellUaComposite

namespace NatCubical.Glue.Sections

open BoundSides (CubeSub)

universe u v w

namespace FibrantIso

variable {base : Presheaf.{w}} {source target : Fibrant.{w,u} base} (comparison : FibrantIso source target)

def presentation : FamilyMap.Presentation target.family.projection source.family.projection :=
  ⟨comparison.forward, comparison.backward, comparison.backward_forward, comparison.forward_backward⟩

def identity (type : Fibrant.{w,u} base) : FibrantIso type type where
  forward := FamilyMap.identityFamily type.family.projection
  backward := FamilyMap.identityFamily type.family.projection
  backward_forward _ := rfl
  forward_backward _ := rfl
  forward_preserves := FamilyMap.identity_preserves type.kan
  backward_preserves := FamilyMap.identity_preserves type.kan

def thenIso {final : Fibrant.{w,u} base} (next : FibrantIso target final) : FibrantIso source final where
  forward := comparison.forward.thenFamily next.forward
  backward := next.backward.thenFamily comparison.backward
  backward_forward member :=
    (congrArg comparison.backward.value.apply (next.backward_forward (comparison.forward.value.apply member))).trans
      (comparison.backward_forward member)
  forward_backward member :=
    (congrArg next.forward.value.apply (comparison.forward_backward (next.backward.value.apply member))).trans
      (next.forward_backward member)
  forward_preserves := FamilyMap.Preserves.thenFamily comparison.forward_preserves next.forward_preserves
  backward_preserves := FamilyMap.Preserves.thenFamily next.backward_preserves comparison.backward_preserves

section Pull

variable {base localContext : Presheaf.{0}} {source target : Fibrant.{0,u} base}
variable (comparison : FibrantIso source target) (change : Map localContext base)

/-- Pullback of the two inverse preserving maps along any parameter map. -/
def reindex : FibrantIso (source.reindex change) (target.reindex change) :=
  Fibrant.reindexIso ((source.family.reindexFamilyMap change).thenFamily comparison.forward)
    ((source.family.reindexLift change).thenLift comparison.presentation.exactLift)
    (FamilyMap.Preserves.thenFamily (source.reindex_preserves change) comparison.forward_preserves)

theorem reindex_forward_project {d : Nat} (member : (source.reindex change).family.total.At d) :
    (target.family.reindexFamilyMap change).value.apply ((comparison.reindex change).forward.value.apply member) =
    comparison.forward.value.apply ((source.family.reindexFamilyMap change).value.apply member) :=
  Fibrant.reindexIso_forward_project ((source.family.reindexFamilyMap change).thenFamily comparison.forward)
    ((source.family.reindexLift change).thenLift comparison.presentation.exactLift)
    (FamilyMap.Preserves.thenFamily (source.reindex_preserves change) comparison.forward_preserves) member

private theorem second_member {I : Type} {F : I → Type u}
    {before after : Sigma F} (equals : before = after) : HEq before.2 after.2 := by
  subst after
  rfl

/-- The literal fibre transports of a relative isomorphism agree after
    projection along every actual base change. -/
theorem onFibre_pull_heq {d : Nat} (outside : base.At d) (inside : localContext.At d)
    (sites : outside = change.apply inside)
    (before : source.family.fibre outside) (after : (source.reindex change).family.fibre inside)
    (members : HEq before after) :
    HEq (onFibre comparison.forward outside before) (onFibre (comparison.reindex change).forward inside after) := by
  have projected : (⟨outside, before⟩ : source.family.total.At d) =
      (source.family.reindexFamilyMap change).value.apply ⟨inside, after⟩ :=
    Sigma.ext sites members
  exact (second_member (onFibre_total comparison.forward outside before)).trans
    ((second_member (congrArg comparison.forward.value.apply projected)).trans
      ((second_member (comparison.reindex_forward_project change ⟨inside, after⟩)).symm.trans
        (second_member (onFibre_total (comparison.reindex change).forward inside after)).symm))

end Pull
end FibrantIso

namespace Russell.IsoPath

variable {d e : Nat} {A B : RussellCode.{u} d}
variable (comparison : FibrantIso A B) (sub : CubeSub d e)

abbrev pulledA := russellUniverse.restrict A sub
abbrev pulledB := russellUniverse.restrict B sub
abbrev pulledIso := comparison.reindex (cubeMap sub)

private theorem zeroAt_pull {f : Nat} (site : (representable (e+1)).At f) :
    zeroAt ((cubeMap sub.lift).apply site) = zeroAt site := by
  induction site using Quot.ind with
  | mk actual => rfl

private theorem raw_pull : (uaBase B).reindex (cubeMap sub.lift) = uaBase (pulledB (B := B) sub) :=
  UaReindex.base_pull sub B

private def rawCompare :
    FamilyMap (uaBase (pulledB (B := B) sub)).family.projection (uaBase B).family.projection (cubeMap sub.lift) :=
  (uaBase B).family.realizedMap (cubeMap sub.lift) (congrArg Fibrant.family (raw_pull (B := B) sub))

private theorem rawCompare_preserves :
    (rawCompare (B := B) sub).Preserves (uaBase (pulledB (B := B) sub)).kan (uaBase B).kan :=
  (uaBase B).realized_preserves (cubeMap sub.lift) (raw_pull (B := B) sub).symm

private theorem cast_heq {X Y : Type u} (same : X = Y) (value : X) :
    HEq (cast same value) value := by
  subst Y
  rfl

theorem fibre_if_true {d f : Nat} {A B : RussellCode.{u} d}
    (site : (representable (d+1)).At f) (active : zeroAt site = true) :
    fibre (A := A) (B := B) site = A.family.fibre ((uaExterior d).apply site) := by
  unfold fibre
  rw [ite_eq_left active]

theorem fibre_if_false {d f : Nat} {A B : RussellCode.{u} d}
    (site : (representable (d+1)).At f) (inactive : zeroAt site ≠ true) :
    fibre (A := A) (B := B) site = B.family.fibre ((uaExterior d).apply site) := by
  unfold fibre
  rw [ite_eq_right inactive]

theorem encode_true {d f : Nat} {A B : RussellCode.{u} d} (comparison : FibrantIso A B)
    (site : (representable (d+1)).At f) (active : zeroAt site = true) (value : fibre (A := A) (B := B) site) :
    encodeAt comparison site value = FibrantIso.onFibre comparison.forward ((uaExterior d).apply site)
      (cast (fibre_if_true site active) value) := by
  unfold encodeAt
  rw [dite_eq_left active]

theorem encode_false {d f : Nat} {A B : RussellCode.{u} d} (comparison : FibrantIso A B)
    (site : (representable (d+1)).At f) (inactive : zeroAt site ≠ true) (value : fibre (A := A) (B := B) site) :
    encodeAt comparison site value = cast (fibre_if_false site inactive) value := by
  unfold encodeAt
  rw [dite_eq_right inactive]

/-- IsoPath has literal exterior reindexing for any signed substitution,
    since its boolean test, fibre presentation and selected Kan operation
    all commute with the unchanged path variable. -/
theorem code_pull :
    russellUniverse.restrict (code comparison) sub.lift = code (pulledIso comparison sub) := by
  refine Fibrant.reindex_equal_of_presentations (cubeMap sub.lift) (displayed comparison)
    (displayed (pulledIso comparison sub)) (presentation comparison) (presentation (pulledIso comparison sub))
    (uaBase B).kan (uaBase (pulledB (B := B) sub)).kan (rawCompare (B := B) sub) (rawCompare_preserves (B := B) sub) ?_ ?_
  · intro f site
    let moved := (cubeMap sub.lift).apply site
    have sites : (uaExterior d).apply moved = (cubeMap sub).apply ((uaExterior e).apply site) :=
      congrArg (fun map => map.apply site) (UaReindex.drop_square sub)
    by_cases yes : zeroAt site = true
    · exact (fibre_if_true moved ((zeroAt_pull sub site).trans yes)).trans
        ((congrArg A.family.fibre sites).trans (fibre_if_true (A := pulledA (A := A) sub) (B := pulledB (B := B) sub) site yes).symm)
    · exact (fibre_if_false moved (fun hit => yes ((zeroAt_pull sub site).symm.trans hit))).trans
        ((congrArg B.family.fibre sites).trans (fibre_if_false (A := pulledA (A := A) sub) (B := pulledB (B := B) sub) site yes).symm)
  · intro f site before after agree
    let moved := (cubeMap sub.lift).apply site
    have sites : (uaExterior d).apply moved = (cubeMap sub).apply ((uaExterior e).apply site) :=
      congrArg (fun map => map.apply site) (UaReindex.drop_square sub)
    refine Sigma.ext ?_ ?_
    · exact ((rawCompare (B := B) sub).over ⟨site, encodeAt (pulledIso comparison sub) site after⟩).symm
    · refine HEq.trans ?_ ((uaBase B).family.realizedMap_value (cubeMap sub.lift)
        (congrArg Fibrant.family (raw_pull (B := B) sub)) ⟨site, encodeAt (pulledIso comparison sub) site after⟩).symm
      by_cases yes : zeroAt site = true
      · let active := (zeroAt_pull sub site).trans yes
        let first := cast (fibre_if_true (A := A) (B := B) moved active) before
        let next := cast (fibre_if_true (A := pulledA (A := A) sub) (B := pulledB (B := B) sub) site yes) after
        exact (heq_of_eq (encode_true comparison moved active before)).trans
          ((comparison.onFibre_pull_heq (cubeMap sub) _ _ sites first next
            ((cast_heq _ _).trans (agree.trans (cast_heq _ _).symm))).trans
              (heq_of_eq (encode_true (pulledIso comparison sub) site yes after)).symm)
      · let outside := fun hit => yes ((zeroAt_pull sub site).symm.trans hit)
        exact (heq_of_eq (encode_false comparison moved outside before)).trans
          ((cast_heq _ _).trans (agree.trans ((cast_heq _ after).symm.trans
              (heq_of_eq (encode_false (pulledIso comparison sub) site yes after)).symm)))

end Russell.IsoPath
end NatCubical.Glue.Sections
