import CubicalSignatureNativeTorusJTransport
import CubicalSignatureNativeGuardedCellCornerKan
import CubicalSignatureNativeRelativeSectionCubes

namespace NatCubical.Glue.Sections.SignatureNativeTorusProtectedFillers

open BoundSides (CubeSub)
open SquareAxes (closeJ swapFresh swap_close swap_close_lift swap_lift_lift)
open SignatureIdentityCompiler (Context)
open SignatureNativePathInputRule (Clock clockGuard)
open SignatureNativeClockEndpoints (clockGuard_iff)
open SignatureNativeTorusCells (Loops CompositeFiller)
open SignatureNativeTorusSquareCubeChart (nameBlock readBlock readBlock_nameBlock nameBlock_restrict
  fuseMap liftExterior_zero liftExterior_succ)
open SignatureNativeGuardedCellCorners (Goal corner precompose)
open SignatureNativeGuardedCellCornerKan (kan)
open SignatureNativePointedChoiceFilling (Cube maps restrict postcompose)
open SignatureNativeGuardedCellFilling (inclusion)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths endpoint applyPaths relativeLower relativeLowerUniform)
open BrownDenominators (UniformFillers)

universe u

noncomputable section

variable {A E : Context.{u}} (over : Map E A)

abbrev Maps := maps Clock.{u} E
abbrev GoalAt := Goal clockGuard.{u} over
abbrev readHorn := relativeLower (corner clockGuard.{u} over)

/-- Move the based loop coordinate into the fixed input of a mapping
    cube, so the original filling coordinate is the exterior path. -/
def nameFill {d : Nat} (value : E.At ((d+1)+1)) : (paths (Maps (E := E))).At d :=
  nameBlock E (n := 1) (d := d+1) (E.restrict value (swapFresh d))

theorem nameFill_restrict {d e : Nat} (value : E.At ((d+1)+1)) (sub : CubeSub d e) :
    restrict (nameFill value) sub.lift = nameFill (E.restrict value sub.lift.lift) := by
  have named := nameBlock_restrict E (n := 1) (d := d+1) (E.restrict value (swapFresh d)) sub.lift
  rw [liftExterior_succ, liftExterior_zero] at named
  refine named.trans (congrArg (nameBlock E (n := 1) (d := e+1)) ?_)
  rw [E.compose, swap_lift_lift, ← E.compose]

theorem nameFill_cap {d : Nat} (value : E.At ((d+1)+1)) (side : Bool) :
    restrict (nameFill value) (CubeSub.close side) = nameBlock E (n := 1) (d := d) (E.restrict value (CubeSub.close side)) := by
  have named := nameBlock_restrict E (n := 1) (d := d+1) (E.restrict value (swapFresh d)) (CubeSub.close side)
  rw [liftExterior_succ, liftExterior_zero] at named
  refine named.trans (congrArg (nameBlock E (n := 1) (d := d)) ?_)
  rw [E.compose, swap_close_lift]

private theorem named_post {d : Nat} (value : E.At (d+1)) :
    (nameBlock E (n := 1) (d := d) value).thenMap over =
      nameBlock A (n := 1) (d := d) (over.apply value) := by
  exact congrArg (fuseMap 1 d).thenMap (nameMap_natural over value)

private theorem named_sides {d : Nat} {old next : E.At ((d+1)+1)}
    (same : ∀ side, E.restrict old (closeJ d side) = E.restrict next (closeJ d side)) :
    (precompose (inclusion clockGuard.{u}) E).apply (nameFill old) =
      (precompose (inclusion clockGuard.{u}) E).apply (nameFill next) := by
  apply Map.equal_of_apply_eq
  rintro e ⟨⟨⟨tick⟩, active⟩, outside⟩
  obtain ⟨side, named⟩ := (clockGuard_iff.{u} tick).mp active
  change (nameFill old).apply (⟨tick⟩, outside) = (nameFill next).apply (⟨tick⟩, outside)
  rw [named]
  induction outside using Quot.ind with
  | mk out =>
    let endpoint : CubeSub 1 e := (CubeSub.close side : CubeSub 1 0).thenDo (Fin.elim0 : CubeSub 0 e)
    have endpointNamed :
        (RelativeMapHomotopy.endPosition side : (representable 1).At e) = Quot.mk CubeEquivalent endpoint := by
      apply Quot.sound
      intro axis assignment
      cases side <;> exact Fin.cases rfl (fun impossible => Fin.elim0 impossible) axis
    rw [endpointNamed]
    have fixed : SignatureNativeUniverseCotensors.join endpoint out = (CubeSub.close side).thenDo out := by
      funext coordinate
      cases side <;> exact Fin.cases rfl (fun _ => rfl) coordinate
    change E.restrict (E.restrict old (swapFresh d)) (SignatureNativeUniverseCotensors.join endpoint out) =
      E.restrict (E.restrict next (swapFresh d)) (SignatureNativeUniverseCotensors.join endpoint out)
    have combine (value : E.At ((d+1)+1)) :
        E.restrict (E.restrict value (swapFresh d)) (SignatureNativeUniverseCotensors.join endpoint out) =
          E.restrict (E.restrict value (closeJ d side)) out := by
      rw [fixed, E.compose, ← cube_compose, swap_close, ← E.compose]
    exact (combine old).trans ((congrArg (fun value => E.restrict value out) (same side)).trans (combine next).symm)

/-- The protected request remembers the actual method cap and both
    original walls, through the entire base trajectory. -/
theorem same_horn {d : Nat} {parameter : A.At d} {loops : Loops over parameter}
    (old next : CompositeFiller loops) :
    (readHorn over).apply (nameFill old.value) = (readHorn over).apply (nameFill next.value) := by
  apply Subtype.ext
  apply Prod.ext
  · exact (nameFill_cap old.value false).trans
      ((congrArg (nameBlock E (n := 1) (d := d)) (old.method.trans next.method.symm)).trans
        (nameFill_cap next.value false).symm)
  · apply Subtype.ext
    apply Prod.ext
    · have post (value : E.At ((d+1)+1)) :
          (nameFill value).thenMap over = nameBlock A (n := 1) (d := d+1) (A.restrict (over.apply value) (swapFresh d)) :=
        (named_post over (E.restrict value (swapFresh d))).trans
          (congrArg (nameBlock A (n := 1) (d := d+1)) (over.natural value (swapFresh d)).symm)
      exact (post old.value).trans
        ((congrArg (fun value => nameBlock A (n := 1) (d := d+1) (A.restrict value (swapFresh d)))
          (old.atBase.trans next.atBase.symm)).trans (post next.value).symm)
    · exact named_sides (fun side => (old.sides side).trans (next.sides side).symm)

/-- Filling the whole line through the relative mapping corner while
    holding the original method fixed has chosen uniform lifts. -/
def hornUniform (choice : Kan Cofibrations.original over) :
    UniformFillers (over := readHorn over) Cofibrations.original :=
  relativeLowerUniform _ (kan clockGuard.{u} over choice)


section Forward

variable {B F : Context.{u}} {target : Map F B} {base : Map A B} (map : FamilyMap over target base)

def postGoal : Map (GoalAt over) (GoalAt target) where
  apply request := ⟨(request.val.1.thenMap base, request.val.2.thenMap map.value),
    Map.equal_of_apply_eq fun point => (map.over (request.val.2.apply point)).trans
      (congrArg base.apply (congrArg (fun name => name.apply point) request.property))⟩
  natural _ _ := Subtype.ext (Prod.ext rfl rfl)

private theorem corner_post :
    (postcompose Clock.{u} map.value).thenMap (corner clockGuard.{u} target) =
      (corner clockGuard.{u} over).thenMap (postGoal over map) :=
  Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext
    (Map.equal_of_apply_eq fun probe => map.over (point.apply probe)) rfl)

abbrev Horn := (endpoint (GoalAt over) false).pullback (corner clockGuard.{u} over)

def postHorn : Map (Horn over) (Horn target) where
  apply request := ⟨((postcompose Clock.{u} map.value).apply request.val.1,
    (applyPaths (postGoal over map)).apply request.val.2), by
      exact ((postGoal over map).natural request.val.2 (CubeSub.close false)).trans
        ((congrArg (postGoal over map).apply request.property).trans
          (congrArg (fun name => name.apply request.val.1) (corner_post over map)).symm)⟩
  natural point sub := Subtype.ext (Prod.ext ((postcompose Clock.{u} map.value).natural point.val.1 sub)
    ((applyPaths (postGoal over map)).natural point.val.2 sub))

/-- Postcomposition carries all horn fillers, preserving the method,
    both prescribed walls, and the full varying exterior base. -/
abbrev postFiller : Map (paths (Maps (E := E))) (paths (Maps (E := F))) :=
  applyPaths (postcompose Clock.{u} map.value)

theorem post_horn :
    (postFiller over map).thenMap (readHorn target) = (readHorn over).thenMap (postHorn over map) :=
  Map.equal_of_apply_eq fun point => Subtype.ext
    (Prod.ext rfl (congrArg (fun name => name.apply point) (corner_post over map)))

theorem post_name {d : Nat} (value : E.At ((d+1)+1)) :
    (postFiller over map).apply (nameFill value) = nameFill (map.value.apply value) :=
  (named_post map.value (E.restrict value (swapFresh d))).trans
    (congrArg (nameBlock F (n := 1) (d := d+1)) (map.value.natural value (swapFresh d)).symm)

end Forward

end
end NatCubical.Glue.Sections.SignatureNativeTorusProtectedFillers
