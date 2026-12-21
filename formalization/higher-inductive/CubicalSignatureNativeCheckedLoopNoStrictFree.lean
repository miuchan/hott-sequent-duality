import CubicalSignatureNativeCheckedLoopDisplays
import CubicalSignatureNativePrefixLoopStrictObstruction

namespace NatCubical.Glue.Sections.SignatureNativeCheckedLoopNoStrictFree

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeCheckedPointedLoop (AdmitsPoint installed)
open SignatureNativeCheckedLoopDisplays (Models underlying readAttachment fromDisplay read_from Commutes fromArrow arrow_reads)
open SignatureNativePrefixLoopAttachment (Loop projection mapAlong)
open SignatureNativePrefixLoopStrictObstruction (InitialOnSmallDisplays no_small_strict_initial)
open SignatureNativePrefixUniverseModels (Arrow)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedDerivedInitiality
  (Initial)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {scope : Scope.{u}}
  (site : Site P.paths scope) (host : Host.{u}) (accepted : AdmitsPoint site host)
  (source : Models site host accepted)

private abbrev seed := (underlying site host accepted source).old
private abbrev base := site.input.space (seed site host accepted source)
private abbrev old := underlying site host accepted source

/-- Strict freeness would require a unique extension over every map
    from the original earlier model to a target's earlier model. -/
def StrictFree : Prop :=
  ∀ (target : Models site host accepted)
    (given : P.models.Hom (seed site host accepted source) (seed site host accepted target)),
    ∃ lift : (installed site host accepted).models.Hom source target,
      lift.old.old.old = given ∧
      ∀ other : (installed site host accepted).models.Hom source target, other.old.old.old = given → other = lift

private theorem along_id :
    site.input.change (P.models.id (seed site host accepted source)) = Map.identityMap (base site host accepted source) :=
  site.input.change_id (seed site host accepted source)

private theorem attachment_id (A : Context.{u}) :
    (mapAlong (Map.identityMap A)).value = Map.identityMap _ := rfl

variable (initial : StrictFree site host accepted source)

include initial in
private theorem tests :
    InitialOnSmallDisplays (old site host accepted source).projection
      (Loop.read (readAttachment site host accepted source)) := by
  intro F requested
  let native : SignatureNativePrefixUniverseModels.Model site.input := ⟨seed site host accepted source, F⟩
  let target := fromDisplay site host accepted native requested
  let ident := P.models.id (seed site host accepted source)
  obtain ⟨move, oldId, unique⟩ := initial target ident
  have atBase : site.input.change move.old.old.old = Map.identityMap (base site host accepted source) :=
    (congrArg (fun f => site.input.change f) oldId).trans (along_id site host accepted source)
  let strict : FamilyMap (old site host accepted source).projection F.family.projection
      (Map.identityMap (base site host accepted source)) :=
    ⟨move.old.old.value.value, fun point => (move.old.old.value.over point).trans
      (congrArg (fun name => name.apply ((old site host accepted source).projection.apply point)) atBase)⟩
  let actual := readAttachment site host accepted source
  have rhs : (mapAlong (site.input.change move.old.old.old)).value.thenMap
      (readAttachment site host accepted target).value = requested.value :=
    (congrArg (fun change => (mapAlong change).value.thenMap (readAttachment site host accepted target).value) atBase).trans
      ((congrArg (fun map => map.thenMap (readAttachment site host accepted target).value) (attachment_id _)).trans
        (congrArg FamilyMap.value (read_from site host accepted native requested)))
  have lift := (arrow_reads site host accepted move).trans rhs
  refine ⟨strict, (congrArg (fun map => map.value.thenMap strict.value) (Loop.name_read actual)).trans lift, ?_⟩
  intro other agrees
  let asArrow : Arrow (underlying site host accepted source) (underlying site host accepted target) :=
    ⟨ident, ⟨other.value, fun point => (other.over point).trans
      (congrArg (fun name => name.apply ((old site host accepted source).projection.apply point))
        (along_id site host accepted source).symm)⟩⟩
  have earlier : Commutes site host accepted asArrow := by
    have readEq := congrArg (fun map => map.value.thenMap other.value) (Loop.name_read actual)
    have exactTarget := congrArg FamilyMap.value (read_from site host accepted native requested)
    have moveId : (mapAlong (site.input.change ident)).value = Map.identityMap _ :=
      (congrArg (fun change => (mapAlong change).value) (along_id site host accepted source)).trans (attachment_id _)
    exact (readEq.symm.trans (agrees.trans exactTarget.symm)).trans
      (congrArg (fun map => map.thenMap (readAttachment site host accepted target).value) moveId).symm
  let otherArrow := fromArrow site host accepted asArrow earlier
  apply FamilyMap.equal_of_value_eq
  intro d point
  exact congrArg (fun arrow => arrow.old.old.value.value.apply point) (unique otherArrow rfl)

include initial in
/-- The closed loop obstruction applies to the actual three-declaration
    model category over every inhabited original arity. -/
theorem no_strict_free {d : Nat} (inhabited : (base site host accepted source).At d) : False :=
  no_small_strict_initial (old site host accepted source).projection (old site host accepted source).family.kan
    (Loop.read (readAttachment site host accepted source)) inhabited (tests site host accepted source initial)

/-- No strictly initial model of the actual checked loop can lie over an
    initial seed with inhabited arity, with these ordinary strict arrows. -/
theorem no_initial_over_initial {d : Nat} (inhabited : (base site host accepted source).At d)
    (seedInitial : Initial (D := P.models) (seed site host accepted source))
    (strictInitial : Initial (D := (installed site host accepted).models) source) : False :=
  no_strict_free site host accepted source
    (fun target given => ⟨strictInitial.arrow target,
      (seedInitial.unique _ _).trans (seedInitial.unique _ given).symm,
      fun other _ => strictInitial.unique target other⟩) inhabited

end
end NatCubical.Glue.Sections.SignatureNativeCheckedLoopNoStrictFree
