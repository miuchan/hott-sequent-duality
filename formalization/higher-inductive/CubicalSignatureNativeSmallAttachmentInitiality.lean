import CubicalSignatureNativeSmallAttachmentCompletion
import CubicalSignatureNativeSmallAttachmentHomotopy
import CubicalSignatureLocalizedInitialCone

namespace NatCubical.Glue.Sections.SignatureNativeSmallAttachmentInitiality

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Attachment Model Arrow Marked category)
open SignatureNativeSmallAttachmentCompletion (candidate completion completionObject completionMap displayed displaySmall
  lift lift_comp lift_seed raw request retraction unit unitOver unit_natural unit_retraction)
open SignatureNativeSmallAttachmentHomotopy (Localized includeMaps JoinedPaths join_of_restriction)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeRelativeKanMappingUniform (nativeContracted)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedDerivedInitiality (Initial)
open GuardedCarrierReflection
open RoofLocalization (Inverse)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {arity : Shape P.paths} (attached : Attachment arity)
  (base : ∀ X : P.models.Obj, Small.{u} (arity.space X))

def retraction_unit_paths (X : Model attached) :
    JoinedPaths attached ((retraction base X).thenDo (unit base X)) (Arrow.id (completionObject base X)) := by
  let T := completionObject base X
  let i := (unit base X).value
  let old := P.models.id X.old
  have overId : T.project.thenMap (arity.change old) = T.project := congrArg T.project.thenMap (arity.change_id X.old)
  let contraction := nativeContracted (displayed X).carrier (displayed T).carrier (base X.old) (displaySmall base X) T.family.kan
  let first := (retraction base X).thenDo (unit base X)
  let next := Arrow.id T
  have reads : i.thenMap first.value = i.thenMap next.value :=
    congrArg (fun map => map.thenMap i) (SignatureNativeSmallAttachmentCompletion.retraction_reads base X)
  exact join_of_restriction attached (source := T) (target := T) old overId i (unitOver base (displayed X) (displaySmall base X))
    contraction X.name.value rfl first next (P.models.id_then _) rfl reads

theorem retraction_unit_localized (X : Model attached) :
    (includeMaps attached).map ((retraction base X).thenDo (unit base X)) =
      (includeMaps attached).map (Arrow.id (completionObject base X)) :=
  (retraction_unit_paths attached base X).localized

def unitInverse (X : Model attached) : Inverse ((includeMaps attached).map (unit base X)) :=
  let Q := includeMaps attached
  ⟨Q.map (retraction base X),
    (Q.map_comp _ _).symm.trans ((congrArg Q.map (unit_retraction base X)).trans (Q.map_id _)),
    (Q.map_comp _ _).symm.trans ((retraction_unit_localized attached base X).trans (Q.map_id _))⟩

variable {X₀ : P.models.Obj} (small : Small.{u} (attached.total X₀))

private abbrev start := candidate (attached := attached) base (X := X₀) small

private def identityLift : Arrow (start attached base small) (completionObject base (start attached base small)) :=
  lift (attached := attached) base (X := X₀) small (Y := start attached base small) (P.models.id X₀)

def lift_identity_paths : JoinedPaths attached (source := start attached base small)
    (target := completionObject base (start attached base small)) (identityLift attached base small)
    (unit base (start attached base small)) := by
  let L := candidate base small
  let T := completionObject base L
  let old := P.models.id X₀
  let i := L.name.value
  have overId : L.project.thenMap (arity.change old) = L.project := congrArg L.project.thenMap (arity.change_id X₀)
  let contraction := nativeContracted (raw attached X₀).carrier (displayed T).carrier (base X₀) small T.family.kan
  let first := identityLift attached base small
  let next := unit base L
  have reads : i.thenMap first.value = i.thenMap next.value :=
    (lift_seed (attached := attached) base (X := X₀) small (Y := L) old).trans
      (congrArg (fun map => map.thenMap next.value)
        (congrArg (fun map => map.thenMap L.name.value) (attached.map_id X₀)))
  exact join_of_restriction attached (source := L) (target := T) old overId i
    (unitOver base (raw attached X₀) small) contraction (Map.identityMap _) rfl first next rfl rfl reads

theorem liftAtIdentity :
    (includeMaps attached).map (identityLift attached base small) =
      (includeMaps attached).map (unit base (start attached base small)) :=
  (lift_identity_paths attached base small).localized

variable (initial : Initial (D := P.models) X₀)

private theorem lift_initial_natural {X Y : Model attached} (f : Arrow X Y) :
    (lift base small (initial.arrow X.old)).thenDo (completionMap base f) = lift base small (initial.arrow Y.old) :=
  (lift_comp base small (initial.arrow X.old) f).trans
    (congrArg (lift base small (Y := Y)) (initial.unique Y.old _))

/-- A small functorial raw attachment over a strict initial earlier
    model gives an initial object in the actual marked localization. -/
def localizedInitial : Initial (D := Localized attached) (candidate base small) :=
  Localization.initialOfReplacement (D := category attached) (fun {_ _} f => Marked attached f) (completion base)
    (unit base) (fun Y => lift base small (initial.arrow Y.old)) (unitInverse attached base)
    (unit_natural base) (lift_initial_natural attached base small initial)
    ((congrArg (fun f => (includeMaps attached).map (lift base small (Y := candidate base small) f))
      ((initial.unique X₀ (P.models.id X₀)).symm)).trans (liftAtIdentity attached base small))

end
end NatCubical.Glue.Sections.SignatureNativeSmallAttachmentInitiality
