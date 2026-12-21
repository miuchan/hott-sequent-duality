import CubicalSignatureNativeJointPathRefinements
import CubicalSignatureAlgebraMapPathPostcomposition

namespace NatCubical.Glue.Sections.SignatureNativeJointRefinementConnector

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeJointMappingPathFactorization
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open SignatureNativeRelativeKanSmallness (Small)

universe u

noncomputable section

section Connector

variable {E₀ E₁ P₀ P₁ : Context.{u}} {over₀ : Map E₀ P₀} {over₁ : Map E₁ P₁}
  {pairChange : Map P₀ P₁} (step : FamilyMap over₀ over₁ pairChange)

private def identityMatchingUniform (over : Map E₀ P₀) :
    UniformFillers (over := matchLeft (FamilyMap.identityFamily over)) Cofibrations.original :=
  UniformFillers.retract (larger := Map.identityMap E₀)
    { intoDomain := Map.identityMap E₀
      backDomain := Map.identityMap E₀
      intoBase := (Map.identityMap P₀).pullbackProjection over
      backBase := matchLeft (FamilyMap.identityFamily over)
      intoSquare _ := rfl
      backSquare _ := rfl
      domainCancel _ := rfl
      baseCancel point := Subtype.ext (Prod.ext rfl point.property.symm) }
    (UniformFillers.identity E₀ Cofibrations.original)

abbrev left : FamilyMap ((forget step).thenMap over₀) over₀ (Map.identityMap P₀) :=
  refinedLeft (FamilyMap.identityFamily over₀) step

abbrev right : FamilyMap ((forget step).thenMap over₀) over₁ pairChange := refinedRight step

/-- The connector preserves both already chosen operations over the
    complete endpoint pair, even when the raw edge does not. -/
def connectorKan (kan₀ : Kan Cofibrations.original over₀) (kan₁ : Kan Cofibrations.original over₁) :
    Kan Cofibrations.original ((forget step).thenMap over₀) :=
  simultaneousKan (FamilyMap.identityFamily over₀) step kan₀ kan₁ (identityMatchingUniform over₀)

theorem left_preserves (kan₀ : Kan Cofibrations.original over₀) (kan₁ : Kan Cofibrations.original over₁) :
    (left step).Preserves (connectorKan step kan₀ kan₁) kan₀ :=
  simultaneous_left (FamilyMap.identityFamily over₀) step kan₀ kan₁ (identityMatchingUniform over₀)

theorem right_preserves (kan₀ : Kan Cofibrations.original over₀) (kan₁ : Kan Cofibrations.original over₁) :
    (right step).Preserves (connectorKan step kan₀ kan₁) kan₁ :=
  simultaneous_right (FamilyMap.identityFamily over₀) step kan₀ kan₁ (identityMatchingUniform over₀)

/-- The connector has a Kan operation to the joint request over its
    complete fixed endpoint pair. -/
def restrictedJointKan (kan₁ : Kan Cofibrations.original over₁) :
    Kan Cofibrations.original (originalJoint (left step) (right step)) :=
  ((show joint (FamilyMap.identityFamily over₀) step = originalJoint (left step) (right step) from rfl) ▸
    jointKan (FamilyMap.identityFamily over₀) step (identityMatchingUniform over₀) kan₁)

/-- In the restricted joint target, agreement of both value maps
    already entails agreement of the whole request. The first value
    recovers the common endpoint-pair coordinate. -/
theorem restricted_named_eq {N : Context.{u}} (before after : Map N (Apex step))
    (sameLeft : before.thenMap (left step).value = after.thenMap (left step).value)
    (sameRight : before.thenMap (right step).value = after.thenMap (right step).value) :
    before.thenMap (originalJoint (left step) (right step)) =
      after.thenMap (originalJoint (left step) (right step)) :=
  Map.equal_of_apply_eq fun point =>
    let first := congrArg (fun map : Map N E₀ => map.apply point) sameLeft
    let next := congrArg (fun map : Map N E₁ => map.apply point) sameRight
    let pair := congrArg over₀.apply first
    Subtype.ext (Prod.ext (Subtype.ext (Prod.ext next pair)) (Subtype.ext (Prod.ext first pair)))

def left_uniform (kan₁ : Kan Cofibrations.original over₁) :
    UniformFillers (over := (left step).value) Cofibrations.original :=
  forgetUniform step kan₁

theorem connector_small (small₀ : Small.{u} E₀) (small₁ : Small.{u} E₁) : Small.{u} (Apex step) :=
  apexSmall step small₀ small₁

variable {N : Context.{u}} (start : Map N E₀)
  (track : RelativeMapHomotopy (start.thenMap (over₀.thenMap pairChange)) over₁)
  (starts : (track.atEnd false).value = start.thenMap step.value)

/-- A named line over the entire matching pair determines a strict
    constructor name in the connector apex. -/
def connectorName : Map N (Apex step) where
  apply point := ⟨(start.apply point, track.line point), Subtype.ext (Prod.ext
    (congrArg (fun map => map.apply point) starts) (track.lineAt point))⟩
  natural point sub := Subtype.ext (Prod.ext (start.natural point sub) (track.natural point sub))

theorem name_left : (connectorName step start track starts).thenMap (left step).value = start := rfl

theorem name_right : (connectorName step start track starts).thenMap (right step).value =
    (track.atEnd true).value := rfl

end Connector

section Total

variable {E₀ E₁ P₀ P₁ Q₀ Q₁ : Context.{u}} {over₀ : Map E₀ P₀} {over₁ : Map E₁ P₁}
  {index₀ : Map P₀ Q₀} {index₁ : Map P₁ Q₁} {base : Map Q₀ Q₁}
  (pairChange : FamilyMap index₀ index₁ base) (step : FamilyMap over₀ over₁ pairChange.value)

def leftTotal : FamilyMap (((forget step).thenMap over₀).thenMap index₀) (over₀.thenMap index₀) (Map.identityMap Q₀) :=
  DependentSum.changeFamily (FamilyMap.identityFamily index₀) (left step)

def rightTotal : FamilyMap (((forget step).thenMap over₀).thenMap index₀) (over₁.thenMap index₁) base :=
  DependentSum.changeFamily pairChange (right step)

variable (kan₀ : Kan Cofibrations.original over₀) (kan₁ : Kan Cofibrations.original over₁)
  (outer₀ : Kan Cofibrations.original index₀) (outer₁ : Kan Cofibrations.original index₁)

def totalKan : Kan Cofibrations.original (((forget step).thenMap over₀).thenMap index₀) :=
  DependentSum.composedKan outer₀ (connectorKan step kan₀ kan₁)

theorem leftTotal_preserves :
    (leftTotal pairChange step).Preserves (totalKan pairChange step kan₀ kan₁ outer₀)
      (DependentSum.composedKan outer₀ kan₀) :=
  DependentSum.change_preserves (FamilyMap.identityFamily index₀) (left step) (FamilyMap.identity_preserves outer₀) (left_preserves step kan₀ kan₁)

theorem rightTotal_preserves (outer : pairChange.Preserves outer₀ outer₁) :
    (rightTotal pairChange step).Preserves (totalKan pairChange step kan₀ kan₁ outer₀)
      (DependentSum.composedKan outer₁ kan₁) :=
  DependentSum.change_preserves pairChange (right step) outer (right_preserves step kan₀ kan₁)

end Total

section Names

variable {E₀ E₁ P₀ P₁ N₀ N₁ : Context.{u}} {over₀ : Map E₀ P₀} {over₁ : Map E₁ P₁}
  {pairChange : Map P₀ P₁} (step : FamilyMap over₀ over₁ pairChange)
  (arity : Map N₀ N₁) (raw₀ : Map N₀ E₀) (raw₁ : Map N₁ E₁)
  (raw_eq : raw₀.thenMap step.value = arity.thenMap raw₁)
  (move₀ : RelativeMapHomotopy (raw₀.thenMap over₀) over₀) (move₁ : RelativeMapHomotopy (raw₁.thenMap over₁) over₁)
  (start₀ : (move₀.atEnd false).value = raw₀) (start₁ : (move₁.atEnd false).value = raw₁)

private def rebase {first next : Map N₀ P₁} (same : first = next) (path : RelativeMapHomotopy first over₁) :
    RelativeMapHomotopy next over₁ where
  line := path.line
  lineAt point := (path.lineAt point).trans (congrArg (fun map => P₁.restrict (map.apply point) CubeSub.weaken) same)
  natural := path.natural

include raw_eq in
private theorem raw_base :
    arity.thenMap (raw₁.thenMap over₁) = (raw₀.thenMap over₀).thenMap pairChange :=
  Map.equal_of_apply_eq (fun point =>
    (congrArg (fun map : Map N₀ E₁ => over₁.apply (map.apply point)) raw_eq).symm.trans (step.over (raw₀.apply point)))

private def transported := RelativeMapHomotopy.postcomposePath step move₀

private def along := rebase (raw_base step arity raw₀ raw₁ raw_eq) (move₁.precompose arity)

include start₀ start₁ in
private theorem joins : (transported step raw₀ move₀).reverse.atEnd true =
    (along step arity raw₀ raw₁ raw_eq move₁).atEnd false := by
  apply FamilyMap.equal_of_value_eq
  intro d point
  exact ((transported step raw₀ move₀).reverse_end point true).trans
    ((congrArg (fun map => map.value.apply point) (RelativeMapHomotopy.postcomposePath_end step move₀ false)).trans
      ((congrArg (fun map => step.value.apply (map.apply point)) start₀).trans
        ((congrArg (fun map => map.apply point) raw_eq).trans
          (congrArg (fun map => map.apply (arity.apply point)) start₁).symm)))

private theorem selected_base :
    (raw₀.thenMap over₀).thenMap pairChange = (move₀.atEnd true).value.thenMap (over₀.thenMap pairChange) :=
  Map.equal_of_apply_eq fun point => congrArg pairChange.apply ((move₀.atEnd true).over point).symm

variable (kan₁ : Kan Cofibrations.original over₁)

/-- Compose the reverse of the first normalization, after transporting
    it along the raw edge, with the second normalization. The composite
    is over the entire endpoint pair and preserves exterior restriction. -/
def normalizationTrack : RelativeMapHomotopy ((move₀.atEnd true).value.thenMap (over₀.thenMap pairChange)) over₁ :=
  rebase (selected_base raw₀ move₀)
    (RelativeMapHomotopy.concatenate kan₁ (transported step raw₀ move₀).reverse
      (along step arity raw₀ raw₁ raw_eq move₁) (joins step arity raw₀ raw₁ raw_eq move₀ move₁ start₀ start₁))

theorem normalizationTrack_start :
    ((normalizationTrack step arity raw₀ raw₁ raw_eq move₀ move₁ start₀ start₁ kan₁).atEnd false).value =
      (move₀.atEnd true).value.thenMap step.value := by
  let first := transported step raw₀ move₀
  let next := along step arity raw₀ raw₁ raw_eq move₁
  let joined := joins step arity raw₀ raw₁ raw_eq move₀ move₁ start₀ start₁
  apply Map.equal_of_apply_eq
  intro d point
  exact (congrArg (fun map => map.value.apply point) (RelativeMapHomotopy.concatenate_left kan₁ first.reverse next joined)).trans
    ((first.reverse_end point false).trans
      (congrArg (fun map => map.value.apply point) (RelativeMapHomotopy.postcomposePath_end step move₀ true)))

theorem normalizationTrack_end :
    ((normalizationTrack step arity raw₀ raw₁ raw_eq move₀ move₁ start₀ start₁ kan₁).atEnd true).value =
      arity.thenMap (move₁.atEnd true).value :=
  congrArg FamilyMap.value (RelativeMapHomotopy.concatenate_right kan₁ (transported step raw₀ move₀).reverse
    (along step arity raw₀ raw₁ raw_eq move₁) (joins step arity raw₀ raw₁ raw_eq move₀ move₁ start₀ start₁))

def normalizedName : Map N₀ (Apex step) :=
  connectorName step (move₀.atEnd true).value (normalizationTrack step arity raw₀ raw₁ raw_eq move₀ move₁ start₀ start₁ kan₁)
    (normalizationTrack_start step arity raw₀ raw₁ raw_eq move₀ move₁ start₀ start₁ kan₁)

theorem normalizedName_left :
    (normalizedName step arity raw₀ raw₁ raw_eq move₀ move₁ start₀ start₁ kan₁).thenMap (left step).value =
      (move₀.atEnd true).value := rfl

theorem normalizedName_right :
    (normalizedName step arity raw₀ raw₁ raw_eq move₀ move₁ start₀ start₁ kan₁).thenMap (right step).value =
      arity.thenMap (move₁.atEnd true).value :=
  normalizationTrack_end step arity raw₀ raw₁ raw_eq move₀ move₁ start₀ start₁ kan₁

end Names

end
end NatCubical.Glue.Sections.SignatureNativeJointRefinementConnector
