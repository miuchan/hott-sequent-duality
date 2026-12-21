import CubicalSignatureNativeExpandedFreeSeedIdentity
import CubicalSignatureNativePrefixCellAttachment

namespace NatCubical.Glue.Sections.SignatureNativeExpandedPointModel

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativeEmptySeedContinuationExample (head site)
open SignatureNativeCheckedGuardedTelescope (rule installed)
open SignatureNativeGuardedAttachmentCandidates (attachment)
open SignatureNativeSmallAttachmentModels (Model Arrow)
open SignatureNativeGuardedCellCorners (onePoint)
open SignatureNativePrefixGuardedCellAttachment (oldLeg newLeg includeGuard guardValue)
open SignatureNativePrefixCellAttachment (descend descend_cell ext)
open SignatureNativeSmallAttachmentPrefix (selectedCell)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

universe u

noncomputable section

variable {B : Context.{u}} (P : Prefix B) (host : Host.{u})

private abbrev checked := head P host
abbrev pointRule := rule (checked P host)
abbrev pointAttachment := attachment (pointRule P host)
abbrev Pointed := Model (pointAttachment P host)

abbrev Display := SignatureNativePrefixUniverseModels.Model (checked P host).result
abbrev Member (X : Display P host) :=
  FamilyMap (Map.identityMap (onePoint.{u+1})) X.projection (Map.identityMap (onePoint.{u+1}))

def point (X : Pointed P host) : Member P host X.display where
  value := (newLeg (pointRule P host) X.old).thenMap X.name.value
  over probe := X.name.over ((newLeg (pointRule P host) X.old).apply probe)

variable (X : Display P host) (p : Member P host X)

private def fromSeed : Map ((checked P host).seed.family X.old).family.total X.total :=
  ⟨fun probe => probe.2.elim, fun probe _ => probe.2.elim⟩

private theorem agrees :
    (guardValue (pointRule P host) X.old).thenMap (fromSeed P host X) =
      (includeGuard (pointRule P host) X.old).thenMap p.value :=
  Map.equal_of_apply_eq fun probe => (Extent.empty_elim probe.property).elim

/-- An arbitrary pointed small display is realized by the actual
    checked point attachment. Its old interpreted seed remains empty. -/
def fromPoint : Pointed P host where
  display := X
  name := ⟨descend (includeGuard (pointRule P host) X.old) (guardValue (pointRule P host) X.old)
    (fromSeed P host X) p.value (agrees P host X p), by
      intro d probe
      induction probe using Quot.ind with
      | mk point =>
        cases point with
        | inl old => exact old.2.elim
        | inr fresh => exact p.over fresh⟩

theorem from_reads : point P host (fromPoint P host X p) = p :=
  FamilyMap.equal_of_value_eq fun _ => rfl

theorem from_original (X : Pointed P host) : fromPoint P host X.display (point P host X) = X := by
  have same : (fromPoint P host X.display (point P host X)).name = X.name := by
    apply FamilyMap.equal_of_value_eq
    have values : (fromPoint P host X.display (point P host X)).name.value = X.name.value := by
      apply SignatureNativePrefixCellAttachment.ext (includeGuard (pointRule P host) X.old) (guardValue (pointRule P host) X.old)
      · exact Map.equal_of_apply_eq fun probe => probe.2.elim
      · rfl
    exact fun _ probe => congrArg (fun map => map.apply probe) values
  exact congrArg (Model.mk X.display) same

/-- For the actual attachment models, an underlying arrow preserves
    the entire original name exactly when it preserves its chosen point. -/
theorem preserves_iff {A Z : Pointed P host} (f : SignatureNativePrefixUniverseModels.Arrow A.display Z.display) :
    (A.name.value.thenMap f.value.value = ((pointAttachment P host).map f.old).value.thenMap Z.name.value) ↔
    ((point P host A).value.thenMap f.value.value =
      ((pointRule P host).input.change f.old).thenMap (point P host Z).value) := by
  have exactCell := (SignatureNativeGuardedAttachmentShapes.cell (pointRule P host)).natural f.old
  constructor
  · intro agrees
    exact (congrArg (newLeg (pointRule P host) A.old).thenMap agrees).trans
      (congrArg (fun map => map.thenMap Z.name.value) exactCell)
  · intro agrees
    apply SignatureNativePrefixCellAttachment.ext (includeGuard (pointRule P host) A.old) (guardValue (pointRule P host) A.old)
    · exact Map.equal_of_apply_eq fun probe => probe.2.elim
    · exact agrees.trans (congrArg (fun map => map.thenMap Z.name.value) exactCell).symm

end
end NatCubical.Glue.Sections.SignatureNativeExpandedPointModel
