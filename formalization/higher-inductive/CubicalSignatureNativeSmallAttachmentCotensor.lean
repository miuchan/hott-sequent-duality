import CubicalSignatureNativeSmallAttachmentModels
import CubicalSignatureNativeUniverseCotensorConstant

namespace NatCubical.Glue.Sections.SignatureNativeSmallAttachmentCotensor

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Attachment Model Arrow)
open SignatureNativeUniverseCotensors (cotensor constantFamily constant_preserves)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {arity : Shape P.paths}
  (attached : Attachment arity) (X : Model attached) (rank : Nat)

/-- The whole attachment name is constant in the added cube coordinates. -/
def model : Model attached :=
  ⟨⟨X.old, cotensor X.family rank⟩, X.name.thenFamily (constantFamily X.family rank)⟩

/-- The constant arrow retains all of the original named attachment. -/
def constant : Arrow X (model attached X rank) where
  display := ⟨P.models.id X.old, ⟨(constantFamily X.family rank).value, fun x =>
    ((constantFamily X.family rank).over x).trans
      (congrArg (fun map => map.apply (X.project.apply x)) (arity.change_id X.old).symm)⟩⟩
  reads := (congrArg (fun map => map.thenMap (model attached X rank).name.value)
    (attached.map_id X.old)).symm

private theorem retag_preserves {E F A : Context.{u}} {source : Map E A} {target : Map F A}
    (sourceKan : Kan Cofibrations.original source) (targetKan : Kan Cofibrations.original target)
    {one next : Map A A} (base : one = next) (first : FamilyMap source target one)
    (second : FamilyMap source target next) (same : first.value = second.value)
    (preserves : first.Preserves sourceKan targetKan) : second.Preserves sourceKan targetKan := by
  cases base
  have equal : first = second := FamilyMap.equal_of_value_eq fun point =>
    congrArg (fun map => map.apply point) same
  cases equal
  intro d box allowed
  exact preserves box allowed

theorem constant_kan : (constant attached X rank).display.value.Preserves
    X.family.kan (model attached X rank).family.kan :=
  retag_preserves X.family.kan (model attached X rank).family.kan (arity.change_id X.old).symm
    (constantFamily X.family rank) (constant attached X rank).display.value rfl
    (constant_preserves X.family rank)

end
end NatCubical.Glue.Sections.SignatureNativeSmallAttachmentCotensor
