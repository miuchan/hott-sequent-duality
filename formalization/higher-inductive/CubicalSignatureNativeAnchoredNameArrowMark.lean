import CubicalSignatureNativeCheckedTorusShapeKanBridge
import CubicalSignatureNativeRelativeKanSeedContraction

namespace NatCubical.Glue.Sections.SignatureNativeAnchoredNameArrowMark

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixRelativeMapSpaces (snd tensor)
open SignatureNativeSmallAttachmentModels (Model Arrow Marked)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativePrefixUniverseModels (matchingMap)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeKanLeftLifting (Lifts)
open SignatureNativeCheckedTorusShapeKanBridge (nameArrow nameArrow_marked rawMatch)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} (arity : Shape P.paths) (cell : Context.{u})
  {A X : Model (attachment arity cell)} (original : Arrow A X) (marked : Marked (attachment arity cell) original)
  {E : Context.{u}} (over : Map E (arity.space A.old)) (small : Small.{u} E)
  (chosen : Kan Cofibrations.original over)
  (name : FamilyMap (snd cell (arity.space A.old)) over (Map.identityMap _))
  (left : FamilyMap over X.project (arity.change original.old))
  (readsName : name.value.thenMap left.value = (tensor (Map.identityMap cell) (arity.change original.old)).thenMap
    ((⟨Prod.swap, fun _ _ => rfl⟩ : Map _ _).thenMap X.name.value))

include marked in
/-- Reify a marked leg using the actual source arity Kan and a Kan
    operation for the left matching map itself. Preserve the original
    marked seed without requiring any additional right coordinate. -/
theorem marked_from_seed (insert : Map A.total E) (lift : Lifts insert)
    (matching : Kan Cofibrations.original (rawMatch arity cell A.old over original.old left))
    (reads : insert.thenMap (rawMatch arity cell A.old over original.old left) = matchingMap original.display) :
    Marked (attachment arity cell) (nameArrow arity cell A.old over small chosen name original.old left readsName) :=
  nameArrow_marked arity cell A.old over small chosen name original.old left readsName marked.1
    (SignatureNativeRelativeKanSeedContraction.uniform insert (rawMatch arity cell A.old over original.old left) lift matching
      (reads.symm ▸ Classical.choice marked.2))

end
end NatCubical.Glue.Sections.SignatureNativeAnchoredNameArrowMark
