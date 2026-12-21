import CubicalSignatureNativeAttachmentAnchoredFactor
import CubicalSignatureNativeKanGraphRightMarking

namespace NatCubical.Glue.Sections.SignatureNativeAttachmentAnchoredFactor

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Attachment Model Arrow Marked)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeKanGraphRightMarking (nativeRightUniform)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {arity : Shape P.paths} {attached : Attachment arity}
  {X Y : Model attached} (f : Arrow X Y) (smallX : Small.{u} X.total) (smallY : Small.{u} Y.total)
  (name : FamilyMap (attached.project X.old) (anchorFamily f smallX smallY).family.projection
    (Map.identityMap (arity.space X.old)))
  (reads : name.value.thenMap (anchorMap f smallX smallY).value = X.name.value)

/-- A marked original arrow has an actually marked preserving right
    leg in the existing graph factorization of the whole attachment. -/
theorem right_marked (covered : Marked attached f) : Marked attached (right f smallX smallY name reads) :=
  ⟨covered.1, ⟨nativeRightUniform f.display.value X.family.kan Y.family.kan smallX smallY (Classical.choice covered.2)⟩⟩

end
end NatCubical.Glue.Sections.SignatureNativeAttachmentAnchoredFactor
