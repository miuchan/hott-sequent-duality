import CubicalSignatureNativePrefixPointwiseMovingPath
import CubicalSignatureNativeSmallAttachmentPrefix

namespace NatCubical.Glue.Sections.SignatureNativeAttachmentPointwiseMovingPath

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Attachment Model Arrow Marked)
open SignatureNativeSmallAttachmentPrefixPaths (Motion)
open SignatureNativePrefixUniverseModels (matchingMap)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {arity : Shape P.paths} {attached : Attachment arity}
  {X Y : Model attached} (f : Arrow X Y) (motion : Motion attached)
  (keeps : f.display.value.Preserves X.family.kan Y.family.kan)

private abbrev stock := SignatureNativeSmallAttachmentPrefixPaths.apex f motion

/-- Keep the entire original moving attachment name while choosing
    composition simultaneously on the source and target whole path. -/
def model : Model attached := ⟨SignatureNativePrefixPointwiseMovingPath.model f.display keeps, (stock f motion).name⟩

private abbrev oldLeft := SignatureNativeSmallAttachmentPrefixPaths.left f motion
private abbrev oldRight := SignatureNativeSmallAttachmentPrefixPaths.right f motion
private abbrev oldGraph := SignatureNativeSmallAttachmentPrefixPaths.graph f motion

/-- The left projection has its original pointwise value and strict name reads. -/
def left : Arrow (model f motion keeps) X :=
  ⟨⟨(oldLeft f motion).old, (oldLeft f motion).display.value⟩, (oldLeft f motion).reads⟩

/-- The upper evaluation has its original pointwise value and strict name reads. -/
def right : Arrow (model f motion keeps) Y :=
  ⟨⟨(oldRight f motion).old, (oldRight f motion).display.value⟩, (oldRight f motion).reads⟩

/-- The original constant graph into the moving path retains the entire name. -/
def graph : Arrow X (model f motion keeps) :=
  ⟨⟨(oldGraph f motion).old, (oldGraph f motion).display.value⟩, (oldGraph f motion).reads⟩

theorem left_preserves : (left f motion keeps).display.value.Preserves (model f motion keeps).family.kan X.family.kan :=
  SignatureNativePrefixPointwiseMovingPath.left_preserves f.display keeps

theorem right_preserves : (right f motion keeps).display.value.Preserves (model f motion keeps).family.kan Y.family.kan :=
  SignatureNativePrefixPointwiseMovingPath.right_preserves f.display keeps

theorem graph_preserves : (graph f motion keeps).display.value.Preserves X.family.kan (model f motion keeps).family.kan :=
  SignatureNativePrefixPointwiseMovingPath.graph_preserves f.display keeps

theorem graph_left : (graph f motion keeps).thenDo (left f motion keeps) = Arrow.id X :=
  (SignatureNativeSmallAttachmentPrefixPaths.pathsOver attached motion f).graph_left

theorem graph_right : (graph f motion keeps).thenDo (right f motion keeps) = f :=
  (SignatureNativeSmallAttachmentPrefixPaths.pathsOver attached motion f).graph_right

/-- The old lower matching map stays a uniform cover. -/
theorem left_marked : Marked attached (left f motion keeps) :=
  (SignatureNativeSmallAttachmentPrefix.extend attached motion).leftMarked f

/-- Upper matching fibrancy is inherited on the unchanged displayed map. -/
abbrev right_fibration : P.Fibration (right f motion keeps).old ×
    Kan Cofibrations.original (matchingMap (right f motion keeps).display) :=
  (SignatureNativeSmallAttachmentPrefix.extend attached motion).rightFib f

end
end NatCubical.Glue.Sections.SignatureNativeAttachmentPointwiseMovingPath
