import CubicalSignatureNativeCheckedTorusSelectedAnchorFills

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusSelectedAnchorFills

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusSelectedName (ChecksJ)
open SignatureNativeSmallAttachmentModels (Model Arrow)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeTorusRecordedModels (Globular)

universe u

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)
  {A B : Model (attachment site.input Globular.{u})}
  (first : ChecksJ site host converts A) (next : ChecksJ site host converts B) (f : Arrow A B)
  (order : Bool) {d : Nat} (point : (parameter site host converts first).At d)

include next in
/-- Restrict a preserved full original J response to its composition output. -/
theorem known_compose : f.value.apply (A.family.kan.compose (request site host converts first order point)
      (allowed site host converts first order point)) =
    B.family.kan.compose (f.display.value.mapBox (request site host converts first order point))
      (allowed site host converts first order point) := by
  let box := request site host converts first order point
  let ok := allowed site host converts first order point
  let endFace := BoundSides.CubeSub.close (d := (d+1)+1) true
  exact (congrArg f.value.apply (A.family.kan.cchmFilling.upper box ok).symm).trans
    ((f.value.natural (A.family.kan.cchmFilling.fill box ok) endFace).symm.trans
      ((congrArg (fun cube => B.total.restrict cube endFace) (known site host converts first next f order point)).trans
        (B.family.kan.cchmFilling.upper (f.display.value.mapBox box) ok)))

end NatCubical.Glue.Sections.SignatureNativeCheckedTorusSelectedAnchorFills
