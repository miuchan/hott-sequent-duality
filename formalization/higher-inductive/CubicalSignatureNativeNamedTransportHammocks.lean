import CubicalSignatureNativeDiscreteLineHammocks
import CubicalSignatureNativeNamedTransportComponent

namespace NatCubical.Glue.Sections.SignatureNativeNamedTransportHammocks

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeRawNamedCodeIdentity (Checked)
open SignatureNativeFixedCodeLineTransport (Line Move transportSpan)
open SignatureNativeCodeLineFixedFibre
  (FibreArrow fixedEnds fibreCategory installMove readMove intoFibre fromFibre installMove_marked_iff into_from from_into)
open SignatureNativeNamedTransportComponent
open SignatureNativeDiscreteTransportComponent (ends line_transport)
open SignatureNativeUniverseRoofs (Model)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Inverse)
open GuardedCarrierReflection (mapInverse)
open SignatureSimplicialFibrantReduction (nativeRealization)
open SignatureSimplicialRealization (Simplicial)
open SyntacticCwF.Hammock

universe u

noncomputable section

private abbrev eval := nativeRealization.{u+1}.functor

private def signedMarks {A : Context.{u}} (fixed : Bool → Model A) :
    Marking (SignatureNativeFixedCodeLineTransport.category fixed) where
  weak := SignatureNativeFixedCodeLineHypercovers.marks
  identity := (SignatureNativeFixedCodeLineHypercovers.hypercovers _).identities
  compose := (SignatureNativeFixedCodeLineHypercovers.hypercovers _).composition

private def signedPoint {A : Context.{u}} {fixed : Bool → Model A} (exactEnds : fixed = ends A)
    (twist : Bool) (Y : Line fixed) (detected : ∀ p, Labels.measure exactEnds Y p = twist) :
    Inverse (eval.map (Simplicial.point (mappingSpace (signedMarks fixed) (Labels.chosen exactEnds twist) Y))) := by
  cases exactEnds
  exact SignatureNativeDiscreteLineHammocks.detectedPoint twist _ _ (line_transport twist) detected

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {first last : RawTerm} (checked : Checked host site first last) (old : P.models.Obj)

/-- The original checked arrows in the held fibre keep their original
whole marks, with their old component required to be the identity. -/
def originalFibreMarks : Marking (fibreCategory checked.ends old) where
  weak f := checked.next.Marked f.val
  identity _ := checked.next.identityMarked _
  compose := checked.next.composeMarked

private theorem repack {X Y : Line (fixedEnds checked.ends old)} (f : FibreArrow X Y) :
    installMove (readMove f) = f :=
  Subtype.ext (SignatureNativePrefixCodeLineModels.Arrow.ext
    (SignatureNativePrefixUniverseModels.Arrow.ext f.property.symm rfl))

private theorem intoKeeps {X Y : Line (fixedEnds checked.ends old)} (f : Move (fixedEnds checked.ends old) X Y)
    (mark : (signedMarks (fixedEnds checked.ends old)).weak f) :
    (originalFibreMarks checked old).weak ((intoFibre checked.ends old).map f) :=
  (installMove_marked_iff f).mpr mark

private theorem fromKeeps {X Y : Line (fixedEnds checked.ends old)} (f : FibreArrow X Y)
    (mark : (originalFibreMarks checked old).weak f) :
    (signedMarks (fixedEnds checked.ends old)).weak ((fromFibre checked.ends old).map f) :=
  (installMove_marked_iff (readMove f)).mp ((repack checked old f).symm ▸ mark)

abbrev fromHammock (X Y : Line (fixedEnds checked.ends old)) :=
  mapMappingSpace (signedMarks (fixedEnds checked.ends old)) (fromFibre checked.ends old)
    (fromKeeps checked old) X Y

/-- The exact fixed-fibre and signed presentations compare by a strict
isomorphism on the original reduced hammock simplicial sets. -/
def fromHammockInverse (X Y : Line (fixedEnds checked.ends old)) :
    Inverse (E := Simplicial.category) (fromHammock checked old X Y) :=
  inverseMappingSpace (signedMarks (fixedEnds checked.ends old)) (fromFibre checked.ends old) (fromKeeps checked old)
    (intoFibre checked.ends old) (intoKeeps checked old)
    (from_into checked.ends old) (into_from checked.ends old) X Y

variable (exactEnds : fixedEnds checked.ends old = ends _)

/-- A transport component of the original checked code-identity
declaration has a contractible full reduced marked hammock from its
chosen line. The target is the actual checked model over the held
old model, and the arrows are the actual original vertical arrows. -/
def writtenHammock (twist : Bool) (Y : checked.next.models.Obj) (sameOld : Y.old = old)
    (detected : ∀ point, Labels.measure exactEnds (targetLine checked old Y sameOld) point = twist) :
    Inverse (eval.map (Simplicial.point (mappingSpace (originalFibreMarks checked old)
      (Labels.chosen exactEnds twist) (targetLine checked old Y sameOld)))) := by
  let X := Labels.chosen exactEnds twist
  let T := targetLine checked old Y sameOld
  let read := fromHammock checked old X T
  have reads : read.thenMap (Simplicial.point _) = Simplicial.point _ := rfl
  exact reads ▸ nativeRealization.composed (mapInverse eval (fromHammockInverse checked old X T))
    (signedPoint exactEnds twist T detected)

end
end NatCubical.Glue.Sections.SignatureNativeNamedTransportHammocks
