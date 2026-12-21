import CubicalSignatureNativeCheckedTorusPhysicalMotion
import CubicalSignatureNativeSmallAttachmentPhysicalRefinement
import CubicalSignatureNativeCheckedTorusPathGraph
import CubicalSignatureNativeSmallAttachmentStationaryRoofReading

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusPhysicalReplacement

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeSmallAttachmentModels (Arrow Marked category)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentMovingRoofs (StationaryRefinement roof)
open SignatureNativeSmallAttachmentPhysicalMotion (reifiedMotion)
open SignatureNativeSmallAttachmentPhysicalRefinement (ReifiedMotion)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeCheckedTorusPathGraph (graphArrow graph_leftLeg graph_rightLeg)
open SignatureNativeCheckedTorusPathReification (leftLeg rightLeg)
open SignatureNativeCheckedTorusPhysicalMotion (left_chart right_chart)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open OperationalHypercovers (Cocycle)
open GuardedCarrierReflection

universe u x y

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  {S : SortCategory.{x,y}} (select : Functor S (category (attachment site.input Globular.{u})))
  {X Y : S.Obj}

private abbrev attached := attachment site.input Globular.{u}

variable
  (R : Cocycle (D := category (attached site)) (Marked (attached site)) (select.obj X) (select.obj Y))
  (smallR : Small.{u} R.apex.total) (smallY : Small.{u} (select.obj Y).total)
  (M : ReifiedMotion site.input Globular.{u} R)
  (chosen : S.Obj) (reads : M.upper.apex = select.obj chosen)

private theorem left_exact :
    M.left.start = leftLeg site R.left R.right R.cover smallR smallY :=
  Arrow.ext M.left_old (M.left_map.trans (left_chart site R smallR smallY).symm)

private theorem right_exact :
    M.right.start = rightLeg site R.left R.right R.cover smallR smallY :=
  Arrow.ext M.right_old (M.right_map.trans (right_chart site R smallR smallY).symm)

/-- The original strict path graph and the physical stationary motion
    produce a stationary replacement with the same selected upper name. -/
def replacement : StationaryRefinement select R where
  moving := reifiedMotion site.input Globular.{u} R M.small M.line M.starts
  left := M.left
  right := M.right
  cover := M.mark
  graph :=
    let into := graphArrow site R.left R.right R.cover smallR smallY
    ⟨into, (congrArg into.thenDo (left_exact site select R smallR smallY M)).trans
      (graph_leftLeg site R.left R.right R.cover smallR smallY),
      (congrArg into.thenDo (right_exact site select R smallR smallY M)).trans
        (graph_rightLeg site R.left R.right R.cover smallR smallY)⟩
  apex := chosen
  reads := reads

/-- The stationary replacement and the reified physical motion have
    exactly the same upper roof. -/
theorem upper_reads :
    let moved := replacement site select R smallR smallY M chosen reads
    M.upper = roof moved.left moved.right moved.cover true := rfl

include smallR smallY chosen reads in
/-- The reified upper roof represents the original geometric
    fraction, before choosing its recorded lift. -/
theorem upper_represents :
    Localization.fraction (D := category (attached site)) (Marked (attached site)) M.upper =
      Localization.fraction (D := category (attached site)) (Marked (attached site)) R :=
  (congrArg (Localization.fraction (D := category (attached site)) (Marked (attached site)))
    (upper_reads site select R smallR smallY M chosen reads)).trans
    (SignatureNativeSmallAttachmentStationaryRoofReading.upper_fraction select
      (replacement site select R smallR smallY M chosen reads))

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusPhysicalReplacement
