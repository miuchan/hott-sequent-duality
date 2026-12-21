import CubicalSignatureNativeCheckedTorusPhysicalReplacement
import CubicalSignatureNativeCheckedTorusRoofReindex
import CubicalSignatureNativeFullGuardedJSmallness

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusPhysicalFullAssembly

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel)
open SignatureNativeCheckedTorusRecordedGlobal (global)
open SignatureNativeCheckedTorusRoofReindex (replace_native)
open SignatureNativeCheckedTorusFifthRoofCriterion (RoofReplacement intoImage_full)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeSmallAttachmentModels (Marked category)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentMovingRoofs (StationaryRefinement StationaryReplacement)
open SignatureNativeSmallAttachmentPhysicalRefinement (ReifiedMotion)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeFullGuardedJSmallness (displayedSmall)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers (Cocycle)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

private abbrev named := @global K P scope site host converts
private abbrev D := @diagram K P scope site host converts
private abbrev shape := attachment site.input Globular.{u}

abbrev GeometricRoof (X Y : RecordedModel (D site host converts)) :=
  Cocycle (D := category (shape site)) (Marked (shape site))
    ((named site host converts).obj X) ((named site host converts).obj Y)

/-- An actual stationary motion of the two roof legs with its selected
    recorded upper apex in the unchanged geometric display. -/
structure PhysicalWitness {X Y : RecordedModel (D site host converts)}
    (R : GeometricRoof site host converts X Y) where
  motion : ReifiedMotion site.input Globular.{u} R
  chosen : RecordedModel (D site host converts)
  reads : motion.upper.apex = (named site host converts).obj chosen

private def normalization {X Y : RecordedModel (D site host converts)}
    (R : GeometricRoof site host converts X Y)
    (smallR : Small.{u} R.apex.total) (smallY : Small.{u} ((named site host converts).obj Y).total)
    (data : PhysicalWitness site host converts R) : StationaryRefinement (named site host converts) R :=
  SignatureNativeCheckedTorusPhysicalReplacement.replacement site (named site host converts) R smallR smallY
    data.motion data.chosen data.reads

abbrev PhysicalReader :=
  ∀ {X Y : RecordedModel (D site host converts)}
    (R : GeometricRoof site host converts X Y),
    Small.{u} R.apex.total → Small.{u} ((named site host converts).obj Y).total →
    PhysicalWitness site host converts R

/-- Read the complete physical witness using smallness of the source
    arities and the two literal small-family presentations. -/
def witnessAt (small : ∀ model : P.models.Obj, Small.{u} (site.input.space model))
    (read : @PhysicalReader K P scope site host (@converts))
    {X Y : RecordedModel (D site host converts)} (R : @GeometricRoof K P scope site host (@converts) X Y) :
    @PhysicalWitness K P scope site host (@converts) X Y R :=
  @read X Y R (displayedSmall R.apex.family.family (small R.apex.old))
    (displayedSmall ((named site host converts).obj Y).family.family (small ((named site host converts).obj Y).old))

/-- The same witness read as stationary replacement in the recorded
    model category. -/
def recordedReplacement (small : ∀ model : P.models.Obj, Small.{u} (site.input.space model))
    (read : PhysicalReader site host converts) : StationaryReplacement (named site host converts) :=
  fun {X Y} roof =>
    let smallR := displayedSmall roof.apex.family.family (small roof.apex.old)
    let smallY := displayedSmall ((named site host converts).obj Y).family.family (small ((named site host converts).obj Y).old)
    @normalization K P scope site host converts X Y roof smallR smallY
      (@witnessAt K P scope site host converts small (@read) X Y roof)

abbrev recorded_upper (small : ∀ model : P.models.Obj, Small.{u} (site.input.space model))
    (read : @PhysicalReader K P scope site host (@converts))
    {X Y : RecordedModel (D site host converts)} (R : @GeometricRoof K P scope site host (@converts) X Y) :=
  let smallR := displayedSmall R.apex.family.family (small R.apex.old)
  let smallY := displayedSmall ((named site host converts).obj Y).family.family (small ((named site host converts).obj Y).old)
  let data := @witnessAt K P scope site host converts small (@read) X Y R
  SignatureNativeCheckedTorusPhysicalReplacement.upper_reads site (named site host converts) R smallR smallY
    data.motion data.chosen data.reads

/-- Reindex the physical roof reading into the literal five checked
    declarations with the original mark. -/
abbrev replacement (small : ∀ model : P.models.Obj, Small.{u} (site.input.space model))
    (read : PhysicalReader site host converts) : RoofReplacement site host converts :=
  @replace_native K P scope site host converts (@recordedReplacement K P scope site host converts small (@read))

/-- The geometric comparison is full once every original roof has
    its named physical path witness. -/
abbrev full (small : ∀ model : P.models.Obj, Small.{u} (site.input.space model))
    (read : PhysicalReader site host converts) :=
  @intoImage_full K P scope site host converts (@replacement K P scope site host converts small (@read))

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusPhysicalFullAssembly
