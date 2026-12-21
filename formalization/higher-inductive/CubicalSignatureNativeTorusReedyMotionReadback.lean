import CubicalSignatureNativeTorusProfileEndpointModel
import CubicalSignatureNativeReedyProfileSelection
import CubicalSignatureNativeReedyStationaryDiagram

namespace NatCubical.Glue.Sections.SignatureNativeTorusReedyMotionReadback

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel)
open SignatureNativeCheckedTorusRecordedGlobal (object)
open SignatureNativeTorusRoofLexicalProfile (Roofs geometric)
open SignatureNativeReedyRoofCompletion (replacement rawMove)
open SignatureNativeReedyProfileSelection (motion motion_starts motion_fixesProfile motion_natural selected)
open SignatureNativeReedyStationaryDiagram (Lines vertex)
open SignatureNativeRelativeKanSmallness (Small SmallAt)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentModels (Model)
open SignatureNativeSmallAttachmentReselectedAnchor (readName)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
attribute [local irreducible] SignatureNativeReedyRoofCompletion.replacement
attribute [local irreducible] SignatureNativeReedyRoofCompletion.rawMove
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

private abbrev D := @diagram K P scope site host (@converts)

variable (X Y : RecordedModel (D site host converts))

private abbrev left := geometric site host converts X
private abbrev right := geometric site host converts Y

variable (input : BrownDiagramMatching.Shape (Roofs site (left site host converts X) (right site host converts Y)))
  (rank : Nat) (bounded : ∀ i, input.rank i < rank)
  (smallArity : ∀ old : P.models.Obj, Small.{u} (site.input.space old))
  (smallSlots : ∀ i, SmallAt.{u} (Σ j, input.Edge i j))

private abbrev completed (i : input.Node) := replacement site.input Globular.{u} input rank bounded smallArity smallSlots i
private abbrev fixed (i : input.Node) := motion_fixesProfile site host converts X Y input rank bounded smallArity smallSlots i

private abbrev lineAt (i : input.Node) :=
  motion site host converts X Y input rank bounded smallArity smallSlots i

private abbrev physicalAt (i : input.Node) :=
  SignatureNativeTorusProfileMotionReadback.physical site host converts (input.sort i)
    (completed site host converts X Y input rank bounded smallArity smallSlots i)
    (lineAt site host converts X Y input rank bounded smallArity smallSlots i)
    (fixed site host converts X Y input rank bounded smallArity smallSlots i)

/-- Read the whole actual checker-selected lines in the raw geometric completion. -/
def lines : Lines site.input Globular.{u} input rank bounded smallArity smallSlots where
  line := physicalAt site host converts X Y input rank bounded smallArity smallSlots
  starts i := SignatureNativeTorusProfileMotionReadback.starts site host converts (input.sort i)
    (completed site host converts X Y input rank bounded smallArity smallSlots i)
    (lineAt site host converts X Y input rank bounded smallArity smallSlots i)
    (fixed site host converts X Y input rank bounded smallArity smallSlots i)
    (motion_starts site host converts X Y input rank bounded smallArity smallSlots i)
  natural {i j} edge {_d} point :=
    SignatureNativeTorusProfileMotionReadback.physical_natural site host converts (input.sort i)
      (completed site host converts X Y input rank bounded smallArity smallSlots i)
      (lineAt site host converts X Y input rank bounded smallArity smallSlots i)
      (fixed site host converts X Y input rank bounded smallArity smallSlots i)
      (completed site host converts X Y input rank bounded smallArity smallSlots j) (input.arrow edge)
      (rawMove site.input Globular.{u} input rank bounded smallArity smallSlots edge)
      (lineAt site host converts X Y input rank bounded smallArity smallSlots j)
      (fixed site host converts X Y input rank bounded smallArity smallSlots j)
      (motion_natural site host converts X Y input rank bounded smallArity smallSlots edge) point

attribute [local semireducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram

/-- The geometric upper endpoint is precisely the selected fifth declaration. -/
theorem upper_model (i : input.Node) :
    SignatureNativeExteriorStationaryRoof.endModel
        (vertex (lines site host converts X Y input rank bounded smallArity smallSlots) i) true =
      object site host converts (selected site host converts X Y input rank bounded smallArity smallSlots i) :=
  SignatureNativeTorusProfileMotionReadback.endpoint_model site host converts (input.sort i)
    (completed site host converts X Y input rank bounded smallArity smallSlots i)
    (lineAt site host converts X Y input rank bounded smallArity smallSlots i)
    (fixed site host converts X Y input rank bounded smallArity smallSlots i)
    (motion_starts site host converts X Y input rank bounded smallArity smallSlots i)
    true (selected site host converts X Y input rank bounded smallArity smallSlots i).geometry.map rfl

end
end NatCubical.Glue.Sections.SignatureNativeTorusReedyMotionReadback
