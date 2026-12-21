import CubicalSignatureNativeTorusRoofLexicalProfile
import CubicalSignatureNativeCheckedTorusProfileRoofTable
import CubicalSignatureNativeCheckedTorusNativeRoofProfile

namespace NatCubical.Glue.Sections.SignatureNativeReedyRecordedRoofs

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel)
open SignatureNativeCheckedTorusRecordedGlobal (global)
open SignatureNativeTorusRoofLexicalProfile
  (Roofs apices lexical profile)
open SignatureNativeCheckedTorusProfileRankSelection (Below)
open SignatureNativeCheckedTorusPrefix (installed)
open SignatureNativeCheckedTorusShapeModels (forgetPrefix)
open SignatureNativeTorusWedgeEquivalences (globularWedge)
open SignatureNativeCheckedTorusRoofRetag (original nativeLeg nativeLeg_marked nativeLeg_reads)
open SignatureNativeCheckedTorusNativeRoofProfile (nativeLeg_triangle)
open SignatureNativeReedyRoofCompletion (completedShape roof)
open SignatureNativeRoofExteriorProfiles (Profile profiles)
open SignatureNativeRelativeKanSmallness (Small SmallAt)
open SignatureNativeTorusRecordedModels (Globular)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDiagramMatching (Shape)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private abbrev D := @diagram K P scope site host (@converts)

variable (X Y : RecordedModel (D site host converts))

private abbrev Xg := (@global K P scope site host (@converts)).obj X
private abbrev Yg := (@global K P scope site host (@converts)).obj Y

variable (input : Shape (Roofs site (Xg site host converts X) (Yg site host converts Y)))
  (rank : Nat) (bounded : ∀ i, input.rank i < rank)
  (smallArity : ∀ old : P.models.Obj, Small.{u} (site.input.space old))
  (smallSlots : ∀ i, SmallAt.{u} (Σ j, input.Edge i j))

private abbrev completed := completedShape site.input Globular.{u} input rank bounded smallArity smallSlots

private abbrev physical (i : input.Node) := roof site.input Globular.{u} input rank bounded smallArity smallSlots i

private abbrev L := lexical site host converts (Xg site host converts X) (Yg site host converts Y)
private abbrev Pairs := profiles site.input Globular.{u} (Xg site host converts X) (Yg site host converts Y)
private abbrev projected := profile site host converts (Xg site host converts X) (Yg site host converts Y)
private abbrev originalAt (i : input.Node) := original site host converts
  (physical site host converts X Y input rank bounded smallArity smallSlots i).apex

private abbrev pref := (apices site (Xg site host converts X) (Yg site host converts Y)).comp
  (@forgetPrefix K P scope site host (@converts) Globular.{u} globularWedge.{u})

private abbrev left (i : input.Node) :=
  let R := physical site host converts X Y input rank bounded smallArity smallSlots i
  @nativeLeg K P scope site host (@converts) R.apex X R.left

private abbrev right (i : input.Node) :=
  let R := physical site host converts X Y input rank bounded smallArity smallSlots i
  @nativeLeg K P scope site host (@converts) R.apex Y R.right

private theorem left_triangle {i j : input.Node} (edge : input.Edge i j) :
    (installed site host converts).models.thenDo
      ((pref site host converts X Y).map ((completed site host converts X Y input rank bounded smallArity smallSlots).arrow edge))
      (left site host converts X Y input rank bounded smallArity smallSlots j) =
    left site host converts X Y input rank bounded smallArity smallSlots i :=
  let S := completed site host converts X Y input rank bounded smallArity smallSlots
  @nativeLeg_triangle K P scope site host (@converts) (S.sort i).apex (S.sort j).apex X
    (S.arrow edge).value (S.sort i).left (S.sort j).left (S.arrow edge).left

private theorem right_triangle {i j : input.Node} (edge : input.Edge i j) :
    (installed site host converts).models.thenDo
      ((pref site host converts X Y).map ((completed site host converts X Y input rank bounded smallArity smallSlots).arrow edge))
      (right site host converts X Y input rank bounded smallArity smallSlots j) =
    right site host converts X Y input rank bounded smallArity smallSlots i :=
  let S := completed site host converts X Y input rank bounded smallArity smallSlots
  @nativeLeg_triangle K P scope site host (@converts) (S.sort i).apex (S.sort j).apex Y
    (S.arrow edge).value (S.sort i).right (S.sort j).right (S.arrow edge).right

variable (table : Below (L site host converts X Y) (completed site host converts X Y input rank bounded smallArity smallSlots)
  (Pairs site host converts X Y) (projected site host converts X Y)
  (originalAt site host converts X Y input rank bounded smallArity smallSlots)
  (fun _ => False) (fun _ absent => False.elim absent) rank)

variable (leftCoord : ∀ i : input.Node, Map (Profile site.input Globular.{u}
    (physical site host converts X Y input rank bounded smallArity smallSlots i)) ((D site host converts).object X.old).E)
  (rightCoord : ∀ i : input.Node, Map (Profile site.input Globular.{u}
    (physical site host converts X Y input rank bounded smallArity smallSlots i)) ((D site host converts).object Y.old).E)
  (leftRead : ∀ i, ((projected site host converts X Y).component (physical site host converts X Y input rank bounded smallArity smallSlots i)).thenMap
    (leftCoord i) = ((D site host converts).family (left site host converts X Y input rank bounded smallArity smallSlots i)).value)
  (rightRead : ∀ i, ((projected site host converts X Y).component (physical site host converts X Y input rank bounded smallArity smallSlots i)).thenMap
    (rightCoord i) = ((D site host converts).family (right site host converts X Y input rank bounded smallArity smallSlots i)).value)

/-- The normalized Reedy replacement gives a diagram of actual recorded
    roofs over the original selected endpoints, with every strict triangle. -/
def data := SignatureNativeCheckedTorusProfileRoofTable.fromBelow (D site host converts) (pref site host converts X Y)
  (completed site host converts X Y input rank bounded smallArity smallSlots)
  (profiles site.input Globular.{u} (Xg site host converts X) (Yg site host converts Y))
  (profile site host converts (Xg site host converts X) (Yg site host converts Y))
  (originalAt site host converts X Y input rank bounded smallArity smallSlots)
  (fun _ => False) (fun _ absent => False.elim absent) rank
  table bounded X Y
  (@(installed site host converts).Marked)
  (left site host converts X Y input rank bounded smallArity smallSlots)
  (right site host converts X Y input rank bounded smallArity smallSlots)
  leftCoord rightCoord leftRead rightRead
  (fun i => let R := physical site host converts X Y input rank bounded smallArity smallSlots i
    @nativeLeg_reads K P scope site host (@converts) R.apex X R.left)
  (fun i => let R := physical site host converts X Y input rank bounded smallArity smallSlots i
    @nativeLeg_reads K P scope site host (@converts) R.apex Y R.right)
  (fun {_ _} edge => left_triangle site host converts X Y input rank bounded smallArity smallSlots edge)
  (fun {_ _} edge => right_triangle site host converts X Y input rank bounded smallArity smallSlots edge)
  (fun i => let R := physical site host converts X Y input rank bounded smallArity smallSlots i
    @nativeLeg_marked K P scope site host (@converts) R.apex X R.left R.cover)

/-- The selected apex has literal recorded left and right legs. -/
abbrev selectedRoof := SignatureNativeCheckedTorusRecordedRoofAssembly.roof
  (data site host converts X Y input rank bounded smallArity smallSlots table leftCoord rightCoord leftRead rightRead)

/-- Original proper refinements act on the new roofs before localization. -/
abbrev selectedRefinement {i j : input.Node} (edge : input.Edge i j) := SignatureNativeCheckedTorusRecordedRoofAssembly.refine
  (data site host converts X Y input rank bounded smallArity smallSlots table leftCoord rightCoord leftRead rightRead) edge

end
end NatCubical.Glue.Sections.SignatureNativeReedyRecordedRoofs
