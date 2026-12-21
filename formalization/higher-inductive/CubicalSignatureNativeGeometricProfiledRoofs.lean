import CubicalSignatureNativeTorusRoofLexicalExterior
import CubicalSignatureNativeCheckedTorusProfileRoofTable
import CubicalSignatureNativeCheckedTorusNativeRoofProfile

namespace NatCubical.Glue.Sections.SignatureNativeGeometricProfiledRoofs

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel)
open SignatureNativeCheckedTorusProfileRankSelection (Below)
open SignatureNativeCheckedTorusHornReplacement (atQ)
open SignatureNativeCheckedTorusRecordedGuard (seedIn horns)
open SignatureNativeCheckedTorusPrefix (installed)
open SignatureNativeCheckedTorusShapeModels (forgetPrefix)
open SignatureNativeCheckedTorusRoofRetag (nativeLeg nativeLeg_marked nativeLeg_reads)
open SignatureNativeCheckedTorusNativeRoofProfile (nativeLeg_triangle)
open SignatureNativeTorusWedgeEquivalences (globularWedge)
open SignatureNativeTorusRoofLexicalProfile (Roofs apices lexical geometric profile originalName)
open SignatureNativeTorusRoofLexicalProfile (leftCoordinate rightCoordinate left_component right_component)
open SignatureNativeRoofExteriorProfiles (profiles)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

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
  (shape : BrownDiagramMatching.Shape (Roofs site (geometric site host converts X) (geometric site host converts Y)))
  (boundary : shape.Node → Prop) (rank : Nat) (bound : ∀ i, shape.rank i < rank)

local notation "L" => geometric site host converts X
local notation "R" => geometric site host converts Y
local notation "View" => profile site host converts L R

private abbrev priorPrefix := (apices site L R).comp (@forgetPrefix K P scope site host (@converts) Globular.{u} globularWedge.{u})
private abbrev names (i : shape.Node) := originalName site host converts X Y (shape.sort i)
private abbrev left (i : shape.Node) := @nativeLeg K P scope site host (@converts) (shape.sort i).apex X (shape.sort i).left
private abbrev right (i : shape.Node) := @nativeLeg K P scope site host (@converts) (shape.sort i).apex Y (shape.sort i).right

variable (checked : ∀ i, boundary i →
  (atQ ((lexical site host converts (geometric site host converts X) (geometric site host converts Y)).object (shape.sort i)) seedIn).thenMap
    (names site host converts X Y shape i).map.value =
  horns ((lexical site host converts (geometric site host converts X) (geometric site host converts Y)).object (shape.sort i)))

variable (table : Below (lexical site host converts (geometric site host converts X) (geometric site host converts Y)) shape
  (profiles site.input Globular.{u} (geometric site host converts X) (geometric site host converts Y))
  (profile site host converts (geometric site host converts X) (geometric site host converts Y))
  (names site host converts X Y shape) boundary checked rank)

private theorem left_triangle {i j : shape.Node} (edge : shape.Edge i j) :
    (installed site host converts).models.thenDo ((priorPrefix site host converts X Y).map (shape.arrow edge))
      (left site host converts X Y shape j) = left site host converts X Y shape i :=
  @nativeLeg_triangle K P scope site host (@converts) (shape.sort i).apex (shape.sort j).apex X
    (shape.arrow edge).value (shape.sort i).left (shape.sort j).left (shape.arrow edge).left

private theorem right_triangle {i j : shape.Node} (edge : shape.Edge i j) :
    (installed site host converts).models.thenDo ((priorPrefix site host converts X Y).map (shape.arrow edge))
      (right site host converts X Y shape j) = right site host converts X Y shape i :=
  @nativeLeg_triangle K P scope site host (@converts) (shape.sort i).apex (shape.sort j).apex Y
    (shape.arrow edge).value (shape.sort i).right (shape.sort j).right (shape.arrow edge).right

/-- Read a profiled normalized diagram on actual geometric roofs as
    literal recorded roofs, with the original marks and triangles.
    The table can prescribe a boundary of already selected names. -/
def data := SignatureNativeCheckedTorusProfileRoofTable.fromBelow (D site host converts) (priorPrefix site host converts X Y)
  shape (profiles site.input Globular.{u} L R) View (names site host converts X Y shape) boundary checked rank table bound X Y
  (@(installed site host converts).Marked) (left site host converts X Y shape) (right site host converts X Y shape)
  (fun i => leftCoordinate site host converts X Y (shape.sort i)) (fun i => rightCoordinate site host converts X Y (shape.sort i))
  (fun i => left_component site host converts X Y (shape.sort i)) (fun i => right_component site host converts X Y (shape.sort i))
  (fun i => @nativeLeg_reads K P scope site host (@converts) (shape.sort i).apex X (shape.sort i).left)
  (fun i => @nativeLeg_reads K P scope site host (@converts) (shape.sort i).apex Y (shape.sort i).right)
  (fun {_ _} edge => left_triangle site host converts X Y shape edge)
  (fun {_ _} edge => right_triangle site host converts X Y shape edge)
  (fun i => @nativeLeg_marked K P scope site host (@converts) (shape.sort i).apex X (shape.sort i).left (shape.sort i).cover)

abbrev recordedRoof := SignatureNativeCheckedTorusRecordedRoofAssembly.roof
  (data site host converts X Y shape boundary rank bound checked table)

abbrev recordedRefinement {i j : shape.Node} (edge : shape.Edge i j) := SignatureNativeCheckedTorusRecordedRoofAssembly.refine
  (data site host converts X Y shape boundary rank bound checked table) edge

end
end NatCubical.Glue.Sections.SignatureNativeGeometricProfiledRoofs
