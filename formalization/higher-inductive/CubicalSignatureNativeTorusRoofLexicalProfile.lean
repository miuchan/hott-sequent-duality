import CubicalSignatureNativeCheckedTorusGraphCharts
import CubicalSignatureNativeCheckedTorusGeometricDiagram
import CubicalSignatureNativeMatchingDiagramRelabel
import CubicalSignatureNativeReedyRoofCompletion
import CubicalSignatureNativeCheckedTorusProfileSeed

namespace NatCubical.Glue.Sections.SignatureNativeTorusRoofLexicalProfile

open PrincipalMatching (SortCategory Diagram DiagramMap)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeSmallAttachmentModels (Model Arrow)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeCheckedTorusMarkedReplacement (recovered)
open SignatureNativeCheckedTorusShapeKanBridge (checkedArrow recovered_display recovered_family)
open SignatureNativeCheckedTorusGraphCharts (chartIso chartIso_forward baseIso baseIso_forward commutes)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram checked)
open SignatureNativeCheckedTorusPrefix (installed)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel PreservesHorns)
open SignatureNativeCheckedTorusRecordedGlobal (global)
open SignatureNativeCheckedTorusRoofRetag (original nativeLeg nativeLeg_family nativeLeg_reads nativeLeg_horns)
open SignatureNativeCheckedTorusHornReplacement (atQ)
open SignatureNativeCheckedTorusRecordedGuard (horns seedIn)
open SignatureNativePrefixRelativeMapSpaces (tensor)
open SignatureNativeCheckedTorusRelativeRankSelection (displays)
open SignatureNativeRoofExteriorProfiles (category Profile profiles carriers requests)
open SignatureNativeRelativeKanSmallness (Small SmallAt)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open CubicalMaps (Iso)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private abbrev attached := attachment site.input Globular.{u}
private abbrev D := @diagram K P scope site host (@converts)

variable (X Y : Model (attached site))

abbrev Roofs := category site.input Globular.{u} X Y

def apices : Functor (Roofs site X Y) (SignatureNativeSmallAttachmentModels.category (attached site)) where
  obj roof := roof.apex
  map edge := edge.value
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev lexical := SignatureNativeCheckedTorusGeometricDiagram.lexical site host converts (apices site X Y)

variable {X Y} (roof : (Roofs site X Y).Obj)

private abbrev read := recovered_display site host converts roof.apex

abbrev totalChart : Iso ((lexical site host converts X Y).object roof).E roof.apex.total :=
  @chartIso K P scope site host (@converts) (recovered site host converts roof.apex) roof.apex.display
    (read site host converts roof)

abbrev parameterChart : Iso ((lexical site host converts X Y).object roof).scope.total (site.input.space roof.apex.old) :=
  @baseIso K P scope site host (@converts) (recovered site host converts roof.apex) roof.apex.display
    (read site host converts roof)

theorem totalChart_over {d : Nat} (point : ((lexical site host converts X Y).object roof).E.At d) :
    roof.apex.project.apply ((totalChart site host converts roof).forward.apply point) =
      (parameterChart site host converts roof).forward.apply (((lexical site host converts X Y).object roof).projection.apply point) := by
  have totalEq := @chartIso_forward K P scope site host (@converts) (recovered site host converts roof.apex)
    roof.apex.display (read site host converts roof)
  have baseEq := @baseIso_forward K P scope site host (@converts) (recovered site host converts roof.apex)
    roof.apex.display (read site host converts roof)
  exact (congrArg (fun map => roof.apex.project.apply (map.apply point)) totalEq).trans
    (((@SignatureNativeCheckedTorusGraphCharts.chart K P scope site host (@converts)
      (recovered site host converts roof.apex) roof.apex.display (read site host converts roof)).over point).trans
      (congrArg (fun map => map.apply (((lexical site host converts X Y).object roof).projection.apply point)) baseEq.symm))

variable (X Y)

/-- Recover lexical display charts for every object of the actual
    roof category, compatible with its original strict refinements. -/
def charts : SignatureNativeMatchingDiagramRelabel.Charts
    (X := displays (lexical site host converts X Y)) (Y := carriers site.input Globular.{u} X Y) where
  chart := totalChart site host converts
  natural {R T} edge {_d} point := by
    have input := @chartIso_forward K P scope site host (@converts) (recovered site host converts R.apex)
      R.apex.display (read site host converts R)
    have output := @chartIso_forward K P scope site host (@converts) (recovered site host converts T.apex)
      T.apex.display (read site host converts T)
    have square := @commutes K P scope site host (@converts) (recovered site host converts R.apex)
      R.apex.display (read site host converts R) (recovered site host converts T.apex) T.apex.display
      (read site host converts T)
      (@checkedArrow K P scope site host (@converts) R.apex T.apex edge.value) edge.value.display
      (@recovered_family K P scope site host (@converts) R.apex T.apex edge.value)
    exact (congrArg (fun map => edge.value.value.apply (map.apply point)) input).trans
      ((congrArg (fun map => map.apply point) square).trans
        (congrArg (fun map => map.apply (((lexical site host converts X Y).family edge).value.apply point))
          output.symm))

/-- The geometric profile is unchanged when the apex is read in its
    actual checked lexical display. -/
abbrev profile := SignatureNativeMatchingDiagramRelabel.transported (charts site host converts X Y)
  (requests site.input Globular.{u} X Y)

variable {X Y}

def arity (roof : (Roofs site X Y).Obj) :
    Map (Profile site.input Globular.{u} roof) ((lexical site host converts X Y).object roof).scope.total :=
  (SignatureNativeRoofExteriorProfiles.index site.input Globular.{u} roof).thenMap
    (parameterChart site host converts roof).backward

theorem profile_over (roof : (Roofs site X Y).Obj) :
    ((profile site host converts X Y).component roof).thenMap (arity site host converts roof) =
      ((lexical site host converts X Y).object roof).projection :=
  Map.equal_of_apply_eq fun point =>
    (congrArg (parameterChart site host converts roof).backward.apply
      (totalChart_over site host converts roof point)).trans ((parameterChart site host converts roof).backward_forward _)

/-- The checker-relative matching map reads the exact completed
    geometric relative matching map through the strict charts. -/
def matchingKan (shape : BrownDiagramMatching.Shape (Roofs site X Y)) (i : shape.Node)
    (kan : Kan Cofibrations.original (BrownDiagramMatching.relativeMatching shape
      (requests site.input Globular.{u} X Y) i)) :
    Kan Cofibrations.original (BrownDiagramMatching.relativeMatching shape (profile site host converts X Y) i) :=
  SignatureNativeMatchingDiagramRelabel.readKan (charts site host converts X Y) shape i
    (requests site.input Globular.{u} X Y) kan

end
end NatCubical.Glue.Sections.SignatureNativeTorusRoofLexicalProfile
