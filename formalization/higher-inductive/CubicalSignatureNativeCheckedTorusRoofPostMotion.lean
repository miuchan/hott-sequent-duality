import CubicalSignatureNativeCheckedTorusRoofPostMatching
import CubicalSignatureNativeSmallAttachmentReifyPhysicalMotion
import CubicalSignatureAlgebraMapPathPostcomposition
import CubicalSignatureNativeStationaryJointPathAction

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusRoofPostMotion

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentModels (Arrow Model)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativePrefixRelativeMapSpaces (Product)
open SignatureNativeSmallAttachmentRoofConnector (Roof Normalization geometricName paired physical)
open SignatureNativeSmallAttachmentPhysicalRefinement (ReifiedMotion)
open SignatureNativeCheckedTorusRoofGraphFunctor (posts)
open SignatureNativeCheckedTorusRoofPostMatching (pairMap step step_graph)
open SignatureNativeSmallAttachmentReifyPhysicalMotion (reify physical_reads)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)

private abbrev attached := attachment site.input Globular.{u}

variable {X Y Z : Model (attached site)}
  {R : Roof site.input Globular.{u} (X := X) (Y := Y)} (along : Arrow Y Z)
  (before : ReifiedMotion site.input Globular.{u} R)

private abbrev originalName := geometricName site.input Globular.{u} R
abbrev target := posts site along R
private abbrev pairBefore := paired site.input Globular.{u} R
private abbrev pairAfter := paired site.input Globular.{u} (target site along (R := R))
private abbrev targetPair := SignatureNativeJointMappingPathFactorization.Pair
  (leftBase := site.input.change R.left.old) (rightBase := site.input.change (target site along (R := R)).right.old)
  (leftOver := X.project) (rightOver := Z.project)
private abbrev newName := geometricName site.input Globular.{u} (target site along (R := R))
private abbrev moved := RelativeMapHomotopy.postcomposePath (step site R along) before.physicalLine

private theorem base_reads :
    ((originalName site (R := R)).thenMap (pairBefore site (R := R))).thenMap (pairMap site R along).value =
      (newName site along (R := R)).thenMap (pairAfter site along (R := R)) := by
  apply Map.equal_of_apply_eq
  intro d point
  exact ((step site R along).over ((originalName site (R := R)).apply point)).symm.trans
    (congrArg (fun name => (pairAfter site along (R := R)).apply (name.apply point)) (step_graph site R along))

/-- Transport a whole stationary motion along the literal target operator.
    This changes the joint parameter but preserves all of its probes. -/
def line : Normalization site.input Globular.{u} (target site along (R := R)) where
  line := (moved site along before).line
  natural := (moved site along before).natural
  lineAt point := ((moved site along before).lineAt point).trans
    (congrArg (fun (map : Map (Product Globular.{u} (site.input.space R.apex.old)) (targetPair site along (R := R))) =>
      (targetPair site along (R := R)).restrict (map.apply point) CubeSub.weaken) (base_reads site along (R := R)))

/-- Both signed time faces read the actual postcomposed raw name. -/
theorem end_reads (side : Bool) : ((line site along before).atEnd side).value =
    (before.physicalLine.atEnd side).value.thenMap (step site R along).value :=
  congrArg FamilyMap.value (RelativeMapHomotopy.postcomposePath_end (step site R along) before.physicalLine side)

theorem starts : ((line site along before).atEnd false).value = newName site along (R := R) :=
  (end_reads site along before false).trans
    ((congrArg (fun name => name.thenMap (step site R along).value) before.physicalStarts).trans
      (step_graph site R along))

/-- The entire name of the transported stationary carrier reads the original
    name acted on by the target operator, with its full time line retained. -/
theorem stationary_name :
    (SignatureNativeStationaryJointPath.name (pairBefore site (R := R)) (originalName site (R := R))
      before.physicalLine before.physicalStarts).thenMap (SignatureNativeStationaryJointPath.action (step site R along)) =
    SignatureNativeStationaryJointPath.name (pairAfter site along (R := R)) (newName site along (R := R))
      (line site along before) (starts site along before) :=
  Map.equal_of_apply_eq fun point => Subtype.ext
    (Prod.ext (congrArg (fun map => map.apply point) (step_graph site R along)) rfl)

variable (size : Small.{u} (physical site.input Globular.{u} (target site along (R := R))))

/-- The transported motion reifies over the actual new lower graph. -/
def reified : ReifiedMotion site.input Globular.{u} (target site along (R := R)) :=
  reify site.input Globular.{u} (target site along (R := R)) size (line site along before) (starts site along before)

theorem reified_reads : (reified site along before size).physicalLine = line site along before :=
  physical_reads site.input Globular.{u} (target site along (R := R)) size (line site along before)
    (starts site along before)

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusRoofPostMotion
