import CubicalSignatureNativeSmallAttachmentPhysicalRefinement

namespace NatCubical.Glue.Sections.SignatureNativeSmallAttachmentConnectorCharts

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Model)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentRoofConnector
  (Marks Roof physical paired normalProject refine connectorProjection)
open SignatureNativeSmallAttachmentRoofConnectorModels (normalModel fromFirst fromNext)
open SignatureNativeSmallAttachmentPhysicalRefinement (ReifiedMotion commonUpper)
open SignatureNativeJointMappingPathFactorization (Apex forget pairIndex)
open SignatureNativeJointRefinementConnector (left right connector_small)
open SignatureNativeSmallKanDisplay (iso decode)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open CubicalMaps (Iso)
open OperationalHypercovers (Cocycle)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} (arity : Shape P.paths) (cell : Context.{u})
  {X Y : Model (attachment arity cell)} {R T : Roof arity cell (X := X) (Y := Y)}
  (e : Cocycle.Refinement (@Marks K P arity cell) R T)
  (first : ReifiedMotion arity cell R) (next : ReifiedMotion arity cell T)

private abbrev step := refine arity cell R T e

abbrev connectorIso :
    Iso (Apex (step arity cell e)) (commonUpper arity cell e first next).apex.total :=
  (iso (connectorProjection arity cell R T e) (connector_small (step arity cell e) first.small next.small)).symm

abbrev firstIso (first : ReifiedMotion arity cell R) :
    Iso (physical arity cell R) (normalModel arity cell first.physicalLine first.small).total :=
  (iso (normalProject arity cell R) first.small).symm

abbrev nextIso (next : ReifiedMotion arity cell T) :
    Iso (physical arity cell T) (normalModel arity cell next.physicalLine next.small).total :=
  (iso (normalProject arity cell T) next.small).symm

abbrev firstLeg :=
  fromFirst arity cell R T e first.physicalLine next.physicalLine first.physicalStarts next.physicalStarts first.small next.small

abbrev nextLeg :=
  fromNext arity cell R T e first.physicalLine next.physicalLine first.physicalStarts next.physicalStarts first.small next.small

abbrev rawIndex :=
  pairIndex (leftBase := arity.change R.left.old) (rightBase := arity.change R.right.old)
    (leftOver := X.project) (rightOver := Y.project)

/-- The reified connector retains the original source roof parameter. -/
theorem connector_projection :
    (connectorIso arity cell e first next).backward.thenMap
      (((forget (step arity cell e)).thenMap (paired arity cell R)).thenMap
        (rawIndex arity cell (R := R))) =
      (commonUpper arity cell e first next).apex.project :=
  Map.equal_of_apply_eq fun point =>
    (decode (connectorProjection arity cell R T e)
      (connector_small (step arity cell e) first.small next.small)).over point

theorem connector_first :
    (connectorIso arity cell e first next).backward.thenMap
      ((left (step arity cell e)).value.thenMap (firstIso arity cell first).forward) =
      (firstLeg arity cell e first next).value := rfl

theorem connector_next :
    (connectorIso arity cell e first next).backward.thenMap
      ((right (step arity cell e)).value.thenMap (nextIso arity cell next).forward) =
      (nextLeg arity cell e first next).value := rfl

end
end NatCubical.Glue.Sections.SignatureNativeSmallAttachmentConnectorCharts
