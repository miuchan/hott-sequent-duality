import CubicalSignatureNativeSmallAttachmentProducts
import CubicalSignatureNativeSmallAttachmentPrefix

namespace NatCubical.Glue.Sections.SignatureNativeSmallAttachmentProductPrefix

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixRelativeMapSpaces (Product)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentPrefixPaths (Motion)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths
  (paths constant)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} (arity : Shape P.paths) (cell : Context.{u})

private def line {X Y : P.models.Obj} (f : P.models.Hom X Y) :
    Map (Product (arity.space (P.paths f).apex) cell) (paths (Product (arity.space Y) cell)) where
  apply point := ((arity.motion f).apply point.1, (constant cell).apply point.2)
  natural point change := Prod.ext ((arity.motion f).natural point.1 change) ((constant cell).natural point.2 change)

/-- Keep the literal cell coordinate constant along the original arity
    trajectory, with strictly fixed endpoint and graph readbacks. -/
def motion : Motion (attachment arity cell) where
  value := line arity cell
  projects _ := rfl
  lower f := Map.equal_of_apply_eq fun point => Prod.ext
    (congrArg (fun map => map.apply point.1) (arity.motion_lower f))
    (restrict_weaken_close cell point.2 false)
  upper f := Map.equal_of_apply_eq fun point => Prod.ext
    (congrArg (fun map => map.apply point.1) (arity.motion_upper f))
    (restrict_weaken_close cell point.2 true)
  graph f := Map.equal_of_apply_eq fun point => Prod.ext
    (congrArg (fun map => map.apply point.1) (arity.motion_graph f)) rfl

/-- Literal product-shaped names give a full native prefix. Its matching
    tests, terminal object, pullbacks and path legs are those of the
    original small attachment models. -/
abbrev extended : Prefix B := SignatureNativeSmallAttachmentPrefix.extend (attachment arity cell) (motion arity cell)

end
end NatCubical.Glue.Sections.SignatureNativeSmallAttachmentProductPrefix
