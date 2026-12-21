import CubicalSignatureNativeRelativeRoofRenderingMaps

namespace NatCubical.Glue.Sections.SignatureNativeRelativeRoofRawName

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Model)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativePrefixRelativeMapSpaces (Product tensor)
open SignatureNativeRoofExteriorProfiles (category Profile)
open SignatureNativeRelativeRoofRenderingMaps (Move)

universe u

private def swap {A B : Context.{u}} : Map (Product A B) (Product B A) := ⟨Prod.swap, fun _ _ => rfl⟩

variable {K : Context.{u}} {P : Prefix K} (arity : Shape P.paths) (cell : Context.{u})
  {X Y : Model (attachment arity cell)} {R T : (category arity cell X Y).Obj}
  {E F : Context.{u}} (seed : Map R.apex.total E) (targetSeed : Map T.apex.total F)

/-- The original entire constructor name, read through the raw seed. -/
abbrev name : Map (Product cell (arity.space R.apex.old)) E :=
  (swap.thenMap R.apex.name.value).thenMap seed

variable (edge : (category arity cell X Y).Hom R T)
  {project : Map E (Profile arity cell R)} {targetProject : Map F (Profile arity cell T)}
  (move : Move arity cell edge project targetProject seed targetSeed)

/-- The raw name equation follows from the strict original name and the exact relative unit square. -/
theorem natural : (name arity cell seed).thenMap move.value =
    (tensor (Map.identityMap cell) (arity.change edge.value.old)).thenMap (name arity cell targetSeed) :=
  (congrArg (swap.thenMap R.apex.name.value).thenMap move.seed).trans
    (congrArg (fun m => (swap.thenMap m).thenMap targetSeed) edge.value.reads)

end NatCubical.Glue.Sections.SignatureNativeRelativeRoofRawName
