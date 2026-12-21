import CubicalSignatureNativeRelativeRoofRendering
import CubicalSignatureNativeAnchoredNameArrowMark

namespace NatCubical.Glue.Sections.SignatureNativeRelativeRoofRawMark

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixRelativeMapSpaces (Product snd tensor)
open SignatureNativeSmallAttachmentModels (Model)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeRoofExteriorProfiles (category Profile request index leftRequest leftRequest_reads)
open SignatureNativeRelativeRoofRendering (Rendering smallChart rawLeft)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeKanLeftLifting (Lifts)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} (arity : Shape P.paths) (cell : Context.{u})
  {X Y : Model (attachment arity cell)} {R : (category arity cell X Y).Obj}
  {E : Context.{u}} (project : Map E (Profile arity cell R))
  (chosen : Kan Cofibrations.original (project.thenMap (index arity cell R))) (small : Small.{u} E)
  (insert : Map R.apex.total E) (reads : insert.thenMap project = request arity cell R)

private def swap {A B : Context.{u}} : Map (Product A B) (Product B A) := ⟨Prod.swap, fun _ _ => rfl⟩

private def name : FamilyMap (snd cell (arity.space R.apex.old)) (project.thenMap (index arity cell R)) (Map.identityMap _) where
  value := (swap.thenMap R.apex.name.value).thenMap insert
  over point := (congrArg (fun map : Map R.apex.total (Profile arity cell R) =>
    (index arity cell R).apply (map.apply (R.apex.name.value.apply point.swap))) reads).trans (R.apex.name.over point.swap)

private theorem leftName : (name arity cell project insert reads).value.thenMap (rawLeft arity cell project).value =
    (tensor (Map.identityMap cell) (arity.change R.left.old)).thenMap (swap.thenMap X.name.value) :=
  (congrArg (fun map => (((swap (A := cell)).thenMap R.apex.name.value).thenMap map).thenMap
    (SignatureNativeRoofExteriorProfiles.left arity cell R).value) reads).trans
    (congrArg swap.thenMap R.left.reads)

/-- Reify a named marked roof from its original left matching Kan
    and anodyne seed insertion. Its chosen input operation can come
    from an actual boundary anchor of arbitrary strict roofs. -/
def rendering (leftKan : Kan Cofibrations.original (project.thenMap (leftRequest arity cell R)))
    (lifts : Lifts insert) : Rendering arity cell R project chosen insert reads where
  chart := smallChart arity cell R project chosen small
  marked := SignatureNativeAnchoredNameArrowMark.marked_from_seed arity cell R.left R.cover
    (project.thenMap (index arity cell R)) small chosen (name arity cell project insert reads)
    (rawLeft arity cell project) (leftName arity cell project insert reads) insert lifts leftKan
    ((congrArg (fun map => map.thenMap (leftRequest arity cell R)) reads).trans (leftRequest_reads arity cell R))

end
end NatCubical.Glue.Sections.SignatureNativeRelativeRoofRawMark
