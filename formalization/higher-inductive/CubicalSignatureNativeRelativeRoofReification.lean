import CubicalSignatureNativeAnchoredNameArrowMark
import CubicalSignatureNativeRoofBoundaryAnchor
import CubicalSignatureNativeSmallKanDisplay

namespace NatCubical.Glue.Sections.SignatureNativeRelativeRoofReification

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixRelativeMapSpaces (Product snd tensor)
open SignatureNativeSmallAttachmentModels (Model Arrow Marked)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentRoofConnector (Marks)
open SignatureNativeRoofExteriorProfiles (category Profile request index leftRequest)
open SignatureNativeCheckedTorusShapeKanBridge (nameModel nameArrow nameArrow_preserves rawMatch)
open SignatureNativeSmallKanDisplay (encode decode encode_decode)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeKanLeftLifting (Lifts)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} (arity : Shape P.paths) (cell : Context.{u})
  {X Y : Model (attachment arity cell)}

/-- Reification needs the chosen operation over the original arity and
    a Kan operation for the left matching map. The map into the entire
    paired profile can have additional boundary constraints. -/
structure Data (roof : (category arity cell X Y).Obj) where
  total : Context.{u}
  project : Map total (Profile arity cell roof)
  chosen : Kan Cofibrations.original (project.thenMap (index arity cell roof))
  keeps : (⟨project, fun _ => rfl⟩ : FamilyMap (project.thenMap (index arity cell roof)) (index arity cell roof)
    (Map.identityMap _)).Preserves chosen (SignatureNativeRoofExteriorProfiles.kan arity cell roof)
  leftKan : Kan Cofibrations.original (project.thenMap (leftRequest arity cell roof))
  small : Small.{u} total
  insert : Map roof.apex.total total
  reads : insert.thenMap project = request arity cell roof
  lifts : Lifts insert

variable {roof : (category arity cell X Y).Obj} (done : Data arity cell roof)

abbrev over := done.project.thenMap (index arity cell roof)

private def swap {A B : Context.{u}} : Map (Product A B) (Product B A) := ⟨Prod.swap, fun _ _ => rfl⟩

abbrev name : FamilyMap (snd cell (arity.space roof.apex.old)) (over arity cell done) (Map.identityMap _) where
  value := (swap.thenMap roof.apex.name.value).thenMap done.insert
  over point :=
    (congrArg (index arity cell roof).apply (congrArg
      (fun map : Map roof.apex.total (Profile arity cell roof) => map.apply (roof.apex.name.value.apply point.swap))
      done.reads)).trans (roof.apex.name.over point.swap)

abbrev model := nameModel arity cell roof.apex.old (over arity cell done) done.small done.chosen (name arity cell done)

abbrev profileFamily : FamilyMap (over arity cell done) (index arity cell roof) (Map.identityMap _) :=
  ⟨done.project, fun _ => rfl⟩

abbrev rawLeft : FamilyMap (over arity cell done) X.project (arity.change roof.left.old) :=
  (profileFamily arity cell done).thenFamily (SignatureNativeRoofExteriorProfiles.left arity cell roof)

abbrev rawRight : FamilyMap (over arity cell done) Y.project (arity.change roof.right.old) :=
  (profileFamily arity cell done).thenFamily (SignatureNativeRoofExteriorProfiles.right arity cell roof)

private theorem left_reads :
    (name arity cell done).value.thenMap (rawLeft arity cell done).value =
      (tensor (Map.identityMap cell) (arity.change roof.left.old)).thenMap (swap.thenMap X.name.value) :=
  (congrArg (fun map => (((swap (A := cell)).thenMap roof.apex.name.value).thenMap map).thenMap
    (SignatureNativeRoofExteriorProfiles.left arity cell roof).value) done.reads).trans
    (congrArg swap.thenMap roof.left.reads)

private theorem right_reads :
    (name arity cell done).value.thenMap (rawRight arity cell done).value =
      (tensor (Map.identityMap cell) (arity.change roof.right.old)).thenMap (swap.thenMap Y.name.value) :=
  (congrArg (fun map => (((swap (A := cell)).thenMap roof.apex.name.value).thenMap map).thenMap
    (SignatureNativeRoofExteriorProfiles.right arity cell roof).value) done.reads).trans
    (congrArg swap.thenMap roof.right.reads)

def left : Arrow (model arity cell done) X :=
  nameArrow arity cell roof.apex.old (over arity cell done) done.small done.chosen (name arity cell done)
    roof.left.old (rawLeft arity cell done) (left_reads arity cell done)

def right : Arrow (model arity cell done) Y :=
  nameArrow arity cell roof.apex.old (over arity cell done) done.small done.chosen (name arity cell done)
    roof.right.old (rawRight arity cell done) (right_reads arity cell done)

theorem left_preserves :
    (left arity cell done).display.value.Preserves (model arity cell done).family.kan X.family.kan :=
  nameArrow_preserves arity cell roof.apex.old (over arity cell done) done.small done.chosen (name arity cell done)
    roof.left.old (rawLeft arity cell done) (left_reads arity cell done)
    (FamilyMap.Preserves.thenFamily done.keeps (SignatureNativeRoofExteriorProfiles.left_preserves arity cell roof))

theorem right_preserves :
    (right arity cell done).display.value.Preserves (model arity cell done).family.kan Y.family.kan :=
  nameArrow_preserves arity cell roof.apex.old (over arity cell done) done.small done.chosen (name arity cell done)
    roof.right.old (rawRight arity cell done) (right_reads arity cell done)
    (FamilyMap.Preserves.thenFamily done.keeps (SignatureNativeRoofExteriorProfiles.right_preserves arity cell roof))

theorem left_marked : Marked (attachment arity cell) (left arity cell done) :=
  SignatureNativeAnchoredNameArrowMark.marked_from_seed arity cell roof.left roof.cover (over arity cell done)
    done.small done.chosen (name arity cell done) (rawLeft arity cell done) (left_reads arity cell done)
    done.insert done.lifts done.leftKan
    ((congrArg (fun map => map.thenMap (leftRequest arity cell roof)) done.reads).trans
      (SignatureNativeRoofExteriorProfiles.leftRequest_reads arity cell roof))

def completed : (category arity cell X Y).Obj :=
  ⟨model arity cell done, left arity cell done, right arity cell done, left_marked arity cell done⟩

def unit : Arrow roof.apex (model arity cell done) where
  display := ⟨P.models.id roof.apex.old, ⟨done.insert.thenMap (encode (over arity cell done) done.small).value, fun point =>
    ((congrArg (index arity cell roof).apply
      (congrArg (fun map : Map roof.apex.total (Profile arity cell roof) => map.apply point) done.reads))).trans
        (congrArg (fun map => map.apply (roof.apex.project.apply point)) (arity.change_id roof.apex.old)).symm⟩⟩
  reads := (congrArg (fun map => map.thenMap (model arity cell done).name.value)
    ((attachment arity cell).map_id roof.apex.old)).symm

private theorem unit_decode :
    (unit arity cell done).value.thenMap (decode (over arity cell done) done.small).value = done.insert :=
  congrArg done.insert.thenMap (encode_decode (over arity cell done) done.small)

/-- The original roof maps to the reified one by a strict refinement
    keeping both original exterior legs and the complete named cell. -/
def refinement : Cocycle.Refinement (@Marks K P arity cell) roof (completed arity cell done) :=
  ⟨unit arity cell done,
    Arrow.ext (P.models.id_then _) ((congrArg (fun map => map.thenMap (rawLeft arity cell done).value)
      (unit_decode arity cell done)).trans
        (congrArg (fun map => map.thenMap (SignatureNativeRoofExteriorProfiles.left arity cell roof).value) done.reads)),
    Arrow.ext (P.models.id_then _) ((congrArg (fun map => map.thenMap (rawRight arity cell done).value)
      (unit_decode arity cell done)).trans
        (congrArg (fun map => map.thenMap (SignatureNativeRoofExteriorProfiles.right arity cell roof).value) done.reads))⟩

end
end NatCubical.Glue.Sections.SignatureNativeRelativeRoofReification
