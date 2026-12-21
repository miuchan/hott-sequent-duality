import CubicalSignatureNativeRelativeRoofReification

namespace NatCubical.Glue.Sections.SignatureNativeRelativeRoofRendering

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Model Arrow Marked)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentRoofConnector (Marks)
open SignatureNativeRoofExteriorProfiles (category Profile request index)
open SignatureNativeSmallKanDisplay (encode decode encode_decode decode_encode decode_preserves)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} (arity : Shape P.paths) (cell : Context.{u})
  {X Y : Model (attachment arity cell)} (roof : (category arity cell X Y).Obj)
  {E : Context.{u}} (project : Map E (Profile arity cell roof))

abbrev over := project.thenMap (index arity cell roof)

variable (chosen : Kan Cofibrations.original (over arity cell roof project))

/-- Name an actual carrier in the old arity, allowing the original
    display itself as the chart along a retained boundary. -/
structure Chart where
  family : Fibrant.{u+1,u} (arity.space roof.apex.old)
  encode : FamilyMap (over arity cell roof project) family.family.projection (Map.identityMap _)
  decode : FamilyMap family.family.projection (over arity cell roof project) (Map.identityMap _)
  encode_decode : encode.value.thenMap decode.value = Map.identityMap E
  decode_encode : decode.value.thenMap encode.value = Map.identityMap family.family.total
  encode_preserves : encode.Preserves chosen family.kan
  decode_preserves : decode.Preserves family.kan chosen

variable {roof project chosen} (chart : Chart arity cell roof project chosen)
  (insert : Map roof.apex.total E) (reads : insert.thenMap project = request arity cell roof)

abbrev rawProfile (project : Map E (Profile arity cell roof)) :
    FamilyMap (over arity cell roof project) (index arity cell roof) (Map.identityMap _) :=
  ⟨project, fun _ => rfl⟩

abbrev rawLeft (project : Map E (Profile arity cell roof)) := (rawProfile arity cell (roof := roof) project).thenFamily
  (SignatureNativeRoofExteriorProfiles.left arity cell roof)

abbrev rawRight (project : Map E (Profile arity cell roof)) := (rawProfile arity cell (roof := roof) project).thenFamily
  (SignatureNativeRoofExteriorProfiles.right arity cell roof)

/-- Keep the entire old named constructor through the raw unit and
    the chosen chart, over the same old prefix object. -/
def model : Model (attachment arity cell) where
  display := ⟨roof.apex.old, chart.family⟩
  name := ⟨(roof.apex.name.value.thenMap insert).thenMap chart.encode.value, fun point =>
    (chart.encode.over _).trans ((congrArg (index arity cell roof).apply
      (congrArg (fun map : Map roof.apex.total (Profile arity cell roof) => map.apply (roof.apex.name.value.apply point)) reads)).trans
        (roof.apex.name.over point))⟩

include reads in
private theorem rawLeft_reads : insert.thenMap (rawLeft arity cell (roof := roof) project).value = roof.left.value :=
  congrArg (fun map => map.thenMap (SignatureNativeRoofExteriorProfiles.left arity cell roof).value) reads

include reads in
private theorem rawRight_reads : insert.thenMap (rawRight arity cell (roof := roof) project).value = roof.right.value :=
  congrArg (fun map => map.thenMap (SignatureNativeRoofExteriorProfiles.right arity cell roof).value) reads

def left : Arrow (model arity cell chart insert reads) X where
  display := ⟨roof.left.old, chart.decode.thenFamily (rawLeft arity cell (roof := roof) project)⟩
  reads := (congrArg (fun map => ((roof.apex.name.value.thenMap insert).thenMap map).thenMap
      (rawLeft arity cell (roof := roof) project).value) chart.encode_decode).trans
    ((congrArg roof.apex.name.value.thenMap (rawLeft_reads arity cell insert reads)).trans roof.left.reads)

def right : Arrow (model arity cell chart insert reads) Y where
  display := ⟨roof.right.old, chart.decode.thenFamily (rawRight arity cell (roof := roof) project)⟩
  reads := (congrArg (fun map => ((roof.apex.name.value.thenMap insert).thenMap map).thenMap
      (rawRight arity cell (roof := roof) project).value) chart.encode_decode).trans
    ((congrArg roof.apex.name.value.thenMap (rawRight_reads arity cell insert reads)).trans roof.right.reads)

theorem left_preserves (keeps : (rawProfile arity cell (roof := roof) project).Preserves chosen
    (SignatureNativeRoofExteriorProfiles.kan arity cell roof)) :
    (left arity cell chart insert reads).display.value.Preserves chart.family.kan X.family.kan :=
  FamilyMap.Preserves.thenFamily chart.decode_preserves
    (FamilyMap.Preserves.thenFamily keeps (SignatureNativeRoofExteriorProfiles.left_preserves arity cell roof))

theorem right_preserves (keeps : (rawProfile arity cell (roof := roof) project).Preserves chosen
    (SignatureNativeRoofExteriorProfiles.kan arity cell roof)) :
    (right arity cell chart insert reads).display.value.Preserves chart.family.kan Y.family.kan :=
  FamilyMap.Preserves.thenFamily chart.decode_preserves
    (FamilyMap.Preserves.thenFamily keeps (SignatureNativeRoofExteriorProfiles.right_preserves arity cell roof))

structure Rendering (roof : (category arity cell X Y).Obj) (project : Map E (Profile arity cell roof))
    (chosen : Kan Cofibrations.original (over arity cell roof project))
    (insert : Map roof.apex.total E) (reads : insert.thenMap project = request arity cell roof) where
  chart : Chart arity cell roof project chosen
  marked : Marked (attachment arity cell) (left arity cell chart insert reads)

def roofOf (render : Rendering arity cell roof project chosen insert reads) : (category arity cell X Y).Obj :=
  ⟨model arity cell render.chart insert reads, left arity cell render.chart insert reads,
    right arity cell render.chart insert reads, render.marked⟩

def unit : Arrow roof.apex (model arity cell chart insert reads) where
  display := ⟨P.models.id roof.apex.old, ⟨insert.thenMap chart.encode.value, fun point =>
    (chart.encode.over _).trans
      ((congrArg (index arity cell roof).apply
        (congrArg (fun map : Map roof.apex.total (Profile arity cell roof) => map.apply point) reads)).trans
          (congrArg (fun map => map.apply (roof.apex.project.apply point)) (arity.change_id roof.apex.old)).symm)⟩⟩
  reads := (congrArg (fun map => map.thenMap (model arity cell chart insert reads).name.value)
    ((attachment arity cell).map_id roof.apex.old)).symm

private theorem unit_decode : (unit arity cell chart insert reads).value.thenMap chart.decode.value = insert :=
  congrArg insert.thenMap chart.encode_decode

def refinement (render : Rendering arity cell roof project chosen insert reads) :
    Cocycle.Refinement (@Marks K P arity cell) roof (roofOf arity cell insert reads render) :=
  ⟨unit arity cell render.chart insert reads,
    Arrow.ext (P.models.id_then _) ((congrArg (fun map => map.thenMap (rawLeft arity cell (roof := roof) project).value)
      (unit_decode arity cell render.chart insert reads)).trans (rawLeft_reads arity cell insert reads)),
    Arrow.ext (P.models.id_then _) ((congrArg (fun map => map.thenMap (rawRight arity cell (roof := roof) project).value)
      (unit_decode arity cell render.chart insert reads)).trans (rawRight_reads arity cell insert reads))⟩

section Choices

variable (roof : (category arity cell X Y).Obj)

/-- Along the boundary the original physical display is itself the
    chart. All units and names are literally the original ones. -/
def original : Rendering arity cell roof (request arity cell roof) roof.apex.family.kan (Map.identityMap _) rfl where
  chart := {
    family := roof.apex.family
    encode := FamilyMap.identityFamily roof.apex.project
    decode := FamilyMap.identityFamily roof.apex.project
    encode_decode := rfl
    decode_encode := rfl
    encode_preserves := FamilyMap.identity_preserves roof.apex.family.kan
    decode_preserves := FamilyMap.identity_preserves roof.apex.family.kan }
  marked := roof.cover

theorem original_roof : roofOf arity cell (Map.identityMap _) rfl (original arity cell roof) = roof := rfl

def smallChart {E : Context.{u}} (project : Map E (Profile arity cell roof))
    (chosen : Kan Cofibrations.original (over arity cell roof project))
    (small : SignatureNativeRelativeKanSmallness.Small.{u} E) : Chart arity cell roof project chosen where
  family := SignatureNativeSmallKanDisplay.model _ small chosen
  encode := encode _ small
  decode := decode _ small
  encode_decode := encode_decode _ small
  decode_encode := decode_encode _ small
  encode_preserves := SignatureNativeSmallKanDisplay.encode_preserves _ small chosen
  decode_preserves := decode_preserves _ small chosen

variable (done : SignatureNativeRelativeRoofReification.Data arity cell roof)

def reified : Rendering arity cell roof done.project done.chosen done.insert done.reads where
  chart := smallChart arity cell roof done.project done.chosen done.small
  marked := SignatureNativeRelativeRoofReification.left_marked arity cell done

theorem reified_roof : roofOf arity cell done.insert done.reads (reified arity cell roof done) =
    SignatureNativeRelativeRoofReification.completed arity cell done := rfl

end Choices

end
end NatCubical.Glue.Sections.SignatureNativeRelativeRoofRendering
