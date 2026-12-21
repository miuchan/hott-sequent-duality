import CubicalSignatureNativeRelativeRoofRenaming
import CubicalSignatureNativePointwiseAnchoredPath
import CubicalSignatureNativeSmallAttachmentHypercovers

namespace NatCubical.Glue.Sections.SignatureNativeRelativeStationaryRoof

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Model Arrow Marked)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentRoofConnector (Marks)
open SignatureNativeSmallAttachmentHypercovers (hypercovers)
open SignatureNativePrefixUniverseModels (matchingMap)
open SignatureNativeRoofExteriorProfiles (category Profile request index)
open SignatureNativeRelativeRoofRendering (Rendering Chart smallChart roofOf rawLeft rawRight)
open SignatureNativeRelativeRoofRenaming (Name rawOriginal)
open SignatureNativeStationaryJointPath (Total parameter exterior)
open SignatureNativeRelativeKanSmallness (Small)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)
open BrownDenominators (UniformFillers)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} (arity : Shape P.paths) (cell : Context.{u})
  {X Y : Model (attachment arity cell)} {R : (category arity cell X Y).Obj}
  {E Q : Context.{u}} (over : Map E Q) (profile : Map Q (Profile arity cell R))

abbrev exteriorIndex := profile.thenMap (index arity cell R)
abbrev sourceProject := over.thenMap profile
abbrev pathProject := (parameter over).thenMap profile

variable {old : Kan Cofibrations.original ((sourceProject arity cell over profile).thenMap (index arity cell R))}
  (atProfile : Kan Cofibrations.original (exteriorIndex arity cell profile))
  (keeps : (⟨over, fun _ => rfl⟩ : FamilyMap ((sourceProject arity cell over profile).thenMap (index arity cell R))
    (exteriorIndex arity cell profile) (Map.identityMap _)).Preserves old atProfile)

abbrev pathKan := SignatureNativePointwiseAnchoredPath.chosen over (exteriorIndex arity cell profile) old atProfile keeps

def canonicalChart (small : Small.{u} E) : Chart arity cell R (pathProject arity cell over profile)
    (pathKan arity cell over profile atProfile keeps) :=
  smallChart arity cell R _ _ (SignatureNativeStationaryJointPath.small over small)

variable {seed : Map R.apex.total E} {reads : seed.thenMap (sourceProject arity cell over profile) = request arity cell R}
  (render : Rendering arity cell R (sourceProject arity cell over profile) old seed reads)
  (pathChart : Chart arity cell R (pathProject arity cell over profile) (pathKan arity cell over profile atProfile keeps))
  (line : RelativeMapHomotopy ((rawOriginal arity cell seed).thenMap over) over)
  (starts : (line.atEnd false).value = rawOriginal arity cell seed)

abbrev endName (side : Bool) : Name arity cell (sourceProject arity cell over profile) seed :=
  ⟨(line.atEnd side).value, Map.equal_of_apply_eq fun point => congrArg profile.apply ((line.atEnd side).over point)⟩

abbrev ends (side : Bool) := SignatureNativeRelativeRoofRenaming.roof arity cell render (endName arity cell over profile line side)

include starts in
theorem lower_roof : ends arity cell over profile render line false = roofOf arity cell seed reads render := by
  have same : endName arity cell over profile line false =
      SignatureNativeRelativeRoofRenaming.original arity cell (sourceProject arity cell over profile) seed := by
    exact SignatureNativeRelativeRoofRenaming.Name.ext arity cell (sourceProject arity cell over profile) seed starts
  exact (congrArg (SignatureNativeRelativeRoofRenaming.roof arity cell render) same).trans
    (SignatureNativeRelativeRoofRenaming.original_roof arity cell render)

abbrev pathName := SignatureNativeStationaryJointPath.name over (rawOriginal arity cell seed) line starts

def apex : Model (attachment arity cell) where
  display := ⟨R.apex.old, pathChart.family⟩
  name := ⟨(pathName arity cell over line starts).thenMap pathChart.encode.value, fun point =>
    (pathChart.encode.over _).trans ((congrArg (index arity cell R).apply
      (congrArg (fun move : Map R.apex.total (Profile arity cell R) => move.apply (R.apex.name.value.apply point)) reads)).trans
        (R.apex.name.over point))⟩

private abbrev jointly (side : Bool) := pathChart.decode.thenFamily
  ((exterior over (exteriorIndex arity cell profile) side).thenFamily render.chart.encode)

private def endpointMove (side : Bool) : FamilyMap (apex arity cell over profile atProfile keeps (reads := reads) pathChart line starts).project
    (ends arity cell over profile render line side).apex.project (arity.change (P.models.id R.apex.old)) where
  value := (jointly arity cell over profile atProfile keeps render pathChart side).value
  over point := ((jointly arity cell over profile atProfile keeps render pathChart side).over point).trans
    (congrArg (fun map => map.apply (pathChart.family.family.projection.apply point)) (arity.change_id R.apex.old)).symm

def endpoint (side : Bool) : Arrow (apex arity cell over profile atProfile keeps (reads := reads) pathChart line starts)
    (ends arity cell over profile render line side).apex where
  display := ⟨P.models.id R.apex.old, endpointMove arity cell over profile atProfile keeps render pathChart line starts side⟩
  reads := (congrArg (fun map => ((pathName arity cell over line starts).thenMap map).thenMap
    ((exterior over (exteriorIndex arity cell profile) side).value.thenMap render.chart.encode.value)) pathChart.encode_decode).trans
    ((congrArg (fun map => map.thenMap render.chart.encode.value)
      (SignatureNativeStationaryJointPath.name_evaluate over (rawOriginal arity cell seed) line starts side)).trans
      ((congrArg (fun map => map.thenMap (ends arity cell over profile render line side).apex.name.value)
        ((attachment arity cell).map_id R.apex.old)).symm))

private theorem preserve_retag {B U V : Context.{u}} {first : Map U B} {next : Map V B}
    {firstKan : Kan Cofibrations.original first} {nextKan : Kan Cofibrations.original next}
    {base₀ base₁ : Map B B} (before : FamilyMap first next base₀) (after : FamilyMap first next base₁)
    (sameBase : base₀ = base₁) (sameValue : before.value = after.value) (known : before.Preserves firstKan nextKan) :
    after.Preserves firstKan nextKan := by
  cases sameBase
  have exactMap : before = after := FamilyMap.equal_of_value_eq fun point => congrArg (fun m => m.apply point) sameValue
  cases exactMap
  intro d box ok
  exact known box ok

theorem endpoint_preserves (side : Bool) :
    (endpoint arity cell over profile atProfile keeps render pathChart line starts side).display.value.Preserves pathChart.family.kan render.chart.family.kan :=
  preserve_retag (jointly arity cell over profile atProfile keeps render pathChart side)
    (endpointMove arity cell over profile atProfile keeps render pathChart line starts side) (arity.change_id R.apex.old).symm rfl
    (FamilyMap.Preserves.thenFamily pathChart.decode_preserves
      (FamilyMap.Preserves.thenFamily
        (SignatureNativePointwiseAnchoredPath.evaluate_preserves over (exteriorIndex arity cell profile) old atProfile keeps side)
        render.chart.encode_preserves))

theorem endpoint_marked (relativeKan : Kan Cofibrations.original over) (side : Bool) :
    Marked (attachment arity cell) (endpoint arity cell over profile atProfile keeps render pathChart line starts side) := by
  let ending := (ends arity cell over profile render line side).apex
  let change := arity.change (P.models.id R.apex.old)
  let into := (change.pullbackProjection ending.project).thenMap render.chart.decode.value
  let back : Map E (change.pullback ending.project) := {
    apply value := ⟨(render.chart.encode.value.apply value, (over.thenMap (exteriorIndex arity cell profile)).apply value),
      (congrArg (fun map => map.apply ((over.thenMap (exteriorIndex arity cell profile)).apply value)) (arity.change_id R.apex.old)).trans
        (render.chart.encode.over value).symm⟩
    natural value sub := Subtype.ext (Prod.ext (render.chart.encode.value.natural value sub)
      ((over.thenMap (exteriorIndex arity cell profile)).natural value sub)) }
  let eval := exterior over (exteriorIndex arity cell profile) side
  refine ⟨P.identityMarked R.apex.old, ⟨?_⟩⟩
  exact UniformFillers.retract (larger := eval.value)
    { intoDomain := pathChart.decode.value
      backDomain := pathChart.encode.value
      intoBase := into
      backBase := back
      intoSquare point := (congrArg (fun map => map.apply (eval.value.apply (pathChart.decode.value.apply point)))
        render.chart.encode_decode).symm
      backSquare point := Subtype.ext (Prod.ext
        (congrArg (fun map : Map (Total over) (Total over) =>
          render.chart.encode.value.apply (eval.value.apply (map.apply point))) pathChart.encode_decode)
        ((pathChart.encode.over point).trans (eval.over point).symm))
      domainCancel point := congrArg (fun map => map.apply point) pathChart.decode_encode
      baseCancel point := Subtype.ext (Prod.ext (congrArg (fun map => map.apply point.val.1) render.chart.decode_encode)
        ((render.chart.decode.over point.val.1).trans
          (point.property.symm.trans (congrArg (fun map => map.apply point.val.2) (arity.change_id R.apex.old))))) }
    (SignatureNativeStationaryJointPath.uniform over relativeKan side)

private theorem fixed_leg {T : Model (attachment arity cell)}
    (leg : (side : Bool) → Arrow (ends arity cell over profile render line side).apex T)
    (factor : Map (Profile arity cell R) T.total)
    (sameOld : ∀ side, (leg side).old = (leg false).old)
    (sameValue : ∀ side, (leg side).value = render.chart.decode.value.thenMap ((sourceProject arity cell over profile).thenMap factor))
    (side : Bool) :
    (endpoint arity cell over profile atProfile keeps render pathChart line starts side).thenDo (leg side) =
      (endpoint arity cell over profile atProfile keeps render pathChart line starts false).thenDo (leg false) := by
  apply Arrow.ext (congrArg (P.models.thenDo (P.models.id R.apex.old)) (sameOld side))
  apply Map.equal_of_apply_eq
  intro d point
  let physical := pathChart.decode.value.apply point
  let atEnd := fun side => (exterior over (exteriorIndex arity cell profile) side).value.apply physical
  have readsLeg (s : Bool) : (leg s).value.apply ((endpoint arity cell over profile atProfile keeps render pathChart line starts s).value.apply point) =
      factor.apply (profile.apply (over.apply (atEnd s))) :=
    (congrArg (fun map => map.apply ((endpoint arity cell over profile atProfile keeps render pathChart line starts s).value.apply point))
      (sameValue s)).trans (congrArg (fun value => factor.apply (profile.apply (over.apply value)))
        (congrArg (fun map => map.apply (atEnd s)) render.chart.encode_decode))
  have fixed := ((SignatureNativeStationaryJointPath.evaluate over side).over physical).trans
    ((SignatureNativeStationaryJointPath.evaluate over false).over physical).symm
  exact (readsLeg side).trans ((congrArg (fun value => factor.apply (profile.apply value)) fixed).trans (readsLeg false).symm)

/-- A common marked roof for the two actual named endpoint roofs. -/
def common (relativeKan : Kan Cofibrations.original over) : (category arity cell X Y).Obj where
  apex := apex arity cell over profile atProfile keeps (reads := reads) pathChart line starts
  left := (endpoint arity cell over profile atProfile keeps render pathChart line starts false).thenDo
    (ends arity cell over profile render line false).left
  right := (endpoint arity cell over profile atProfile keeps render pathChart line starts false).thenDo
    (ends arity cell over profile render line false).right
  cover := (hypercovers (attachment arity cell)).composition
    (endpoint_marked arity cell over profile atProfile keeps render pathChart line starts relativeKan false)
    (ends arity cell over profile render line false).cover

def evaluation (relativeKan : Kan Cofibrations.original over) (side : Bool) :
    (category arity cell X Y).Hom (common arity cell over profile atProfile keeps render pathChart line starts relativeKan)
      (ends arity cell over profile render line side) where
  value := endpoint arity cell over profile atProfile keeps render pathChart line starts side
  left := fixed_leg arity cell over profile atProfile keeps render pathChart line starts
    (fun s => (ends arity cell over profile render line s).left) (SignatureNativeRoofExteriorProfiles.left arity cell R).value
    (fun _ => rfl) (fun _ => rfl) side
  right := fixed_leg arity cell over profile atProfile keeps render pathChart line starts
    (fun s => (ends arity cell over profile render line s).right) (SignatureNativeRoofExteriorProfiles.right arity cell R).value
    (fun _ => rfl) (fun _ => rfl) side

end
end NatCubical.Glue.Sections.SignatureNativeRelativeStationaryRoof
