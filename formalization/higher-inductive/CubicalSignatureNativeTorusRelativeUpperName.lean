import CubicalSignatureNativeRelativeProfileMotionReadback
import CubicalSignatureNativeRelativeStationaryRoof
import CubicalSignatureNativeSmallAttachmentReselectedAnchor

namespace NatCubical.Glue.Sections.SignatureNativeTorusRelativeUpperName

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeSmallAttachmentModels (Model Arrow)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativePrefixRelativeMapSpaces (Product)
open SignatureNativeRoofExteriorProfiles (category Profile request index)
open SignatureNativeRelativeRoofRendering (Rendering)
open SignatureNativeRelativeProfileMotionReadback (geometric rawChart)
open SignatureNativeTorusMotionCharts (domain swap renderedName selected_reads)
open SignatureNativeSmallAttachmentReselectedAnchor (readName)
open SignatureNativeCheckedTorusAnchorNameReadback (keepsDisplay)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

private abbrev applied := attachment site.input Globular.{u}
private abbrev closed (X Y : Model (applied site)) := category site.input Globular.{u} X Y

variable {X Y : Model (applied site)} {R : (closed site X Y).Obj} {E : Context.{u}}
  {project : Map E (Profile site.input Globular.{u} R)}
  {chosen : Kan Cofibrations.original (project.thenMap (index site.input Globular.{u} R))}
  {seed : Map R.apex.total E} {reads : seed.thenMap project = request site.input Globular.{u} R}
  (render : Rendering site.input Globular.{u} R project chosen seed reads)
  (named : SignatureNativeCheckedTorusAnchorNameReadback.Name site host converts (geometric site render).apex)

abbrev readRaw : Map ((applied site).total R.apex.old) E :=
  (swap.thenMap ((domain site host converts (geometric site render)).thenMap named.value)).thenMap
    (rawChart site host converts render)

private theorem retag_read {A B : Model (applied site)} (same : A.display = B.display) :
    HEq (readName (chosen := A) (original := B) same).value A.name.value := by
  cases A
  cases B
  cases same
  rfl

private theorem model_read {A B : Model (applied site)} (display : A.display = B.display)
    (named : HEq A.name.value B.name.value) : A = B := by
  cases A
  cases B
  cases display
  have names := FamilyMap.equal_of_value_eq fun p => congrArg (fun m => m.apply p) (eq_of_heq named)
  cases names
  rfl

variable (endName : SignatureNativeRelativeRoofRenaming.Name site.input Globular.{u} project seed)

/-- Re-encoding a raw endpoint identifies the entire renamed display
    with the literal rendering of its selected checker name. -/
theorem endpoint_model (endpoint : endName.value = readRaw site host converts render named) :
    (SignatureNativeRelativeRoofRenaming.roof site.input Globular.{u} render endName).apex =
      SignatureNativeTorusMotionCharts.render site host converts (geometric site render) named := by
  let seen := SignatureNativeTorusMotionCharts.render site host converts (geometric site render) named
  let fixed := renderedName site host converts (geometric site render) named
  let prior : (SignatureNativeRelativeRoofRenaming.roof site.input Globular.{u} render endName).apex.display = seen.display :=
    (keepsDisplay site host converts (geometric site render).apex named).symm
  have names : endName.value.thenMap render.chart.encode.value = fixed.value := by
    apply Map.equal_of_apply_eq
    intro d point
    let q : (Product Globular.{u} (site.input.space R.apex.old)).At d := (point.2, point.1)
    have exactRaw : endName.value.apply point = render.chart.decode.value.apply (fixed.value.apply point) :=
      (congrArg (fun m : Map ((applied site).total R.apex.old) E => m.apply point) endpoint).trans
        (congrArg render.chart.decode.value.apply
          (congrArg (fun m : Map (Product Globular.{u} (site.input.space R.apex.old)) (geometric site render).apex.total =>
            m.apply q) (selected_reads site host converts (geometric site render) named)))
    exact (congrArg render.chart.encode.value.apply exactRaw).trans
      (congrArg (fun m => m.apply (fixed.value.apply point)) render.chart.decode_encode)
  exact model_read site prior ((heq_of_eq names).trans
    (retag_read site (keepsDisplay site host converts (geometric site render).apex named)))

private theorem arrow_read {A A' B B' : Model (applied site)} {first : Arrow A B} {next : Arrow A' B'}
    (source : A = A') (target : B = B') (read : HEq first.display next.display) : HEq first next := by
  cases source
  cases target
  have same := eq_of_heq read
  exact heq_of_eq (Arrow.ext (congrArg (fun f => f.old) same) (congrArg (fun f => f.value.value) same))

theorem roof_read {first next : (closed site X Y).Obj} (apex : first.apex = next.apex)
    (left : HEq first.left.display next.left.display) (right : HEq first.right.display next.right.display) : first = next := by
  have l := arrow_read site (first := first.left) (next := next.left) apex rfl left
  have r := arrow_read site (first := first.right) (next := next.right) apex rfl right
  cases first
  cases next
  cases apex
  cases eq_of_heq l
  cases eq_of_heq r
  rfl

/-- Reading the endpoint name and the two unchanged displayed legs identifies the whole selected roof. -/
theorem endpoint_roof (endpoint : endName.value = readRaw site host converts render named) (target : (closed site X Y).Obj)
    (apex : SignatureNativeTorusMotionCharts.render site host converts (geometric site render) named = target.apex)
    (left : HEq (geometric site render).left.display target.left.display)
    (right : HEq (geometric site render).right.display target.right.display) :
    SignatureNativeRelativeRoofRenaming.roof site.input Globular.{u} render endName = target :=
  roof_read site ((endpoint_model site host converts render named endName endpoint).trans apex) left right

end
end NatCubical.Glue.Sections.SignatureNativeTorusRelativeUpperName
