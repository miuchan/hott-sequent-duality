import CubicalSignatureNativeRelativeReedyStationaryCharts
import CubicalSignatureNativeRelativeStationaryMaps

namespace NatCubical.Glue.Sections.SignatureNativeRelativeStationaryUpperRetag

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Model)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeRoofExteriorProfiles (category Profile request index)
open SignatureNativeRelativeRoofRendering (Rendering)
open SignatureNativeRelativeRoofRenderingMaps (Move)
open SignatureNativeRelativeRoofRenaming (Name)
open SignatureNativeRelativeReedyStationaryCharts (retagRender)
open SignatureNativeRelativeStationaryMaps (Vertex Edge)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} (arity : Shape P.paths) (cell : Context.{u})
  {X Y : Model (attachment arity cell)}
  {R : (category arity cell X Y).Obj} {E : Context.{u}}
  {first next : Map E (Profile arity cell R)} (same : first = next)
  {seed : Map R.apex.total E}

/-- Restore the original profile tag of a whole raw endpoint name. -/
def onOriginal (name : Name arity cell next seed) : Name arity cell first seed := by
  cases same
  exact name

theorem onOriginal_value (name : Name arity cell next seed) :
    (onOriginal arity cell same name).value = name.value := by
  cases same
  rfl

variable {kan : Kan Cofibrations.original (first.thenMap (index arity cell R))}
  {reads : seed.thenMap first = request arity cell R}
  (render : Rendering arity cell R first kan seed reads) (name : Name arity cell next seed)

/-- An exterior-profile retag retains the whole renamed roof and its actual displayed legs. -/
theorem roof_retag :
    SignatureNativeRelativeRoofRenaming.roof arity cell (retagRender arity cell same render) name =
      SignatureNativeRelativeRoofRenaming.roof arity cell render (onOriginal arity cell same name) := by
  cases same
  rfl

section Maps

variable {T : (category arity cell X Y).Obj} {F : Context.{u}}
  {target firstTarget : Map F (Profile arity cell T)} (sameTarget : firstTarget = target)
  {targetKan : Kan Cofibrations.original (firstTarget.thenMap (index arity cell T))}
  {targetSeed : Map T.apex.total F} {targetReads : targetSeed.thenMap firstTarget = request arity cell T}
  (targetRender : Rendering arity cell T firstTarget targetKan targetSeed targetReads)
  (edge : (category arity cell X Y).Hom R T)
  (before : Move arity cell edge first firstTarget seed targetSeed)
  (after : Move arity cell edge next target seed targetSeed)

/-- The actual displayed refinement depends on the raw map, with the
    profile tags removed by the two exact rendering charts. -/
theorem map_display (sameValue : after.value = before.value) :
    HEq (SignatureNativeRelativeRoofRenderingMaps.map arity cell (retagRender arity cell same render)
      (retagRender arity cell sameTarget targetRender) edge after).value.display
      (SignatureNativeRelativeRoofRenderingMaps.map arity cell render targetRender edge before).value.display := by
  cases same
  cases sameTarget
  cases before
  cases after
  cases sameValue
  rfl

/-- The same display equation holds after identifying the original refinement index. -/
theorem map_display_original (other : (category arity cell X Y).Hom R T)
    (otherMove : Move arity cell other next target seed targetSeed)
    (original : other = edge) (sameValue : otherMove.value = before.value) :
    HEq (SignatureNativeRelativeRoofRenderingMaps.map arity cell (retagRender arity cell same render)
      (retagRender arity cell sameTarget targetRender) other otherMove).value.display
      (SignatureNativeRelativeRoofRenderingMaps.map arity cell render targetRender edge before).value.display := by
  cases original
  exact map_display arity cell same render sameTarget targetRender edge before otherMove sameValue

end Maps

variable {a b : Vertex arity cell (X := X) (Y := Y)} (step : Edge a b)

/-- Both time faces of the stationary refinement have the original displayed arrow. -/
theorem endpoint_display (side : Bool) :
    HEq (step.endpoints side).value.display
      (SignatureNativeRelativeRoofRenderingMaps.map arity cell a.render b.render step.original step.raw).value.display :=
  HEq.rfl

end
end NatCubical.Glue.Sections.SignatureNativeRelativeStationaryUpperRetag
