import CubicalSignatureNativeTorusCheckedHornNames
import CubicalSignatureNativeTorusSweepMaps
import CubicalSignatureNativeTorusSweepComparison

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusSweep

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeTorusCompositeSource (PrefixRead)
open SignatureNativeTorusCheckedFillers (data)
open SignatureNativeTorusCheckedHornNames (selectedAt)
open SignatureNativeTorusHornAttachment (FilledWedge)
open SignatureNativeTorusCommonAttachments (base collapse rotate)
open SignatureNativeTorusSweepMaps (restrictEnd uniform)
open SignatureNativeTorusSweepComparison (geometric globular geometricUniform globularUniform)
open SignatureNativeGuardedCellCorners (onePoint)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators (UniformFillers)

universe u

noncomputable section

variable {host : Host.{u}} {scope : Scope.{u}} (reader : PrefixRead host scope)

private def zeroName : Map onePoint.{u+1} (representable 0) := ⟨fun _ => Quot.mk _ Fin.elim0,
  fun _ _ => congrArg (Quot.mk _) (funext fun axis => axis.elim0)⟩

variable (parameter : scope.total.At 0)

private abbrev site := zeroName.{u}.thenMap (nameMap parameter)

private abbrev original := Russell.decodeFibrant reader.domain.name

abbrev fibre := (original reader).reindex (site parameter)

private abbrev cap : Map FilledWedge.{u} (SignatureNativePrefixRelativeMapSpaces.Product FilledWedge onePoint.{u+1}) :=
  ⟨fun point => (point, PUnit.unit), fun _ _ => rfl⟩

private abbrev selected := cap.thenMap (selectedAt reader (site parameter)).value

private theorem selected_fits {d : Nat} (point : FilledWedge.{u}.At d) :
    (original reader).family.projection.apply ((selected reader parameter).apply point) =
      (site parameter).apply ((base FilledWedge.{u}).apply point) :=
  (selectedAt reader (site parameter)).over (point, PUnit.unit)

/-- Record both whole checker-selected composition horns in the
    actual Kan fibre at one original parameter. -/
def recorded : Map FilledWedge.{u} (fibre reader parameter).family.total :=
  liftMap ((original reader).family.reindexLift (site parameter)) (base FilledWedge)
    (selected reader parameter) (selected_fits reader parameter)

theorem recorded_reads : (recorded reader parameter).thenMap
      ((original reader).family.reindexFamilyMap (site parameter)).value = selected reader parameter :=
  Map.equal_of_apply_eq fun point => ((original reader).family.reindexLift (site parameter)).lift_value _ _
    (selected_fits reader parameter point)

private def fibreKan : Kan Cofibrations.original (base (fibre reader parameter).family.total) :=
  let equality : (fibre reader parameter).family.projection = base (fibre reader parameter).family.total :=
    Map.equal_of_apply_eq fun point => by cases point.1; rfl
  equality ▸ (fibre reader parameter).kan

/-- The geometric-to-adjacent sweep retains both actual checked
    fillers, with uniform lifts at each signed observation. -/
def collapseUniform (side : Bool) : UniformFillers
    (over := restrictEnd (recorded reader parameter) collapse side) Cofibrations.original :=
  uniform (recorded reader parameter) collapse side (fibreKan reader parameter)

/-- The adjacent-to-globular sweep uses the very same recorded data
    and retains the entire native fibre at both ends. -/
def rotateUniform (side : Bool) : UniformFillers
    (over := restrictEnd (recorded reader parameter) rotate side) Cofibrations.original :=
  uniform (recorded reader parameter) rotate side (fibreKan reader parameter)

/-- A single span reads the geometric and globular models respectively,
    while retaining both checker-selected fillings at this parameter. -/
def geometricComparison : UniformFillers (over := geometric (recorded reader parameter)) Cofibrations.original :=
  geometricUniform (recorded reader parameter) (fibreKan reader parameter)

def globularComparison : UniformFillers (over := globular (recorded reader parameter)) Cofibrations.original :=
  globularUniform (recorded reader parameter) (fibreKan reader parameter)

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusSweep
