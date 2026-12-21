import CubicalSignatureNativeDependentFibrations
import CubicalSignatureNativeGuardedCellModelsPullbacks
import CubicalSignatureNativeDependentSortDisplays
import CubicalSignatureNativePointedRoofs

namespace NatCubical.Glue.Sections.SignatureNativeGuardedTerminal

open SignatureIdentityCompiler (Context)
open SignatureNativeGuardedCellModels (Rule)
open SignatureNativeGuardedCellModelsPullbacks (nativeCarrier)
open SignatureNativeDependentSortDisplays (identitySort)
open SignatureNativeDependentFibrations (Chosen)
open SignatureNativePointedRoofs (unitFamily)
open SignatureNativeDependentSorts (Model Arrow matchingTarget matchingMap)
open SignatureNativeGuardedCellFilling (inclusion)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPathFibration
  (pullbackKan)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u

noncomputable section

variable {B : Context.{u}}

private theorem unit_ext {d : Nat} {first next : (unitFamily B).family.total.At d}
    (index : first.1 = next.1) : first = next :=
  Sigma.ext index (heq_of_eq (Subsingleton.elim (α := PUnit.{u+1}) _ _))

def toUnit (value : SignatureNativeUniverseRoofs.Model B) : SignatureNativeUniverseRoofs.Arrow value (unitFamily B) :=
  ⟨⟨fun point => ⟨point.1, PUnit.unit⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

theorem toUnit_unique (value : SignatureNativeUniverseRoofs.Model B)
    (other : SignatureNativeUniverseRoofs.Arrow value (unitFamily B)) : other = toUnit value :=
  FamilyMap.equal_of_value_eq fun point => unit_ext (other.over point)

private def toUnitIso (value : SignatureNativeUniverseRoofs.Model B) :
    Iso value.family.total (value.family.projection.pullback (unitFamily B).family.projection) where
  forward := ⟨fun point => ⟨((toUnit value).value.apply point, point), rfl⟩, fun _ _ => rfl⟩
  backward := value.family.projection.pullbackForget (unitFamily B).family.projection
  backward_forward _ := rfl
  forward_backward point := Subtype.ext (Prod.ext (unit_ext point.property) rfl)

def toUnitKan (value : SignatureNativeUniverseRoofs.Model B) : Kan Cofibrations.original (toUnit value).value := by
  let iso := toUnitIso value
  have equal : iso.over (toUnit value).value =
      value.family.projection.pullbackProjection (unitFamily B).family.projection :=
    Map.equal_of_apply_eq fun point => unit_ext point.property
  exact iso.readKan _ (equal.symm ▸ pullbackKan value.family.projection (unitFamily B).family.projection value.kan)

def terminalSort (B : Context.{u}) : Model B :=
  identitySort (unitFamily B)

def toTerminal (value : Model B) : Arrow value (terminalSort B) :=
  ⟨toUnit value.index, toUnit value.total, FamilyMap.equal_of_value_eq fun point => unit_ext (value.projection.over point)⟩

theorem toTerminal_unique (value : Model B) (other : Arrow value (terminalSort B)) : other = toTerminal value :=
  Arrow.ext (toUnit_unique value.index other.index) (toUnit_unique value.total other.total)

private def terminalIndex (value : Model B) : Map (matchingTarget (toTerminal value)) value.index.family.total :=
  ⟨fun point => point.val.2, fun _ _ => rfl⟩

private def terminalMatchingIso (value : Model B) :
    Iso value.total.family.total (value.projection.value.pullback (terminalIndex value)) where
  forward := ⟨fun point => ⟨((matchingMap (toTerminal value)).apply point, point), rfl⟩, fun point sub =>
    Subtype.ext (Prod.ext ((matchingMap (toTerminal value)).natural point sub) rfl)⟩
  backward := value.projection.value.pullbackForget (terminalIndex value)
  backward_forward _ := rfl
  forward_backward point := Subtype.ext (Prod.ext (Subtype.ext (Prod.ext
    (((toTerminal value).commutes_at point.val.2).symm.trans
      ((congrArg (toUnit value.index).value.apply point.property).trans point.val.1.property))
    point.property)) rfl)

def terminalKan (value : Model B) : Chosen (toTerminal value) where
  index := toUnitKan value.index
  matching := by
    let iso := terminalMatchingIso value
    have equal : iso.over (matchingMap (toTerminal value)) =
        value.projection.value.pullbackProjection (terminalIndex value) := by
      apply Map.equal_of_apply_eq
      intro d point
      exact congrArg (fun (cube : (value.projection.value.pullback (terminalIndex value)).At d) => cube.val.1)
        (iso.forward_backward point)
    exact iso.readKan _ (equal.symm ▸ pullbackKan value.projection.value (terminalIndex value) value.kan)

section Cells

variable (rule : Rule (nativeCarrier B))

def terminal : SignatureNativeGuardedCellModels.Model rule where
  old := terminalSort B
  value := rule.index (terminalSort B)
  over := Map.equal_of_apply_eq fun _ => rfl
  onBoundary := (rule.boundary_over (terminalSort B)).symm

def terminalArrow (source : SignatureNativeGuardedCellModels.Model rule) :
    SignatureNativeGuardedCellModels.Arrow source (terminal rule) where
  old := toTerminal source.old
  preserves := by
    apply Map.equal_of_apply_eq
    intro d point
    have index := congrArg (fun (map : Map (rule.arity.space source.old) source.old.index.family.total) =>
      map.apply point) source.over
    exact ((toTerminal source.old).commutes_at (source.value.apply point)).symm.trans
      ((congrArg (toUnit source.old.index).value.apply index).trans
        (congrArg (fun map => map.apply point) (rule.index_natural (toTerminal source.old))))

theorem terminalArrow_unique (source : SignatureNativeGuardedCellModels.Model rule)
    (other : SignatureNativeGuardedCellModels.Arrow source (terminal rule)) :
    other = terminalArrow rule source :=
  SignatureNativeGuardedCellModels.Arrow.ext (toTerminal_unique source.old other.old)

def terminalArrowKan (source : SignatureNativeGuardedCellModels.Model rule) :
    Chosen (terminalArrow rule source).old :=
  terminalKan source.old

end Cells
end
end NatCubical.Glue.Sections.SignatureNativeGuardedTerminal
