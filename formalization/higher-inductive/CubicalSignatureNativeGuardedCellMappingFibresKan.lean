import CubicalSignatureNativeGuardedCellMappingFibres
import CubicalSignatureNativeGuardedCellCornerKan

namespace NatCubical.Glue.Sections.SignatureNativeGuardedCellModels

open SignatureIdentityCompiler (Context)
open SignatureNativeGuardedCellCorners (onePoint fixedRequest corner)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths
  (paths)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPathFibration
  (pullbackKan RelativeEnds relativeEnds relativeEndsMap relativeEndsKan)

universe u x y

noncomputable section

section JointEndpoints

variable {V : Context.{u}} (over : Map V onePoint.{u+1})

private theorem onePoint_equal {rank : Nat} (first next : (onePoint.{u+1}).At rank) : first = next := by
  cases first
  cases next
  rfl

/-- A pair of endpoints over the unique base line is a literal relative
    endpoint problem over the terminal context. -/
def nameEnds : Map (two V) (relativeEnds over) where
  apply points := ⟨PUnit.unit, points, fun _ => onePoint_equal _ _⟩
  natural _ _ := RelativeEnds.ext over rfl rfl

theorem nameEnds_read : (endRead V).thenMap (nameEnds over) = relativeEndsMap over :=
  Map.equal_of_apply_eq fun _ => RelativeEnds.ext over (onePoint_equal _ _) rfl

abbrev endpointPullback := (relativeEndsMap over).pullback (nameEnds over)

def endpointPullbackIso : Iso (paths V) (endpointPullback over) where
  forward :=
    ⟨fun line => ⟨((endRead V).apply line, line), (congrArg (fun map => map.apply line) (nameEnds_read over)).symm⟩,
      fun line sub => Subtype.ext (Prod.ext ((endRead V).natural line sub) rfl)⟩
  backward := ⟨fun point => point.val.2, fun _ _ => rfl⟩
  backward_forward _ := rfl
  forward_backward point := Subtype.ext (Prod.ext (congrArg RelativeEnds.point point.property) rfl)

theorem endpointPullbackIso_projection :
    (endpointPullbackIso over).over (endRead V) = (relativeEndsMap over).pullbackProjection (nameEnds over) :=
  Map.equal_of_apply_eq fun point => congrArg RelativeEnds.point point.property

/-- The map reading both endpoints of the whole actual path is relative Kan. -/
def endReadKan (chosen : Kan Cofibrations.original over) : Kan Cofibrations.original (endRead V) :=
  (endpointPullbackIso over).readKan (endRead V)
    (cast (congrArg (Kan Cofibrations.original) (endpointPullbackIso_projection over).symm)
      (pullbackKan (relativeEndsMap over) (nameEnds over) (relativeEndsKan over chosen)))

end JointEndpoints

section Guarded

variable {B : Context.{u}} {C : SortCategory.{x,y}} {carrier : Functor C (SignatureNativeDependentSorts.category B)}
  {rule : Rule carrier} (source target : Model rule) (arrow : C.Hom source.old target.old)

private abbrev request :=
  fixedRequest (rule.arity.face source.old) (carrier.obj target.old).projection.value
    (comparisonIndex source target arrow) (comparisonBoundary source target arrow)
    (comparisonBoundary_over source target arrow)

abbrev valuesProjection : Map (values source target arrow) onePoint.{u+1} :=
  (corner (rule.arity.face source.old) (carrier.obj target.old).projection.value).pullbackProjection
    (request source target arrow)

/-- The exact guarded values over the specified index form a fibrant space. -/
def valuesKan : Kan Cofibrations.original (valuesProjection source target arrow) :=
  pullbackKan _ (request source target arrow)
    (SignatureNativeGuardedCellCornerKan.kan (rule.arity.face source.old) _ (carrier.obj target.old).kan)

abbrev witnessesProjection : Map (witnesses source target arrow) onePoint.{u+1} :=
  (endRead (values source target arrow)).pullbackProjection (ends source target arrow)

/-- The whole guarded preservation witnesses between the two selected
    constructor values form the actual Kan joint-endpoint fibre. -/
def witnessesKan : Kan Cofibrations.original (witnessesProjection source target arrow) :=
  pullbackKan (endRead (values source target arrow)) (ends source target arrow)
    (endReadKan (valuesProjection source target arrow) (valuesKan source target arrow))

end Guarded

end
end NatCubical.Glue.Sections.SignatureNativeGuardedCellModels
