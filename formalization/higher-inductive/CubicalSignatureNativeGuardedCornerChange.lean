import CubicalSignatureNativeGuardedCellCorners

namespace NatCubical.Glue.Sections.SignatureNativeGuardedCornerChange

open SignatureIdentityCompiler (Context)
open SignatureNativeGuardedCellFilling (faceContext inclusion)
open SignatureNativeGuardedCellCorners (Goal corner precompose)
open SignatureNativePointedChoiceFilling (maps)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u

variable {S T E A P : Context.{u}} {source : CofibrantParameterFace Cofibrations.original S}
  {target : CofibrantParameterFace Cofibrations.original T}

/-- A strict chart keeps the original guard inclusion as well as the
    full cube, so its comparison fixes both mapping coordinates. -/
structure Change (source : CofibrantParameterFace Cofibrations.original S)
    (target : CofibrantParameterFace Cofibrations.original T) where
  whole : Iso S T
  guard : Iso (faceContext source) (faceContext target)
  commutes : guard.forward.thenMap (inclusion target) = (inclusion source).thenMap whole.forward

variable (change : Change source target)

def Change.symm : Change target source where
  whole := change.whole.symm
  guard := change.guard.symm
  commutes := Map.equal_of_apply_eq fun point =>
    ((change.whole.backward_forward ((inclusion source).apply (change.guard.backward.apply point))).symm).trans
      (congrArg change.whole.backward.apply
        ((congrArg (fun f => f.apply (change.guard.backward.apply point)) change.commutes).symm.trans
          (congrArg (inclusion target).apply (change.guard.forward_backward point))))

variable (over : Map E A)

private theorem guard_project {d : Nat} (point : (Goal target over).At d) :
    ((precompose change.guard.forward E).apply point.val.2).thenMap over =
      (precompose (inclusion source) A).apply ((precompose change.whole.forward A).apply point.val.1) := by
  apply Map.equal_of_apply_eq
  intro e site
  exact (congrArg (fun f => f.apply (change.guard.forward.apply site.1, site.2)) point.property).trans
    (congrArg (fun x => point.val.1.apply (x, site.2)) (congrArg (fun f => f.apply site.1) change.commutes))

/-- Pull the entire compatible guard request through the strict chart. -/
def goal : Map (Goal target over) (Goal source over) where
  apply point := ⟨((precompose change.whole.forward A).apply point.val.1,
    (precompose change.guard.forward E).apply point.val.2), guard_project change over point⟩
  natural _ _ := Subtype.ext rfl

private theorem precompose_inverse {S T U : Context.{u}} (iso : Iso S T) {d : Nat}
    (cube : SignatureNativePointedChoiceFilling.Cube T U d) :
    (precompose iso.backward U).apply ((precompose iso.forward U).apply cube) = cube :=
  Map.equal_of_apply_eq fun place => congrArg (fun site => cube.apply (site, place.2)) (iso.forward_backward place.1)

private theorem goal_inverse {d : Nat} (value : (Goal target over).At d) :
    (goal change.symm over).apply ((goal change over).apply value) = value :=
  Subtype.ext (Prod.ext (precompose_inverse change.whole value.val.1) (precompose_inverse change.guard value.val.2))

theorem corner_commutes : (precompose change.whole.forward E).thenMap (corner source over) =
    (corner target over).thenMap (goal change over) := by
  apply Map.equal_of_apply_eq
  intro d cube
  apply Subtype.ext
  refine Prod.ext rfl (Map.equal_of_apply_eq fun site => ?_)
  exact congrArg (fun point => cube.apply (point, site.2))
    (congrArg (fun f => f.apply site.1) change.commutes).symm

variable (request : Map P (Goal target over))

abbrev Earlier := (corner target over).pullback request
abbrev Recharted := (corner source over).pullback (request.thenMap (goal change over))

private def rechart : Map (Earlier over request) (Recharted change over request) where
  apply item := ⟨(item.val.1, (precompose change.whole.forward E).apply item.val.2),
    (congrArg (fun f => f.apply item.val.2) (corner_commutes change over)).trans (congrArg (goal change over).apply item.property)⟩
  natural _ _ := Subtype.ext rfl

private def recover : Map (Recharted change over request) (Earlier over request) where
  apply item := ⟨(item.val.1, (precompose change.whole.backward E).apply item.val.2),
    ((congrArg (fun f => f.apply item.val.2) (corner_commutes change.symm over)).trans
      (congrArg (goal change.symm over).apply item.property)).trans (goal_inverse change over (request.apply item.val.1))⟩
  natural _ _ := Subtype.ext rfl

/-- Strict isomorphism of the full mapping fibres. The exterior
    parameter and each of the actual named guard values are retained. -/
def fibreIso : Iso (Earlier over request) (Recharted change over request) where
  forward := rechart change over request
  backward := recover change over request
  backward_forward point := Subtype.ext (Prod.ext rfl (precompose_inverse change.whole point.val.2))
  forward_backward point := Subtype.ext (Prod.ext rfl (precompose_inverse change.whole.symm point.val.2))

end NatCubical.Glue.Sections.SignatureNativeGuardedCornerChange
