import CubicalSignatureNativeMixedPrefixes
import CubicalSignatureNativePrefixUniverseMatchingComposition

namespace NatCubical.Glue.Sections.SignatureNativePrefixUniverseVerticalMaps

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixUniverseModels (Model Arrow matchingMap matchingTarget)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open CubicalMaps (Iso)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} (old : P.models.Obj)

abbrev hold (A : Fibrant.{u+1,u} (S.space old)) : Model S := ⟨old, A⟩

def write {A D : Fibrant.{u+1,u} (S.space old)} (f : SignatureNativeUniverseRoofs.Arrow A D) :
    Arrow (hold old A) (hold old D) :=
  ⟨P.models.id old, ⟨f.value, fun point =>
    (f.over point).trans (congrArg (fun m => m.apply point.1) (S.change_id old)).symm⟩⟩

def read {A D : Fibrant.{u+1,u} (S.space old)} (f : Arrow (hold old A) (hold old D))
    (overId : f.old = P.models.id old) : SignatureNativeUniverseRoofs.Arrow A D :=
  ⟨f.value.value, fun point => (f.value.over point).trans
    ((congrArg (fun a => (S.change a).apply point.1) overId).trans
      (congrArg (fun m => m.apply point.1) (S.change_id old)))⟩

theorem write_read {A D : Fibrant.{u+1,u} (S.space old)}
    (f : Arrow (hold old A) (hold old D)) (overId : f.old = P.models.id old) :
    write old (read old f overId) = f :=
  SignatureNativePrefixUniverseModels.Arrow.ext overId.symm rfl

private def chart {A D : Fibrant.{u+1,u} (S.space old)} (f : SignatureNativeUniverseRoofs.Arrow A D) :
    Iso D.family.total (matchingTarget (write old f)) where
  forward := ⟨fun point => ⟨(point, point.1), congrArg (fun m => m.apply point.1) (S.change_id old)⟩,
    fun _ _ => rfl⟩
  backward := (S.change (P.models.id old)).pullbackProjection D.family.projection
  backward_forward _ := rfl
  forward_backward point := Subtype.ext (Prod.ext rfl (point.property.symm.trans
    (congrArg (fun m => m.apply point.val.2) (S.change_id old))))

private def isoUniform {X Y : Context.{u}} (e : Iso X Y) :
    UniformFillers (over := e.forward) Cofibrations.original :=
  UniformFillers.retract (larger := Map.identityMap Y) {
    intoDomain := e.forward
    backDomain := e.backward
    intoBase := Map.identityMap Y
    backBase := Map.identityMap Y
    intoSquare _ := rfl
    backSquare := e.forward_backward
    domainCancel := e.backward_forward
    baseCancel _ := rfl } (UniformFillers.identity Y Cofibrations.original)

/-- Over the identity of the earlier model, the literal relative
    matching mark is equivalent to the original fixed-base mark. -/
theorem write_marked {A D : Fibrant.{u+1,u} (S.space old)}
    (f : SignatureNativeUniverseRoofs.Arrow A D) :
    (P.adjoinUniverse S).Marked (write old f) ↔ SignatureNativeUniverseRoofs.Marked f := by
  let e := chart old f
  have out : (matchingMap (write old f)).thenMap e.backward = f.value := rfl
  have inside : f.value.thenMap e.forward = matchingMap (write old f) := by
    apply Map.equal_of_apply_eq
    intro d point
    exact Subtype.ext (Prod.ext rfl (f.over point))
  constructor
  · rintro ⟨_, ⟨uniform⟩⟩
    exact ⟨out ▸ uniform.compose (isoUniform ⟨e.backward, e.forward, e.forward_backward, e.backward_forward⟩)⟩
  · rintro ⟨uniform⟩
    exact ⟨P.identityMarked old, ⟨inside ▸ uniform.compose (isoUniform e)⟩⟩

end
end NatCubical.Glue.Sections.SignatureNativePrefixUniverseVerticalMaps
