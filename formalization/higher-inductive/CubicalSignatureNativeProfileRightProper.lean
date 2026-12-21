import CubicalSignatureNativeUpperPathUniform
import CubicalSignatureNativeRelativeMappingPathContraction
import CubicalSignatureNativeGuardedCellModelsPullbacks

namespace NatCubical.Glue.Sections.SignatureNativeProfileRightProper

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Arrow)
open SignatureNativeUniverseMappingPaths (literal triples pack unpack pack_unpack unpack_pack last trajectory_last)
open SignatureNativeGuardedCellModelsPullbacks (TotalPullback)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open BrownMappingPaths (paths endpoint relativeLower)
open CubicalMaps (Iso)
open SignatureNativeUpperPathUniform (relativeUpper)
open SignatureNativeRelativeMappingPathContraction (QuasiInverse)

universe u

noncomputable section

variable {K : Context.{u}} {R A B C : Fibrant.{u+1,u} K}
  (q : Arrow A B) (p : Arrow C B) (left : Arrow R A) (right : Arrow R C)
  (cone : TotalPullback q.value p.value left.value right.value)

private theorem lowerCube {M N : Fibrant.{u+1,u} K} {map : Arrow M N} {d : Nat}
    (point : (literal map).At d) : N.family.total.restrict point.val.2 (CubeSub.close false) = map.value.apply point.val.1 :=
  congrArg (fun point => point.val.1) point.property

private theorem profileLine {M N : Fibrant.{u+1,u} K} {map : Arrow M N} {d : Nat}
    (point : (literal map).At d) : point.val.2.1 = K.restrict point.val.1.1 CubeSub.weaken :=
  congrArg (fun point => point.val.2) point.property

private def finalLiteral {M N : Fibrant.{u+1,u} K} (f : Arrow M N) : Map (literal f) N.family.total where
  apply point := (endpoint N.family.total true).apply point.val.2
  natural point sub := (endpoint N.family.total true).natural point.val.2 sub

private theorem final_read {M N : Fibrant.{u+1,u} K} (f : Arrow M N) {d : Nat}
    (point : (triples f).family.total.At d) :
    (finalLiteral f).apply ((pack f).apply point) = (last f).value.apply point :=
  congrArg (fun map => map.value.apply point) (trajectory_last f)

private def finalLiteralUniform {M N : Fibrant.{u+1,u} K} (f : Arrow M N)
    (uniform : UniformFillers (over := (last f).value) Cofibrations.original) :
    UniformFillers (over := finalLiteral f) Cofibrations.original :=
  UniformFillers.retract {
    intoDomain := unpack f
    backDomain := pack f
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare point := (final_read f ((unpack f).apply point)).symm.trans
      (congrArg (finalLiteral f).apply (pack_unpack f point))
    backSquare := final_read f
    domainCancel := pack_unpack f
    baseCancel _ := rfl } uniform

private def mapped : Map (literal right) (literal q) where
  apply point := ⟨(left.value.apply point.val.1, p.value.apply point.val.2), Subtype.ext (Prod.ext
    ((p.value.natural point.val.2 (CubeSub.close false)).trans
      ((congrArg p.value.apply (lowerCube point)).trans
        (congrArg (fun map => map.apply point.val.1) cone.square).symm))
    ((p.over point.val.2).trans ((profileLine point).trans
      (congrArg (fun name => K.restrict name CubeSub.weaken) (left.over point.val.1)).symm)))⟩
  natural point sub := Subtype.ext (Prod.ext (left.value.natural point.val.1 sub) (p.value.natural point.val.2 sub.lift))

private abbrev Joint := (finalLiteral q).pullback p.value

private def request : Map (Joint q p) ((endpoint B.family.total true).pullback p.value) where
  apply point := ⟨(point.val.1, point.val.2.val.2), point.property⟩
  natural _ _ := rfl

private abbrev Lift := (relativeUpper p.value).pullback (request q p)

private def intoLift : Map (literal right) (Lift q p) where
  apply point := ⟨(⟨((finalLiteral right).apply point, (mapped q p left right cone).apply point),
    p.value.natural point.val.2 (CubeSub.close true)⟩, point.val.2), rfl⟩
  natural point sub := Subtype.ext (Prod.ext (Subtype.ext (Prod.ext ((finalLiteral right).natural point sub)
    ((mapped q p left right cone).natural point sub))) rfl)

private theorem pathFits {d : Nat} (point : (Lift q p).At d) : p.value.apply point.val.2 = point.val.1.val.2.val.2 :=
  congrArg (fun x => x.val.2) point.property

private theorem capFits {d : Nat} (point : (Lift q p).At d) :
    p.value.apply ((endpoint C.family.total false).apply point.val.2) = q.value.apply point.val.1.val.2.val.1 :=
  (p.value.natural point.val.2 (CubeSub.close false)).symm.trans
    ((congrArg (fun line => (endpoint B.family.total false).apply line) (pathFits q p point)).trans
      (lowerCube point.val.1.val.2))

private def lowerPair {d : Nat} (point : (Lift q p).At d) : (p.value.pullback q.value).At d :=
  ⟨(point.val.1.val.2.val.1, (endpoint C.family.total false).apply point.val.2), capFits q p point⟩

private theorem pair_natural {d e : Nat} (point : (Lift q p).At d) (sub : CubeSub d e) :
    lowerPair q p ((Lift q p).restrict point sub) = (p.value.pullback q.value).restrict (lowerPair q p point) sub :=
  Subtype.ext (Prod.ext rfl ((endpoint C.family.total false).natural point.val.2 sub).symm)

private theorem retainedLeft {d : Nat} (point : (Lift q p).At d) :
    left.value.apply (cone.unpack.apply (lowerPair q p point)) = point.val.1.val.2.val.1 :=
  congrArg (fun map => map.apply (lowerPair q p point)) cone.unpack_left

private theorem retainedRight {d : Nat} (point : (Lift q p).At d) :
    right.value.apply (cone.unpack.apply (lowerPair q p point)) = (endpoint C.family.total false).apply point.val.2 :=
  congrArg (fun map => map.apply (lowerPair q p point)) cone.unpack_right

private def fromLift : Map (Lift q p) (literal right) where
  apply point := ⟨(cone.unpack.apply (lowerPair q p point), point.val.2), Subtype.ext (Prod.ext
    (retainedRight q p left right cone point).symm
    ((p.over point.val.2).symm.trans
      ((congrArg Sigma.fst (pathFits q p point)).trans ((profileLine point.val.1.val.2).trans
        (congrArg (fun name => K.restrict name CubeSub.weaken)
          ((congrArg Sigma.fst (retainedLeft q p left right cone point)).symm.trans
            (left.over (cone.unpack.apply (lowerPair q p point)))))))))⟩
  natural point sub := Subtype.ext (Prod.ext
    ((cone.unpack.natural (lowerPair q p point) sub).trans
      (congrArg cone.unpack.apply (pair_natural q p point sub).symm)) rfl)

private def literalIso : Iso (literal right) (Lift q p) where
  forward := intoLift q p left right cone
  backward := fromLift q p left right cone
  backward_forward point := by
    have cubical : lowerPair q p ((intoLift q p left right cone).apply point) =
        (⟨(left.value.apply point.val.1, right.value.apply point.val.1),
          (congrArg (fun map => map.apply point.val.1) cone.square).symm⟩ : (p.value.pullback q.value).At _) :=
      Subtype.ext (Prod.ext rfl (lowerCube point))
    exact Subtype.ext (Prod.ext ((congrArg cone.unpack.apply cubical).trans (cone.unpack_pair point.val.1)) rfl)
  forward_backward point := Subtype.ext (Prod.ext
    (Subtype.ext (Prod.ext (congrArg (fun x => x.val.1) point.property)
      (Subtype.ext (Prod.ext (retainedLeft q p left right cone point) (pathFits q p point))))) rfl)

private def liftUpperUniform (chosen : Kan Cofibrations.original p.value) :
    UniformFillers (over := (literalIso q p left right cone).forward.thenMap
      ((relativeUpper p.value).pullbackProjection (request q p))) Cofibrations.original :=
  UniformFillers.retract {
    intoDomain := (literalIso q p left right cone).forward
    backDomain := (literalIso q p left right cone).backward
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare _ := rfl
    backSquare point := congrArg (fun x => x.val.1) ((literalIso q p left right cone).forward_backward point)
    domainCancel := (literalIso q p left right cone).backward_forward
    baseCancel _ := rfl } ((SignatureNativeUpperPathUniform.uniform p.value chosen).pullback (request q p))

/-- Pulling the actual relative map back along a native Kan map preserves
    uniform lifts of the last map of its relative mapping path. -/
def lastUniform (chosen : Kan Cofibrations.original p.value)
    (old : UniformFillers (over := (last q).value) Cofibrations.original) :
    UniformFillers (over := (last right).value) Cofibrations.original :=
  let outer := (finalLiteralUniform q old).pullback p.value
  let combined : UniformFillers (over := finalLiteral right) Cofibrations.original :=
    (liftUpperUniform q p left right cone chosen).compose outer
  UniformFillers.retract {
    intoDomain := pack right
    backDomain := unpack right
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare := final_read right
    backSquare point := (final_read right ((unpack right).apply point)).symm.trans
      (congrArg (finalLiteral right).apply (pack_unpack right point))
    domainCancel := unpack_pack right
    baseCancel _ := rfl } combined

/-- The actual presheaf pullback of a relative homotopy equivalence along
    a native Kan map is again a relative homotopy equivalence. -/
def rightProper (chosen : Kan Cofibrations.original p.value) (old : QuasiInverse q) : QuasiInverse right :=
  QuasiInverse.ofLastUniform (lastUniform q p left right cone chosen old.lastUniform)

end
end NatCubical.Glue.Sections.SignatureNativeProfileRightProper
