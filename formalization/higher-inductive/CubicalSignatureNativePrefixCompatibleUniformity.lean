import CubicalSignatureNativePrefixRelativeInputUniformity
import CubicalSignatureNativePrefixExternalBindings

namespace NatCubical.Glue.Sections.SignatureNativePrefixCompatibleUniformity

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism external projection)
open SignatureNativePrefixArityLimits (pullback left product)
open SignatureNativePrefixRelativeInputUniformity (matchingMap matchingTarget)
open SignatureNativePrefixExternalBindings (externalMap externalProjection bind)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open BrownDenominators (UniformFillers)
open CubicalMaps (Iso)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}

section Compatibility

variable {L R D : Shape P} (l : Morphism L D) (r : Morphism R D)
  {X Y : C.Obj} (f : C.Hom X Y)

private abbrev compatible := pullback l r

/-- The actual target compatible pair together with its selected old left argument. -/
abbrev LeftRequest := (L.change f).pullback ((left l r).map Y)

private theorem request_fits {d : Nat} (point : (LeftRequest l r f).At d) :
    (D.change f).apply ((l.map X).apply point.val.2) = (r.map Y).apply point.val.1.val.2 :=
  ((congrArg (fun map => map.apply point.val.2) (l.natural f)).trans
    (congrArg (l.map Y).apply point.property)).trans point.val.1.property.symm

/-- The right operand is requested at one original common coordinate.
    Both names are taken from the actual selected left and target arguments. -/
def request : Map (LeftRequest l r f) (matchingTarget r f) where
  apply point := ⟨(point.val.1.val.2, (l.map X).apply point.val.2), request_fits l r f point⟩
  natural point sub := Subtype.ext (Prod.ext rfl ((l.map X).natural point.val.2 sub))

abbrev Lifted := (matchingMap r f).pullback (request l r f)

/-- Relative left-argument readback from the original compatible pair. -/
def relativeMap : Map ((compatible l r).space X) (LeftRequest l r f) where
  apply point := ⟨(((compatible l r).change f).apply point, point.val.1), rfl⟩
  natural point sub := Subtype.ext (Prod.ext (((compatible l r).change f).natural point sub) rfl)

private def into : Map ((compatible l r).space X) (Lifted l r f) where
  apply point := ⟨((relativeMap l r f).apply point, point.val.2), Subtype.ext (Prod.ext rfl point.property)⟩
  natural point sub := Subtype.ext (Prod.ext ((relativeMap l r f).natural point sub) rfl)

private def out : Map (Lifted l r f) ((compatible l r).space X) where
  apply point := ⟨(point.val.1.val.2, point.val.2), congrArg (fun read => read.val.2) point.property⟩
  natural _ _ := Subtype.ext rfl

/-- The native pullback is itself the literal pullback of the right
    relative matching map, after selecting the actual source left argument. -/
def relativeIso : Iso ((compatible l r).space X) (Lifted l r f) where
  forward := into l r f
  backward := out l r f
  backward_forward _ := Subtype.ext rfl
  forward_backward point := Subtype.ext (Prod.ext (Subtype.ext (Prod.ext
    (Subtype.ext (Prod.ext point.val.1.property (congrArg (fun read => read.val.1) point.property))) rfl)) rfl)

/-- The right relative uniform operation lifts the common coordinate
    without changing the previously selected left input. -/
def relativeUniform {cof : Cofibrations}
    (right : UniformFillers (over := matchingMap r f) cof) :
    UniformFillers (over := relativeMap l r f) cof :=
  let iso := relativeIso l r f
  UniformFillers.retract (larger := (matchingMap r f).pullbackProjection (request l r f)) {
    intoDomain := iso.forward
    backDomain := iso.backward
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare _ := rfl
    backSquare point := congrArg (fun value => value.val.1) (iso.forward_backward point)
    domainCancel := iso.backward_forward
    baseCancel _ := rfl } (right.pullback (request l r f))

/-- Compatible pullbacks preserve chosen uniform lifts under the right
    relative matching test and the original left uniform operation. -/
def compatibleUniform {cof : Cofibrations} (leftInput : UniformFillers (over := L.change f) cof)
    (right : UniformFillers (over := matchingMap r f) cof) :
    UniformFillers (over := (compatible l r).change f) cof :=
  (relativeUniform l r f right).compose (leftInput.pullback ((left l r).map Y))


private def swapIso (T : C.Obj) : Iso ((compatible l r).space T) ((compatible r l).space T) where
  forward := ⟨fun point => ⟨(point.val.2, point.val.1), point.property.symm⟩, fun _ _ => Subtype.ext rfl⟩
  backward := ⟨fun point => ⟨(point.val.2, point.val.1), point.property.symm⟩, fun _ _ => Subtype.ext rfl⟩
  backward_forward _ := Subtype.ext rfl
  forward_backward _ := Subtype.ext rfl

/-- Either displayed leg may be used for the relative matching test. -/
def compatibleUniformLeft {cof : Cofibrations} (left : UniformFillers (over := matchingMap l f) cof)
    (rightInput : UniformFillers (over := R.change f) cof) :
    UniformFillers (over := (compatible l r).change f) cof :=
  let source := swapIso l r X
  let target := swapIso l r Y
  UniformFillers.retract (larger := (compatible r l).change f) {
    intoDomain := source.forward
    backDomain := source.backward
    intoBase := target.forward
    backBase := target.backward
    intoSquare _ := Subtype.ext rfl
    backSquare _ := Subtype.ext rfl
    domainCancel := source.backward_forward
    baseCancel := target.backward_forward } (compatibleUniform r l f rightInput left)

end Compatibility

section External

variable {Q K : Context.{u}} (q : Map Q K) {X Y : C.Obj} (f : C.Hom X Y)

/-- For any fixed external display the right relative matching
    comparison is an isomorphism, regardless of its fibration properties. -/
def externalMatchingIso : Iso Q (matchingTarget (externalMap (P := P) q) f) where
  forward := matchingMap (externalMap (P := P) q) f
  backward := ⟨fun point => point.val.1, fun _ _ => rfl⟩
  backward_forward _ := rfl
  forward_backward point := Subtype.ext (Prod.ext rfl point.property.symm)

def externalMatchingUniform (cof : Cofibrations) :
    UniformFillers (over := matchingMap (externalMap (P := P) q) f) cof :=
  let iso := externalMatchingIso (P := P) q f
  UniformFillers.retract (larger := Map.identityMap _) {
    intoDomain := iso.forward
    backDomain := iso.backward
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare _ := rfl
    backSquare := iso.forward_backward
    domainCancel := iso.backward_forward
    baseCancel _ := rfl } (UniformFillers.identity _ cof)

/-- The actual external telescope binder just pulls back the left lifts. -/
def externalBindUniform {S : Shape P} (parameter : Morphism S (external P K))
    (domain : Fibrant.{u+1,u} K) {cof : Cofibrations} (previous : UniformFillers (over := S.change f) cof) :
    UniformFillers (over := (bind parameter domain).change f) cof :=
  compatibleUniform parameter (externalProjection domain) f previous (externalMatchingUniform _ f cof)

end External

section Product

variable {J : Type u} (parts : J → Shape P) {X Y : C.Obj} (f : C.Hom X Y) {cof : Cofibrations}
  (available : ∀ j, UniformFillers (over := (parts j).change f) cof)

private def coordinateWall {d : Nat} {face : Extent d} (data : Partial ((product parts).space X) face) (j : J) :
    Partial ((parts j).space X) face where
  value sub shown := data.value sub shown j
  natural sub next before after := congrFun (data.natural sub next before after) j
  congruent same before after := congrFun (data.congruent same before after) j

/-- All small product coordinates lift over the same entire input cube.
    No test fibrancy of unrelated coordinates is needed. -/
def productUniform : UniformFillers (over := (product parts).change f) cof where
  lifts face allowed base wall over :=
    let lifted := fun j => (available j).lifts face allowed (base j) (coordinateWall parts wall j)
      (fun sub active => congrFun (over sub active) j)
    ⟨fun j => (lifted j).value, funext fun j => (lifted j).over,
      fun sub active => funext fun j => (lifted j).agrees sub active⟩
  natural allowed base wall over move shifted := funext fun j =>
    (available j).natural allowed (base j) (coordinateWall parts wall j)
      (fun sub active => congrFun (over sub active) j) move (fun sub active => congrFun (shifted sub active) j)

end Product

section Binders

variable {X Y : C.Obj} (f : C.Hom X Y)

/-- The decoded positive binder uses the native relative matching map
    of the strict prefix arrow, with the previously assembled arguments. -/
def decodedUniform {S : Shape P} (atIndex : Morphism S (SignatureNativePrefixExpressions.indices P))
    {cof : Cofibrations} (previous : UniformFillers (over := S.change f) cof)
    (native : UniformFillers (over := SignatureNativeDependentSorts.matchingMap (carrier.map f)) cof) :
    UniformFillers (over := (pullback atIndex (projection P)).change f) cof :=
  compatibleUniform atIndex (projection P) f previous native

end Binders
end
end NatCubical.Glue.Sections.SignatureNativePrefixCompatibleUniformity
