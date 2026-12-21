import CubicalSignatureNativeSmallAttachmentRelativeInitiality

namespace NatCubical.Glue.Sections.SignatureNativeSmallAttachmentProducts

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Attachment Model Arrow Marked category)
open SignatureNativeSmallAttachmentHomotopy (Localized includeMaps)
open SignatureNativeSmallAttachmentRelativeInitiality (Seeded Move)
open SignatureNativePrefixRelativeMapSpaces (Product fst tensor)
open SignatureNativeRelativeKanSmallness (Small)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open GuardedCarrierReflection

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} (arity : Shape P.paths) (cell : Context.{u})

/-- A fixed literal shape attached in every reached parameter. -/
def attachment : Attachment arity where
  total X := Product (arity.space X) cell
  project X := fst (arity.space X) cell
  map f := ⟨tensor (arity.change f) (Map.identityMap cell), fun _ => rfl⟩
  map_id X := Map.equal_of_apply_eq fun point => Prod.ext
    (congrArg (fun map => map.apply point.1) (arity.change_id X)) rfl
  map_comp f g := Map.equal_of_apply_eq fun point => Prod.ext
    (congrArg (fun map => map.apply point.1) (arity.change_comp f g)) rfl

theorem small {X : P.models.Obj} (smallBase : Small.{u} (arity.space X)) (smallCell : Small.{u} cell) :
    Small.{u} ((attachment arity cell).total X) := fun d => (smallBase d).product (smallCell d)

variable {cell} {next : Context.{u}} (change : Map cell next)

def restrictModel (X : Model (attachment arity next)) : Model (attachment arity cell) where
  display := X.display
  name := ⟨(tensor (Map.identityMap _) change).thenMap X.name.value, fun point => X.name.over (point.1, change.apply point.2)⟩

def restrictArrow {X Y : Model (attachment arity next)} (f : Arrow X Y) :
    Arrow (restrictModel arity change X) (restrictModel arity change Y) where
  display := f.display
  reads := congrArg (tensor (Map.identityMap (arity.space X.old)) change).thenMap f.reads

/-- Restricting names along a shape map keeps the original earlier
    arrow, all chosen displayed families and every strict arrow. -/
def restrict : Functor (category (attachment arity next)) (category (attachment arity cell)) where
  obj := restrictModel arity change
  map := restrictArrow arity change
  map_id _ := Arrow.ext rfl rfl
  map_comp _ _ := Arrow.ext rfl rfl

theorem marked {X Y : Model (attachment arity next)} (f : Arrow X Y) :
    Marked (attachment arity cell) ((restrict arity change).map f) ↔ Marked (attachment arity next) f := Iff.rfl

def localized : Functor (Localized (attachment arity next)) (Localized (attachment arity cell)) :=
  Localization.descend (D := category (attachment arity next)) (fun {_ _} f => Marked (attachment arity next) f)
    ((restrict arity change).comp (includeMaps (attachment arity cell)))
    (fun f proof => Localization.inverts (D := category (attachment arity cell)) (fun {_ _} map => Marked (attachment arity cell) map)
      ((restrict arity change).map f) ((marked arity change f).2 proof))

variable (old : P.models.Obj)

open SignatureNativeSmallAttachmentRelativeInitiality in
def restrictSeeded : Functor (SignatureNativeSmallAttachmentRelativeInitiality.category (attachment arity next) old)
    (SignatureNativeSmallAttachmentRelativeInitiality.category (attachment arity cell) old) where
  obj X := ⟨(restrict arity change).obj X.model, X.route⟩
  map f := ⟨(restrict arity change).map f.val, f.property⟩
  map_id X := Subtype.ext ((restrict arity change).map_id X.model)
  map_comp f g := Subtype.ext ((restrict arity change).map_comp f.val g.val)

end
end NatCubical.Glue.Sections.SignatureNativeSmallAttachmentProducts
