import CubicalSignatureNativeMixedPrefixes

namespace NatCubical.Glue.Sections.SignatureNativeSmallAttachmentModels

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open BrownDenominators (UniformFillers)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {arity : Shape P.paths}

/-- A literal presheaf of constructors and their identifications over
    each old model, before choosing the new small result family. -/
structure Attachment (arity : Shape P.paths) where
  total : P.models.Obj → Context.{u}
  project : ∀ X, Map (total X) (arity.space X)
  map : ∀ {X Y} (f : P.models.Hom X Y), FamilyMap (project X) (project Y) (arity.change f)
  map_id : ∀ X, (map (P.models.id X)).value = Map.identityMap (total X)
  map_comp : ∀ {X Y Z} (f : P.models.Hom X Y) (g : P.models.Hom Y Z),
    (map (P.models.thenDo f g)).value = (map f).value.thenMap (map g).value

variable (attached : Attachment arity)

structure Model where
  display : SignatureNativePrefixUniverseModels.Model arity
  name : FamilyMap (attached.project display.old) display.projection (Map.identityMap _)

namespace Model

variable {attached}

abbrev old (X : Model attached) := X.display.old
abbrev family (X : Model attached) := X.display.family
abbrev total (X : Model attached) := X.display.total
abbrev project (X : Model attached) := X.display.projection

end Model

structure Arrow {attached : Attachment arity} (X Y : Model attached) where
  display : SignatureNativePrefixUniverseModels.Arrow X.display Y.display
  reads : X.name.value.thenMap display.value.value = (attached.map display.old).value.thenMap Y.name.value

namespace Arrow

variable {attached} {X Y Z : Model attached}

abbrev old (f : Arrow X Y) := f.display.old
abbrev value (f : Arrow X Y) := f.display.value.value

theorem ext {first next : Arrow X Y} (old : first.old = next.old) (value : first.value = next.value) :
    first = next := by
  have display := SignatureNativePrefixUniverseModels.Arrow.ext old value
  cases first
  cases next
  cases display
  rfl

def id (X : Model attached) : Arrow X X :=
  ⟨SignatureNativePrefixUniverseModels.Arrow.id X.display,
    (congrArg (fun map => map.thenMap X.name.value) (attached.map_id X.old)).symm⟩

def thenDo (f : Arrow X Y) (g : Arrow Y Z) : Arrow X Z :=
  ⟨f.display.thenMap g.display,
    (congrArg (fun map => map.thenMap g.value) f.reads).trans
      ((congrArg (attached.map f.old).value.thenMap g.reads).trans
        (congrArg (fun map => map.thenMap Z.name.value) (attached.map_comp f.old g.old).symm))⟩

end Arrow

def category : SortCategory where
  Obj := Model attached
  Hom := Arrow
  id := Arrow.id
  thenDo := Arrow.thenDo
  id_then f := Arrow.ext (P.models.id_then f.old) rfl
  then_id f := Arrow.ext (P.models.then_id f.old) rfl
  assoc f g h := Arrow.ext (P.models.assoc f.old g.old h.old) rfl

/-- Use the original mark on the old model and the relative matching
    mark for the newly selected family. -/
def Marked {X Y : Model attached} (f : Arrow X Y) : Prop :=
  P.Marked f.old ∧ Nonempty (UniformFillers
    (over := SignatureNativePrefixUniverseModels.matchingMap f.display) Cofibrations.original)

def forget : Functor (category attached) P.models where
  obj := Model.old
  map := Arrow.old
  map_id _ := rfl
  map_comp _ _ := rfl

end
end NatCubical.Glue.Sections.SignatureNativeSmallAttachmentModels
