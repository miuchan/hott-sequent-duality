import CubicalSignatureNativePrefixUniverseModels
import CubicalSignatureNativeCodeLineInitiality
import CubicalSignatureCertifiedRoofEndpointChange

namespace NatCubical.Glue.Sections.SignatureNativePrefixUniverseInitiality

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixUniverseModels (Model Arrow category forget)
open SignatureNativeCodeLineInitiality (emptyFamily)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation)
open CertifiedRoofEndpointChange (StrictAdjunction)
open GuardedDerivedInitiality (Initial)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  (arity : Shape P)

/-- Adjoin the empty small display at the actual evaluated universe arity of an old model. -/
def freeAt (sourceModel : C.Obj) : Model arity :=
  ⟨sourceModel, emptyFamily (arity.space sourceModel)⟩

variable {sourceModel : C.Obj} (target : Model arity) (previous : C.Hom sourceModel target.old)

/-- Every specified old arrow has a strict extension from the empty universe. -/
def lift : Arrow (freeAt arity sourceModel) target where
  old := previous
  value := ⟨⟨fun point => point.2.elim, fun point _ => point.2.elim⟩, fun point => point.2.elim⟩

theorem lift_over : (lift arity target previous).old = previous := rfl

theorem lift_unique (other : Arrow (freeAt arity sourceModel) target) (over : other.old = previous) :
    other = lift arity target previous :=
  Arrow.ext over (Map.equal_of_apply_eq fun point => point.2.elim)

def free : Functor C (category arity) where
  obj := freeAt arity
  map previous := lift arity _ previous
  map_id sourceModel := (lift_unique arity (freeAt arity sourceModel) (C.id sourceModel) (Arrow.id (freeAt arity sourceModel)) rfl).symm
  map_comp {_a b c} first next := (lift_unique arity (freeAt arity c) (C.thenDo first next)
    ((lift arity (freeAt arity b) first).thenMap (lift arity (freeAt arity c) next)) rfl).symm

theorem forget_free : (free arity).comp (forget arity) = RoofNerves.Nerve.identity C := rfl

/-- Natural inverse hom comparisons give the strict left adjoint on actual prefix models. -/
def adjunction : StrictAdjunction (free arity) (forget arity) where
  raise arrow := arrow.old
  lower previous := lift arity _ previous
  lower_raise arrow := (lift_unique arity _ arrow.old arrow rfl).symm
  raise_lower _ := rfl
  pre first next := (lift_unique arity _ _ (((free arity).map first).thenMap (lift arity _ next)) rfl).symm
  post first next := (lift_unique arity _ _ ((lift arity _ first).thenMap next) rfl).symm

/-- The old-model unit is strictly the identity. -/
def unit : Transformation (RoofNerves.Nerve.identity C) ((free arity).comp (forget arity)) where
  component := C.id
  natural f := (C.then_id f).trans (C.id_then f).symm

theorem unit_reads (sourceModel : C.Obj) : (unit arity).component sourceModel = C.id sourceModel := rfl

theorem counit_over (target : Model arity) : ((adjunction arity).counit target).old = C.id target.old := rfl

theorem free_triangle (sourceModel : C.Obj) :
    ((free arity).map ((unit arity).component sourceModel)).thenMap ((adjunction arity).counit (freeAt arity sourceModel)) =
      Arrow.id (freeAt arity sourceModel) :=
  Arrow.ext (C.id_then _) (Map.equal_of_apply_eq fun point => point.2.elim)

theorem forget_triangle (target : Model arity) :
    C.thenDo ((unit arity).component target.old) ((forget arity).map ((adjunction arity).counit target)) = C.id target.old :=
  C.id_then _

/-- An initial old model gives an actual strict initial extension with the chosen empty universe. -/
def initial {start : C.Obj} (initial : Initial (D := C) start) : Initial (D := category arity) (freeAt arity start) where
  arrow target := lift arity target (initial.arrow target.old)
  unique target other := lift_unique arity target _ other (initial.unique target.old other.old)

end
end NatCubical.Glue.Sections.SignatureNativePrefixUniverseInitiality
