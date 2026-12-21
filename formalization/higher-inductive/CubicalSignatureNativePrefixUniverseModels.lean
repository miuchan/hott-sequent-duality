import CubicalSignatureNativePrefixExpressions
import CubicalSignatureKaposiKovacsDisplayedUniverse

namespace NatCubical.Glue.Sections.SignatureNativePrefixUniverseModels

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open PrincipalMatching (SortCategory Diagram DiagramMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}

/-- A newly declared sort over the evaluated arity of an actual old prefix. -/
structure Model (arity : Shape P) where
  old : C.Obj
  family : Fibrant.{u+1,u} (arity.space old)

variable {arity : Shape P}

abbrev Model.total (model : Model arity) := model.family.family.total
abbrev Model.projection (model : Model arity) := model.family.family.projection

/-- A strict map of extended models carries the whole small family over the
    actual change of old-prefix arities. -/
structure Arrow (source target : Model arity) where
  old : C.Hom source.old target.old
  value : FamilyMap source.projection target.projection (arity.change old)

namespace Arrow

variable {X Y Z : Model arity}

theorem ext {first next : Arrow X Y} (old : first.old = next.old)
    (value : first.value.value = next.value.value) : first = next := by
  cases first
  cases next
  cases old
  have stored := FamilyMap.equal_of_value_eq fun point => congrArg (fun map => map.apply point) value
  cases stored
  rfl

def id (model : Model arity) : Arrow model model where
  old := C.id model.old
  value := ⟨Map.identityMap model.total, fun point =>
    (congrArg (fun map => map.apply (model.projection.apply point)) (arity.change_id model.old)).symm⟩

def thenMap (first : Arrow X Y) (next : Arrow Y Z) : Arrow X Z where
  old := C.thenDo first.old next.old
  value := ⟨first.value.value.thenMap next.value.value, fun point =>
    (next.value.over (first.value.value.apply point)).trans
      ((congrArg (arity.change next.old).apply (first.value.over point)).trans
        (congrArg (fun map => map.apply (X.projection.apply point)) (arity.change_comp first.old next.old)).symm)⟩

def retag {X' Y' : Model arity} (source : X = X') (target : Y = Y') (f : Arrow X Y) : Arrow X' Y' := by
  cases source
  cases target
  exact f

theorem retag_heq {X' Y' : Model arity} (source : X = X') (target : Y = Y') (f : Arrow X Y) :
    HEq (retag source target f) f := by
  cases source
  cases target
  rfl

theorem retag_id (source : X = Y) : retag source source (id X) = id Y := by
  cases source
  rfl

theorem retag_then {X' Y' Z' : Model arity} (source : X = X') (middle : Y = Y') (target : Z = Z')
    (f : Arrow X Y) (g : Arrow Y Z) :
    retag source target (f.thenMap g) = (retag source middle f).thenMap (retag middle target g) := by
  cases source
  cases middle
  cases target
  rfl

end Arrow

def category (arity : Shape P) : SortCategory where
  Obj := Model arity
  Hom := Arrow
  id := Arrow.id
  thenDo := Arrow.thenMap
  id_then f := Arrow.ext (C.id_then f.old) rfl
  then_id f := Arrow.ext (C.then_id f.old) rfl
  assoc f g h := Arrow.ext (C.assoc f.old g.old h.old) rfl

def forget (arity : Shape P) : Functor (category arity) C where
  obj model := model.old
  map arrow := arrow.old
  map_id _ := rfl
  map_comp _ _ := rfl

def indexDiagram (arity : Shape P) : Diagram (category arity) where
  carrier model := arity.space model.old
  arrow f := arity.change f.old
  identity := fun point => congrArg (fun map => map.apply point) (arity.change_id _)
  compose f g point := (congrArg (fun map => map.apply point) (arity.change_comp f.old g.old)).symm

def totalDiagram (arity : Shape P) : Diagram (category arity) where
  carrier model := model.total
  arrow f := f.value.value
  identity _ := rfl
  compose _ _ _ := rfl

/-- The relative family projection is natural across all the selected maps. -/
def projection (arity : Shape P) : DiagramMap (totalDiagram arity) (indexDiagram arity) where
  component model := model.projection
  commutes f point := (f.value.over point).symm

section Matching

variable {X Y : Model arity} (f : Arrow X Y)

abbrev matchingTarget := (arity.change f.old).pullback Y.projection

/-- The literal matching arrow for the newly declared sort. -/
def matchingMap : Map X.total (matchingTarget f) where
  apply point := ⟨(f.value.value.apply point, X.projection.apply point), (f.value.over point).symm⟩
  natural point sub := Subtype.ext (Prod.ext (f.value.value.natural point sub) (X.projection.natural point sub))

theorem matching_reads :
    (matchingMap f).thenMap ((arity.change f.old).pullbackProjection Y.projection) = f.value.value :=
  rfl

end Matching

/-- A named presentation of exactly the same objects in the Russell universe. -/
structure NamedModel (arity : Shape P) where
  old : C.Obj
  code : Map (arity.space old) russellUniverse.{u}

def Model.name (model : Model arity) : NamedModel arity :=
  ⟨model.old, model.family.classify⟩

def NamedModel.decode (model : NamedModel arity) : Model arity :=
  ⟨model.old, Russell.decodeFibrant model.code⟩

theorem decode_name (model : Model arity) : model.name.decode = model :=
  congrArg (Model.mk model.old) (Russell.decodeFibrant_classify model.family)

theorem name_decode (model : NamedModel arity) : model.decode.name = model :=
  congrArg (NamedModel.mk model.old) (Russell.classify_decodeFibrant model.code)

/-- Naming changes the presentation of the objects and retains all of the
    maps of the decoded displays over the actual old-prefix maps. -/
def namedCategory (arity : Shape P) : SortCategory where
  Obj := NamedModel arity
  Hom X Y := Arrow X.decode Y.decode
  id X := Arrow.id X.decode
  thenDo := Arrow.thenMap
  id_then _ := (category arity).id_then _
  then_id _ := (category arity).then_id _
  assoc _ _ _ := (category arity).assoc _ _ _

def decodeFunctor (arity : Shape P) : Functor (namedCategory arity) (category arity) where
  obj := NamedModel.decode
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

def nameFunctor (arity : Shape P) : Functor (category arity) (namedCategory arity) where
  obj := Model.name
  map {X Y} f := Arrow.retag (decode_name X).symm (decode_name Y).symm f
  map_id X := Arrow.retag_id (decode_name X).symm
  map_comp {X Y Z} f g := Arrow.retag_then (decode_name X).symm (decode_name Y).symm (decode_name Z).symm f g

theorem decode_map_name {X Y : Model arity} (f : Arrow X Y) :
    HEq ((decodeFunctor arity).map ((nameFunctor arity).map f)) f :=
  Arrow.retag_heq (decode_name X).symm (decode_name Y).symm f

theorem name_map_decode {X Y : NamedModel arity} (f : (namedCategory arity).Hom X Y) :
    HEq ((nameFunctor arity).map ((decodeFunctor arity).map f)) f :=
  Arrow.retag_heq (decode_name X.decode).symm (decode_name Y.decode).symm f

section Cartesian

variable {X Z : Model arity} {middle : C.Obj} (base : C.Hom middle Z.old)

/-- Pull back the newly declared small family along a strict map of old models. -/
def pullback : Model arity :=
  ⟨middle, Z.family.reindex (arity.change base)⟩

def pullbackArrow : Arrow (pullback base) Z :=
  ⟨base, Z.family.family.reindexFamilyMap (arity.change base)⟩

variable (arrow : Arrow X Z) (factor : C.Hom X.old middle)
  (agrees : C.thenDo factor base = arrow.old)

private abbrev factorBase := X.projection.thenMap (arity.change factor)
private abbrev targetLift := Z.family.family.reindexLift (arity.change base)

include agrees in
private theorem factor_fits {d : Nat} (point : X.total.At d) :
    Z.projection.apply (arrow.value.value.apply point) =
      (arity.change base).apply ((factorBase factor).apply point) :=
  (arrow.value.over point).trans
    ((congrArg (fun move : C.Hom X.old Z.old => (arity.change move).apply (X.projection.apply point)) agrees.symm).trans
      (congrArg (fun map => map.apply (X.projection.apply point)) (arity.change_comp factor base)))

/-- The lift keeps the original total value and its specified new index. -/
def lift : Arrow X (pullback base) where
  old := factor
  value := ⟨liftMap (targetLift base) (factorBase factor) arrow.value.value (factor_fits base arrow factor agrees),
    fun point => (targetLift base).lift_parameter ((factorBase factor).apply point)
      (arrow.value.value.apply point) (factor_fits base arrow factor agrees point)⟩

theorem lift_projection : (lift base arrow factor agrees).thenMap (pullbackArrow base) = arrow :=
  Arrow.ext agrees (Map.equal_of_apply_eq fun point =>
    (targetLift base).lift_value ((factorBase factor).apply point)
      (arrow.value.value.apply point) (factor_fits base arrow factor agrees point))

theorem lift_unique (other : Arrow X (pullback base)) (old : other.old = factor)
    (projects : other.thenMap (pullbackArrow base) = arrow) : other = lift base arrow factor agrees := by
  apply Arrow.ext old
  apply Map.equal_of_apply_eq
  intro d point
  apply (targetLift base).ext
  · exact (other.value.over point).trans
      ((congrArg (fun move => (arity.change move).apply (X.projection.apply point)) old).trans
        ((lift base arrow factor agrees).value.over point).symm)
  · exact congrArg (fun move : Arrow X Z => move.value.value.apply point)
      (projects.trans (lift_projection base arrow factor agrees).symm)

end Cartesian

end
end NatCubical.Glue.Sections.SignatureNativePrefixUniverseModels
