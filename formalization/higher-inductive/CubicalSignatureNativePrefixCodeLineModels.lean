import CubicalSignatureNativePrefixCylinders
import CubicalSignatureNativePrefixUniverseModels
import CubicalSignatureNativePrefixUniverseShapes

namespace NatCubical.Glue.Sections.SignatureNativePrefixCodeLineModels

open SignatureIdentityCompiler (Context CodeIdentity)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCylinders (cylinder signed)
open SignatureNativeCodeLineGeometry (Realized)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}

local notation "UniverseModel" => SignatureNativePrefixUniverseModels.Model
local notation "UniverseArrow" => SignatureNativePrefixUniverseModels.Arrow
local notation "UniverseCategory" => SignatureNativePrefixUniverseModels.category

/-- A selected endpoint varies by actual fibre maps over the old prefix
    arrows. Its classifier need not be constant along these arrows. -/
structure Endpoint (S : Shape P) where
  family : ∀ X, Fibrant.{u+1,u} (S.space X)
  change : ∀ {X Y} (f : C.Hom X Y),
    FamilyMap (family X).family.projection (family Y).family.projection (S.change f)
  map_id : ∀ X, (change (C.id X)).value = Map.identityMap (family X).family.total
  map_comp : ∀ {X Y Z} (f : C.Hom X Y) (g : C.Hom Y Z),
    (change (C.thenDo f g)).value = (change f).value.thenMap (change g).value

variable {S : Shape P} (ends : Bool → Endpoint S)

namespace Endpoint

def asModel (entry : Endpoint S) (X : C.Obj) : UniverseModel S :=
  ⟨X, entry.family X⟩

/-- An endpoint choice is itself a strict universe over the old prefix. -/
def asFunctor (entry : Endpoint S) : Functor C (UniverseCategory S) where
  obj := entry.asModel
  map f := ⟨f, entry.change f⟩
  map_id X := SignatureNativePrefixUniverseModels.Arrow.ext rfl (entry.map_id X)
  map_comp f g := SignatureNativePrefixUniverseModels.Arrow.ext rfl (entry.map_comp f g)

end Endpoint

abbrev codeIdentityAt (X : C.Obj) : CodeIdentity (S.space X) :=
  ⟨((ends false).family X).classify, ((ends true).family X).classify⟩

/-- Retain a chosen small family on the literal cylinder and its
    specified endpoint displays, including the chosen Kan operations. -/
structure Model where
  native : UniverseModel (cylinder S)
  atEnd : ∀ side,
    native.family.reindex ((signed S side).map native.old) = (ends side).family native.old

namespace Model

variable {ends} (value : Model ends)

abbrev old := value.native.old

abbrev family := value.native.family

private def includeFamily {A D : Context.{u}} (whole : Fibrant.{u+1,u} D)
    (clock : Map A D) (endFamily : Fibrant.{u+1,u} A) (exact : whole.reindex clock = endFamily) :
    FamilyMap endFamily.family.projection whole.family.projection clock :=
  cast (congrArg (fun endFamily => FamilyMap endFamily.family.projection whole.family.projection clock) exact)
    (whole.family.reindexFamilyMap clock)

private def includeFamily_lift {A D : Context.{u}} (whole : Fibrant.{u+1,u} D)
    (clock : Map A D) (endFamily : Fibrant.{u+1,u} A) (exact : whole.reindex clock = endFamily) :
    (includeFamily whole clock endFamily exact).Lift := by
  cases exact
  exact whole.family.reindexLift clock

/-- The selected signed inclusion is the actual Cartesian family map. -/
def includeEnd (side : Bool) :
    FamilyMap ((ends side).family value.old).family.projection value.native.projection
      ((signed S side).map value.old) :=
  includeFamily value.family _ _ (value.atEnd side)

def includeEnd_lift (side : Bool) : (value.includeEnd side).Lift :=
  includeFamily_lift value.family _ _ (value.atEnd side)

abbrev codeIdentity : CodeIdentity (S.space value.old) := codeIdentityAt ends value.old

/-- The strict model has the actual code-line geometry and its exact
    two source endpoint classifiers. -/
def realizes : Realized value.codeIdentity where
  family := value.family
  atEnd side := by
    cases side
    · exact (value.atEnd false).trans (Russell.decodeFibrant_classify _).symm
    · exact (value.atEnd true).trans (Russell.decodeFibrant_classify _).symm

/-- A checked native identity at these two actual classifiers gives
    a strict model over the selected old object. -/
def ofRealized (ends : Bool → Endpoint S) (X : C.Obj) (realized : Realized (codeIdentityAt ends X)) : Model ends where
  native := ⟨X, realized.family⟩
  atEnd side := by
    cases side
    · exact (realized.atEnd false).trans (Russell.decodeFibrant_classify _)
    · exact (realized.atEnd true).trans (Russell.decodeFibrant_classify _)

theorem realizes_ofRealized (ends : Bool → Endpoint S) (X : C.Obj) (realized : Realized (codeIdentityAt ends X)) :
    (ofRealized ends X realized).realizes = realized :=
  Realized.ext rfl

theorem ofRealized_realizes : ofRealized ends value.old value.realizes = value := by
  obtain ⟨⟨prior, family⟩, endsAt⟩ := value
  rfl

end Model

variable {ends} {X Y Z : Model ends}

/-- A strict comparison of two varying code lines retains the actual
    arbitrary endpoint maps from the prescribed old endpoint diagrams. -/
structure Arrow (source target : Model ends) where
  native : UniverseArrow source.native target.native
  atEnd : ∀ side, (source.includeEnd side).value.thenMap native.value.value =
    ((ends side).change native.old).value.thenMap (target.includeEnd side).value

namespace Arrow

theorem ext {first next : Arrow X Y} (same : first.native = next.native) : first = next := by
  cases first
  cases next
  cases same
  rfl

def id (source : Model ends) : Arrow source source where
  native := SignatureNativePrefixUniverseModels.Arrow.id source.native
  atEnd side := Map.equal_of_apply_eq fun point =>
    (congrArg (fun map : Map ((ends side).family source.old).family.total ((ends side).family source.old).family.total =>
      (source.includeEnd side).value.apply (map.apply point)) ((ends side).map_id source.old)).symm

def thenMap (first : Arrow X Y) (next : Arrow Y Z) : Arrow X Z where
  native := first.native.thenMap next.native
  atEnd side := (congrArg (fun map => map.thenMap next.native.value.value) (first.atEnd side)).trans
    ((congrArg ((ends side).change first.native.old).value.thenMap (next.atEnd side)).trans
      (congrArg (fun map => map.thenMap (Z.includeEnd side).value) ((ends side).map_comp first.native.old next.native.old).symm))

end Arrow

/-- Strict maps and their chosen whole families form an ordinary category
    over the prior prefix and over its literal cylinder universe. -/
def category (ends : Bool → Endpoint S) : SortCategory where
  Obj := Model ends
  Hom := Arrow
  id := Arrow.id
  thenDo := Arrow.thenMap
  id_then f := Arrow.ext ((UniverseCategory (cylinder S)).id_then f.native)
  then_id f := Arrow.ext ((UniverseCategory (cylinder S)).then_id f.native)
  assoc f g h := Arrow.ext ((UniverseCategory (cylinder S)).assoc f.native g.native h.native)

def whole (ends : Bool → Endpoint S) : Functor (category ends) (UniverseCategory (cylinder S)) where
  obj model := model.native
  map f := f.native
  map_id _ := rfl
  map_comp _ _ := rfl

def forget (ends : Bool → Endpoint S) : Functor (category ends) C :=
  (whole ends).comp (SignatureNativePrefixUniverseModels.forget (cylinder S))
section Pair

open SignatureNativePrefixUniverseShapes (paths weaken)

variable (S : Shape P)

/-- Select two genuine earlier universe declarations, both over the
    same originally evaluated arity. -/
abbrev secondArity := weaken S S

abbrev pairArity := weaken (secondArity S) (secondArity S)

/-- The signed displays and their arbitrary strict maps are read from
    the actual two earlier universe fields. -/
def pairEndpoints : Bool → Endpoint (pairArity S)
  | false =>
    { family := fun model => model.old.family
      change := fun move => move.old.value
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  | true =>
    { family := fun model => model.family
      change := fun move => move.value
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }

end Pair


end
end NatCubical.Glue.Sections.SignatureNativePrefixCodeLineModels
