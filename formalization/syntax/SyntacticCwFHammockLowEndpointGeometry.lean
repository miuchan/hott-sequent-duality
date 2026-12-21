import SyntacticCwFHammockLowIdentitySeam
import SyntacticCwFHammockMovingEndpointNaturality

namespace SyntacticCwF.Hammock.LowCompression.EndpointGeometry

open IdentitySeam (Short)
open MovingEndpointLeg (OverMap)
open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers
  (HypercoverSystem)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor Transformation)

universe u

variable {C : SortCategory.{u,u}} (M : Marking C) {k l : Nat} {X Y : C.Obj}
  (position : Fin (l+1))
local infixr:70 " ≫ " => C.thenDo

/-- Read an original right-string vertex, with its moving marked
    arrow on every ladder. The position need not be the fixed end. -/
def rowEndpoint : Functor (Row.category M k l X Y) C where
  obj row := row.suffix.obj position
  map move := move.suffix.component position
  map_id _ := rfl
  map_comp _ _ := rfl

def shortEndpoint : Functor (Short.category M k l X Y) C :=
  (Short.insertion M k l X Y).comp (rowEndpoint M (k := k) (X := X) (Y := Y) position)

variable (V : ∀ {A B : C.Obj}, C.Hom A B → Prop)

def decoratedEndpoint : Functor (Decorated.category V M k l X Y) C :=
  originalFunctor.comp (rowEndpoint M (k := k) (X := X) (Y := Y) position)

def insertedEndpoint : Functor (IdentitySeam.category V M k l X Y) C :=
  (IdentitySeam.insertedProjection V M k l X Y).comp (shortEndpoint M (k := k) (X := X) (Y := Y) position)

def insertion : OverMap (shortEndpoint M (k := k) (X := X) (Y := Y) position) (rowEndpoint M (k := k) (X := X) (Y := Y) position) :=
  ⟨Short.insertion M k l X Y, fun _ => rfl, fun _ => HEq.rfl⟩

def original : OverMap (decoratedEndpoint M position V (k := k) (X := X) (Y := Y)) (rowEndpoint M (k := k) (X := X) (Y := Y) position) :=
  ⟨originalFunctor, fun _ => rfl, fun _ => HEq.rfl⟩

def shortOriginal :
    OverMap (insertedEndpoint M position V (k := k) (X := X) (Y := Y)) (shortEndpoint M (k := k) (X := X) (Y := Y) position) :=
  ⟨IdentitySeam.insertedProjection V M k l X Y, fun _ => rfl, fun _ => HEq.rfl⟩

variable {V}

def middle
    (system : HypercoverSystem (D := C) V)
    (coverWeak : ∀ {A B} (f : C.Hom A B), V f → M.weak f)
    (cancelRight : ∀ {A B D} {f : C.Hom A B} {g : C.Hom B D}, M.weak g → M.weak (f ≫ g) → M.weak f) :
    OverMap (decoratedEndpoint M position V (k := k) (X := X) (Y := Y)) (rowEndpoint M (k := k) (X := X) (Y := Y) position) :=
  ⟨middleFunctor system coverWeak cancelRight, fun _ => rfl, fun _ => HEq.rfl⟩

def compressedInserted
    (system : HypercoverSystem (D := C) V)
    (coverWeak : ∀ {A B} (f : C.Hom A B), V f → M.weak f)
    (cancelRight : ∀ {A B D} {f : C.Hom A B} {g : C.Hom B D}, M.weak g → M.weak (f ≫ g) → M.weak f) :
    OverMap (decoratedEndpoint M position V (k := k) (X := X) (Y := Y)) (rowEndpoint M (k := k) (X := X) (Y := Y) position) :=
  ⟨compressedFunctor system coverWeak cancelRight, fun _ => rfl, fun _ => HEq.rfl⟩

def compressed
    (system : HypercoverSystem (D := C) V)
    (coverWeak : ∀ {A B} (f : C.Hom A B), V f → M.weak f)
    (cancelRight : ∀ {A B D} {f : C.Hom A B} {g : C.Hom B D}, M.weak g → M.weak (f ≫ g) → M.weak f) :
    OverMap (decoratedEndpoint M position V (k := k) (X := X) (Y := Y)) (shortEndpoint M (k := k) (X := X) (Y := Y) position) :=
  ⟨IdentitySeam.compress system coverWeak cancelRight, fun _ => rfl, fun _ => HEq.rfl⟩

def shortCompressed
    (system : HypercoverSystem (D := C) V)
    (coverWeak : ∀ {A B} (f : C.Hom A B), V f → M.weak f)
    (cancelRight : ∀ {A B D} {f : C.Hom A B} {g : C.Hom B D}, M.weak g → M.weak (f ≫ g) → M.weak f) :
    OverMap (insertedEndpoint M position V (k := k) (X := X) (Y := Y)) (shortEndpoint M (k := k) (X := X) (Y := Y) position) :=
  ⟨IdentitySeam.insertedCompressed system coverWeak cancelRight, fun _ => rfl, fun _ => HEq.rfl⟩

/-- The actual long comparison component to the original row is the
    identity on each literal suffix vertex. -/
theorem toOriginal_stationary
    (system : HypercoverSystem (D := C) V)
    (coverWeak : ∀ {A B} (f : C.Hom A B), V f → M.weak f)
    (cancelRight : ∀ {A B D} {f : C.Hom A B} {g : C.Hom B D}, M.weak g → M.weak (f ≫ g) → M.weak f) (d : Decorated V M k l X Y) :
    (rowEndpoint M (k := k) (X := X) (Y := Y) position).map ((toOriginal system coverWeak cancelRight).component d) =
      C.id (d.row.suffix.obj position) := rfl

/-- The actual long comparison component to the compressed row is
    also the identity on each literal suffix vertex. -/
theorem toCompressed_stationary
    (system : HypercoverSystem (D := C) V)
    (coverWeak : ∀ {A B} (f : C.Hom A B), V f → M.weak f)
    (cancelRight : ∀ {A B D} {f : C.Hom A B} {g : C.Hom B D}, M.weak g → M.weak (f ≫ g) → M.weak f)
    (cancelLeft : ∀ {A B D} {f : C.Hom A B} {g : C.Hom B D}, M.weak f → M.weak (f ≫ g) → M.weak g)
    (d : Decorated V M k l X Y) :
    (rowEndpoint M (k := k) (X := X) (Y := Y) position).map
        ((toCompressed system coverWeak cancelRight cancelLeft).component d) =
      C.id (d.row.suffix.obj position) := rfl

/-- The identity-seam splitting comparison preserves the very same
    moving endpoint, including when the actual suffix begins there. -/
theorem shortStationary
    (system : HypercoverSystem (D := C) V)
    (coverWeak : ∀ {A B} (f : C.Hom A B), V f → M.weak f)
    (cancelRight : ∀ {A B D} {f : C.Hom A B} {g : C.Hom B D}, M.weak g → M.weak (f ≫ g) → M.weak f) (d : IdentitySeam.Object V M k l X Y) :
    (shortEndpoint M (k := k) (X := X) (Y := Y) position).map ((IdentitySeam.toCompressed system coverWeak cancelRight).component d) =
      C.id (d.short.suffix.obj position) := rfl

variable (Z : C.Obj) (direction : Direction)

/-- The chosen pullback comparison extends naturally with either
    original signed leg attached at a moving suffix vertex. -/
def extendedOriginal
    (system : HypercoverSystem (D := C) V)
    (coverWeak : ∀ {A B} (f : C.Hom A B), V f → M.weak f)
    (cancelRight : ∀ {A B D} {f : C.Hom A B} {g : C.Hom B D}, M.weak g → M.weak (f ≫ g) → M.weak f) :
    Transformation ((middle M position (k := k) (X := X) (Y := Y) system coverWeak cancelRight).extend M Z direction)
      ((original M position V).extend M Z direction) :=
  OverMap.extendTransformation (toOriginal system coverWeak cancelRight)
    (fun d => heq_of_eq (toOriginal_stationary M position system coverWeak cancelRight d))

def extendedCompressed
    (system : HypercoverSystem (D := C) V)
    (coverWeak : ∀ {A B} (f : C.Hom A B), V f → M.weak f)
    (cancelRight : ∀ {A B D} {f : C.Hom A B} {g : C.Hom B D}, M.weak g → M.weak (f ≫ g) → M.weak f)
    (cancelLeft : ∀ {A B D} {f : C.Hom A B} {g : C.Hom B D}, M.weak f → M.weak (f ≫ g) → M.weak g) :
    Transformation ((middle M position (k := k) (X := X) (Y := Y) system coverWeak cancelRight).extend M Z direction)
      ((compressedInserted M position system coverWeak cancelRight).extend M Z direction) :=
  OverMap.extendTransformation (toCompressed system coverWeak cancelRight cancelLeft)
    (fun d => heq_of_eq (toCompressed_stationary M position system coverWeak cancelRight cancelLeft d))

def extendedShort
    (system : HypercoverSystem (D := C) V)
    (coverWeak : ∀ {A B} (f : C.Hom A B), V f → M.weak f)
    (cancelRight : ∀ {A B D} {f : C.Hom A B} {g : C.Hom B D}, M.weak g → M.weak (f ≫ g) → M.weak f) :
    Transformation ((shortOriginal M position V (k := k) (X := X) (Y := Y)).extend M Z direction)
      ((shortCompressed M position system coverWeak cancelRight).extend M Z direction) :=
  OverMap.extendTransformation (IdentitySeam.toCompressed system coverWeak cancelRight)
    (fun d => heq_of_eq (shortStationary M position system coverWeak cancelRight d))

end SyntacticCwF.Hammock.LowCompression.EndpointGeometry
