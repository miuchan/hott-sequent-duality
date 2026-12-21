import CubicalSignatureNativePrefixArityLimits
import CubicalSignatureNativeArityRelativeIdentities

namespace NatCubical.Glue.Sections.SignatureNativePrefixIdentityInputs

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixArityLimits (pathShape endpointMorphism pathMorphism constantMorphism
  product productLift pullback left right lift)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open SignatureNativeArityRelativeIdentities (RequestPart)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : RoofLocalization.Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {S E I : Shape P}

def requestShapes (values indices : Shape P) : RequestPart.{u} → Shape P
  | .endpoint _ => values
  | .index => pathShape indices

/-- The request consists of two given values and the constant path at the given index. -/
def prescribed (index : Morphism S I) (ends : Bool → Morphism S E) :
    Morphism S (product (requestShapes E I)) :=
  productLift (requestShapes E I) fun
    | .endpoint side => ends side
    | .index => index.thenMap (constantMorphism I)

/-- The actual observation reads both signed endpoints and the whole projected index. -/
def observed (over : Morphism E I) : Morphism (pathShape E) (product (requestShapes E I)) :=
  productLift (requestShapes E I) fun
    | .endpoint side => endpointMorphism E side
    | .index => pathMorphism over

variable (over : Morphism E I) (index : Morphism S I) (ends : Bool → Morphism S E)

/-- A relative identity input is a whole path over the prescribed constant index with both
    prescribed endpoints. The pullback also retains the original parameter. -/
def identityArity : Shape P := pullback (prescribed index ends) (observed over)

def parameter : Morphism (identityArity over index ends) S := left (prescribed index ends) (observed over)

def line : Morphism (identityArity over index ends) (pathShape E) := right (prescribed index ends) (observed over)

structure Input (X : C.Obj) (d : Nat) where
  parameter : (S.space X).At d
  line : (E.space X).At (d+1)
  endpoint : ∀ side, (E.space X).restrict line (CubeSub.close side) = ((ends side).map X).apply parameter
  projects : (over.map X).apply line = (I.space X).restrict ((index.map X).apply parameter) CubeSub.weaken

def read {X : C.Obj} {d : Nat} (point : ((identityArity over index ends).space X).At d) : Input over index ends X d where
  parameter := point.val.1
  line := point.val.2
  endpoint side := congrFun point.property (.endpoint side)
  projects := congrFun point.property .index

def write {X : C.Obj} {d : Nat} (point : Input over index ends X d) : ((identityArity over index ends).space X).At d :=
  ⟨(point.parameter, point.line), funext fun
    | .endpoint side => point.endpoint side
    | .index => point.projects⟩

theorem read_write {X : C.Obj} {d : Nat} (point : Input over index ends X d) :
    read over index ends (write over index ends point) = point := by
  cases point
  rfl

theorem write_read {X : C.Obj} {d : Nat} (point : ((identityArity over index ends).space X).At d) :
    write over index ends (read over index ends point) = point := Subtype.ext rfl

theorem parameter_motion {X Y : C.Obj} (f : C.Hom X Y) {d : Nat}
    (point : ((identityArity over index ends).space ((P f).apex)).At d) :
    (read over index ends (((identityArity over index ends).motion f).apply point)).parameter =
      (S.motion f).apply (read over index ends point).parameter := rfl

theorem line_motion {X Y : C.Obj} (f : C.Hom X Y) {d : Nat}
    (point : ((identityArity over index ends).space ((P f).apex)).At d) :
    (read over index ends (((identityArity over index ends).motion f).apply point)).line =
      (E.space Y).restrict ((E.motion f).apply (read over index ends point).line) (SquareAxes.swapFresh d) := rfl

/-- The coincident endpoints admit their actual constant path over the original index map. -/
def reflexivity (center : Morphism S E) :
    Morphism S (identityArity over (center.thenMap over) (fun _ => center)) :=
  lift (prescribed (center.thenMap over) (fun _ => center)) (observed over)
    (Morphism.id S) (center.thenMap (constantMorphism E)) fun X => by
      apply Map.equal_of_apply_eq
      intro d point
      funext part
      cases part with
      | endpoint side => exact (restrict_weaken_close (E.space X) ((center.map X).apply point) side).symm
      | index => exact (over.map X).natural ((center.map X).apply point) CubeSub.weaken

end
end NatCubical.Glue.Sections.SignatureNativePrefixIdentityInputs
