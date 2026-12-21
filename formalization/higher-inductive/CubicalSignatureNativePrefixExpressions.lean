import CubicalSignatureNativeArityMotions
import CubicalSignatureNativeGuardedPrefixPaths

namespace NatCubical.Glue.Sections.SignatureNativePrefixExpressions

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths Index Total)
open SignatureNativeGuardedPrefixPaths (Evaluation extendedCarrier extendPaths apex_reads)
open SignatureNativeGuardedCellModels (Rule)
open SignatureNativeGuardedCellModelsPullbacks (nativeCarrier)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths endpoint constant applyPaths)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : RoofLocalization.Functor C (SignatureNativeDependentSorts.category B)}

/-- An arity expression over a prefix with actual native mapping paths. -/
structure Shape (P : Paths carrier) where
  space : C.Obj → Context.{u}
  change : ∀ {X Y}, C.Hom X Y → Map (space X) (space Y)
  change_id : ∀ X, change (C.id X) = Map.identityMap (space X)
  change_comp : ∀ {X Y Z} (f : C.Hom X Y) (g : C.Hom Y Z),
    change (C.thenDo f g) = (change f).thenMap (change g)
  motion : ∀ {X Y} (f : C.Hom X Y), Map (space (P f).apex) (paths (space Y))
  motion_lower : ∀ {X Y} (f : C.Hom X Y), (motion f).thenMap (endpoint _ false) =
    (change (P f).left).thenMap (change f)
  motion_upper : ∀ {X Y} (f : C.Hom X Y), (motion f).thenMap (endpoint _ true) = change (P f).right
  motion_graph : ∀ {X Y} (f : C.Hom X Y), (change (P f).graph).thenMap (motion f) =
    (change f).thenMap (constant (space Y))

variable {P : Paths carrier}

/-- An expression map is natural also on the entire motion of its input. -/
structure Morphism (A D : Shape P) where
  map : ∀ X, Map (A.space X) (D.space X)
  natural : ∀ {X Y} (f : C.Hom X Y), (map X).thenMap (D.change f) = (A.change f).thenMap (map Y)
  preserves : ∀ {X Y} (f : C.Hom X Y), (map (P f).apex).thenMap (D.motion f) =
    (A.motion f).thenMap (applyPaths (map Y))

namespace Morphism

variable {A D E : Shape P}

theorem ext {first next : Morphism A D} (same : first.map = next.map) : first = next := by
  cases first
  cases next
  cases same
  rfl

def id (A : Shape P) : Morphism A A where
  map X := Map.identityMap (A.space X)
  natural _ := Map.equal_of_apply_eq fun _ => rfl
  preserves _ := Map.equal_of_apply_eq fun _ => rfl

def thenMap (first : Morphism A D) (next : Morphism D E) : Morphism A E where
  map X := (first.map X).thenMap (next.map X)
  natural {X Y} f := (congrArg (first.map X).thenMap (next.natural f)).trans
    (congrArg (fun move => move.thenMap (next.map Y)) (first.natural f))
  preserves {_X Y} f := (congrArg (first.map (P f).apex).thenMap (next.preserves f)).trans
    (congrArg (fun move => move.thenMap (applyPaths (next.map Y))) (first.preserves f))

end Morphism

def external (P : Paths carrier) (K : Context.{u}) : Shape P where
  space _ := K
  change _ := Map.identityMap K
  change_id _ := rfl
  change_comp _ _ := rfl
  motion _ := constant K
  motion_lower _ := BrownMappingPaths.constant_endpoint K false
  motion_upper _ := BrownMappingPaths.constant_endpoint K true
  motion_graph _ := rfl

def indices (P : Paths carrier) : Shape P where
  space X := Index (carrier.obj X)
  change f := (carrier.map f).index.value
  change_id X := congrArg (fun arrow => arrow.index.value) (carrier.map_id X)
  change_comp f g := congrArg (fun arrow => arrow.index.value) (carrier.map_comp f g)
  motion f := (P f).indexLine
  motion_lower f := (P f).index_lower
  motion_upper f := (P f).index_upper
  motion_graph f := (P f).index_graph

def totals (P : Paths carrier) : Shape P where
  space X := Total (carrier.obj X)
  change f := (carrier.map f).total.value
  change_id X := congrArg (fun arrow => arrow.total.value) (carrier.map_id X)
  change_comp f g := congrArg (fun arrow => arrow.total.value) (carrier.map_comp f g)
  motion f := (P f).totalLine
  motion_lower f := (P f).total_lower
  motion_upper f := (P f).total_upper
  motion_graph f := (P f).total_graph

def projection (P : Paths carrier) : Morphism (totals P) (indices P) where
  map X := (carrier.obj X).projection.value
  natural f := congrArg FamilyMap.value (carrier.map f).commutes
  preserves f := (P f).projects.symm

/-- Existing expressions on the two-sort prefix use the same paths, with
    no change to their actual arity or map. -/
def fromNative {B : Context.{u}} (shape : SignatureNativeArityMotions.Shape B) :
    Shape (SignatureNativePrefixPaths.native B) where
  space := shape.space
  change := shape.change
  change_id := shape.change_id
  change_comp := shape.change_comp
  motion := shape.motion
  motion_lower := shape.motion_lower
  motion_upper := shape.motion_upper
  motion_graph := shape.motion_graph

def fromNativeMap {B : Context.{u}} {A D : SignatureNativeArityMotions.Shape B}
    (move : SignatureNativeArityMotions.Morphism A D) : Morphism (fromNative A) (fromNative D) where
  map := move.map
  natural := move.natural
  preserves := move.preserves

section Adjoin

variable (rule : Rule carrier)
  (evaluate : ∀ {X Y : C.Obj} (f : C.Hom X Y), Evaluation rule (P f))

abbrev ExtPaths : Paths (extendedCarrier rule) := extendPaths rule P evaluate

/-- Weakening to a new declaration keeps all old arities and whole motions. -/
def weaken (A : Shape P) : Shape (ExtPaths rule evaluate) where
  space X := A.space X.old
  change f := A.change f.old
  change_id X := A.change_id X.old
  change_comp f g := A.change_comp f.old g.old
  motion f := A.motion f.old
  motion_lower f := A.motion_lower f.old
  motion_upper f := A.motion_upper f.old
  motion_graph f := A.motion_graph f.old

def weakenMap {A D : Shape P} (move : Morphism A D) : Morphism
    (weaken rule evaluate A) (weaken rule evaluate D) where
  map X := move.map X.old
  natural f := move.natural f.old
  preserves f := move.preserves f.old

/-- View a rule's exact arity and its supplied evaluations as one expression. -/
def ruleShape : Shape P where
  space := rule.arity.space
  change := rule.arity.change
  change_id := rule.arity.change_id
  change_comp := rule.arity.change_comp
  motion f := (evaluate f).arityPath
  motion_lower f := (evaluate f).arity_lower
  motion_upper f := (evaluate f).arity_upper
  motion_graph f := (evaluate f).arity_graph

/-- The chosen constructor is a usable expression over the extended prefix.
    Its whole-motion law is the actual name reading on the mapping path. -/
def constructorValue :
    Morphism (weaken rule evaluate (ruleShape rule evaluate)) (totals (ExtPaths rule evaluate)) where
  map X := X.value
  natural f := f.preserves
  preserves f := apex_reads f (evaluate f.old)

end Adjoin

end
end NatCubical.Glue.Sections.SignatureNativePrefixExpressions
