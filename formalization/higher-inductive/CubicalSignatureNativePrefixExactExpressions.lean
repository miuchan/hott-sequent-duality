import CubicalSignatureNativePrefixShapePullbacks
import CubicalSignatureNativePrefixGuardPullbacks
import CubicalSignatureNativePrefixTablePullbacks
import CubicalSignatureNativePrefixIdentityInputs

namespace NatCubical.Glue.Sections.SignatureNativePrefixExactExpressions

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixMatchingLimits (Limits Selected Matching)
open SignatureNativePrefixPaths (Paths)
open SignatureNativeGuardedPrefixPaths (Evaluation extendedCarrier extendPaths)
open SignatureNativeGuardedCellModels (Rule)
open SignatureNativePrefixExpressions (Shape Morphism indices totals external weaken weakenMap)
open SignatureNativePrefixArityLimits (pathShape product pullback)
open SignatureNativePrefixIdentityInputs (identityArity requestShapes prescribed observed)
open SignatureNativePrefixRuleCompilation (guardShape)
open SignatureNativePrefixTables (tabulate)
open SignatureNativePrefixShapePullbacks (AtPullback index_pullback total_pullback external_pullback
  path_pullback product_pullback compatibility_pullback)
open SignatureNativePrefixGuardPullbacks (guard_preserves)
open SignatureNativePrefixTablePullbacks (tabulate_preserves)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}

/-- A derivation of the arity shape. The maps in compatibility, guards and tables
    are already typed expression maps, and may read earlier constructors. -/
inductive Generated (P : Paths carrier) : Shape P → Type (max (u+2) x y) where
  | index : Generated P (indices P)
  | total : Generated P (totals P)
  | fixed (K : Context.{u}) : Generated P (external P K)
  | paths {S : Shape P} : Generated P S → Generated P (pathShape S)
  | products {J : Type u} (part : J → Shape P) : (∀ j, Generated P (part j)) → Generated P (product part)
  | compatible {L R D : Shape P} (l : Morphism L D) (r : Morphism R D) :
      Generated P L → Generated P R → Generated P D → Generated P (pullback l r)
  | table {S : Shape P} {Q K : Context.{u}} (q : Map Q K) (coordinate : Morphism S (external P Q)) :
      Generated P S → Generated P (tabulate q coordinate)
  | guard {S : Shape P} {K : Context.{u}} (parameter : Morphism S (external P K))
      (face : CofibrantParameterFace Cofibrations.original K) :
      Generated P S → Generated P (guardShape S parameter face)

variable {X Y Z : C.Obj} {a : C.Hom X Z} {b : C.Hom Y Z} (selected : Selected carrier a b)

/-- Selected actual pullback preservation is computed by the arity derivation,
    including every coordinate of a small product or table. -/
def preserves : {S : Shape P} → Generated P S → AtPullback S selected.cone
  | _, .index => index_pullback selected
  | _, .total => total_pullback selected
  | _, .fixed K => external_pullback selected.cone K
  | _, .paths S => path_pullback selected.cone (preserves S)
  | _, .products part entries => product_pullback selected.cone part (fun j => preserves (entries j))
  | _, .compatible l r left right common =>
      compatibility_pullback selected.cone l r (preserves left) (preserves right) (preserves common)
  | _, .table q coordinate body => tabulate_preserves q coordinate selected.cone (preserves body)
  | _, .guard parameter face body => guard_preserves _ parameter face selected.cone (preserves body)

/-- In particular, the same certificate covers both signed ends and the whole
    constant-index line of a relative identity. -/
def relative {S E I : Shape P} (over : Morphism E I) (index : Morphism S I) (ends : Bool → Morphism S E)
    (parameters : Generated P S) (values : Generated P E) (indices : Generated P I) :
    Generated P (identityArity over index ends) :=
  .compatible (prescribed index ends) (observed over) parameters (.paths values)
    (.products (requestShapes E I) fun
      | .endpoint _ => values
      | .index => .paths indices)

section Weakening

/-- The same derivation remains generated when all its expressions are weakened
    to a larger prefix. -/
def weakenGenerated (rule : Rule carrier) (evaluate : ∀ {X Y : C.Obj} (f : C.Hom X Y), Evaluation rule (P f)) :
    {S : Shape P} → Generated P S → Generated (extendPaths rule P evaluate) (weaken rule evaluate S)
  | _, .index => .index
  | _, .total => .total
  | _, .fixed K => .fixed K
  | _, .paths body => .paths (weakenGenerated rule evaluate body)
  | _, .products part entries => .products (fun j => weaken rule evaluate (part j))
      (fun j => weakenGenerated rule evaluate (entries j))
  | _, .compatible l r left right common =>
      .compatible (weakenMap rule evaluate l) (weakenMap rule evaluate r)
        (weakenGenerated rule evaluate left) (weakenGenerated rule evaluate right) (weakenGenerated rule evaluate common)
  | _, .table q coordinate body =>
      .table q (weakenMap rule evaluate coordinate) (weakenGenerated rule evaluate body)
  | _, .guard parameter face body =>
      .guard (weakenMap rule evaluate parameter) face (weakenGenerated rule evaluate body)

variable (L : Limits carrier)

def PreservesPullbacks (S : Shape P) :=
  ∀ {X Y Z : C.Obj} (a : C.Hom X Z) (b : C.Hom Y Z) (fib : Matching carrier b),
    AtPullback S (L.pullback a b fib).cone

/-- A proof for an earlier input remains valid after its prefix is extended. -/
def weakens {S : Shape P} (result : PreservesPullbacks L S) (rule : Rule carrier)
    (evaluate : ∀ {X Y : C.Obj} (f : C.Hom X Y), Evaluation rule (P f)) :
    PreservesPullbacks (SignatureNativePrefixMatchingLimits.extend rule L) (weaken rule evaluate S) :=
  fun a b fib => result a.old b.old fib

end Weakening

end
end NatCubical.Glue.Sections.SignatureNativePrefixExactExpressions
