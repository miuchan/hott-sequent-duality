import CubicalSignatureNativePrefixTablesBaseChange
import CubicalSignatureNativePrefixRuleCompilation
import CubicalSignatureNativePrefixGuardPullbacks

namespace NatCubical.Glue.Sections.SignatureNativePrefixGuardBaseChange

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism external indices totals)
open SignatureNativePrefixTablesBaseChange (externalMap)
open SignatureNativePrefixArityLimits (pullback left right square)
open SignatureNativePrefixRuleCompilation (arity guardShape guardInclusion compile)
open SignatureNativeGuardedCellFilling (pullFace inclusion)
open SignatureNativeGuardedCellModels (Rule Model Arrow)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

universe u x y

noncomputable section

variable {B K K' : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : RoofLocalization.Functor C (SignatureNativeDependentSorts.category B)}
  {P : Paths carrier} {input : Shape P}

/-- A concrete new arity over the changed external parameter, projected
    back to the original arity by a whole-motion expression. -/
structure Reindex (originalParameter : Morphism input (external P K)) (change : Map K' K) where
  shape : Shape P
  parameter : Morphism shape (external P K')
  project : Morphism shape input
  parameter_eq : ∀ X, (project.map X).thenMap (originalParameter.map X) =
    (parameter.map X).thenMap change

variable {original : Morphism input (external P K)} {change : Map K' K}

namespace Reindex

/-- Keep the literal arity pullback, over an arbitrary earlier guarded prefix. -/
def cartesian (parameter : Morphism input (external P K)) (change : Map K' K) : Reindex parameter change where
  shape := pullback (externalMap change) parameter
  parameter := left (externalMap change) parameter
  project := right (externalMap change) parameter
  parameter_eq X := (square (externalMap change) parameter X).symm

variable (moved : Reindex original change) (face : CofibrantParameterFace Cofibrations.original K)

abbrev guard := guardShape moved.shape moved.parameter (pullFace face change)

def guardProjection : Morphism (moved.guard face) (guardShape input original face) where
  map X := SignatureNativePrefixGuardPullbacks.restrict face (moved.project.map X) (moved.parameter_eq X)
  natural f := Map.equal_of_apply_eq fun point => Subtype.ext
    (congrArg (fun value => value.apply point.val) (moved.project.natural f))
  preserves f := Map.equal_of_apply_eq fun point => Subtype.ext
    (congrArg (fun value => value.apply point.val) (moved.project.preserves f))

theorem guard_inclusion (X : C.Obj) :
    ((moved.guardProjection face).map X).thenMap ((guardInclusion input original face).map X) =
      ((guardInclusion moved.shape moved.parameter (pullFace face change)).map X).thenMap (moved.project.map X) :=
  Map.equal_of_apply_eq fun _ => rfl

/-- The actual extent agrees before any signed or mixed restriction. -/
theorem guard_extent (X : C.Obj) {d : Nat} (point : (moved.shape.space X).At d) :
    ((arity input original face).face X).extent ((moved.project.map X).apply point) =
      ((arity moved.shape moved.parameter (pullFace face change)).face X).extent point :=
  congrArg face.extent (congrArg (fun value => value.apply point) (moved.parameter_eq X))

variable (result : Morphism input (indices P)) (boundary : Morphism (guardShape input original face) (totals P))

def resultMap : Morphism moved.shape (indices P) := moved.project.thenMap result

def boundaryMap : Morphism (moved.guard face) (totals P) := (moved.guardProjection face).thenMap boundary

variable (over : ∀ X, (boundary.map X).thenMap (carrier.obj X).projection.value =
  (inclusion ((arity input original face).face X)).thenMap (result.map X))

include over in
theorem reindexed_over (X : C.Obj) :
    ((moved.boundaryMap face boundary).map X).thenMap (carrier.obj X).projection.value =
      (inclusion ((arity moved.shape moved.parameter (pullFace face change)).face X)).thenMap
        ((moved.resultMap result).map X) :=
  Map.equal_of_apply_eq fun point =>
    congrArg (fun value => value.apply (((moved.guardProjection face).map X).apply point)) (over X)

/-- Compile the restricted declaration with the original result and
    boundary expressions at the projected arity. -/
def rule : Rule carrier :=
  compile moved.shape moved.parameter (pullFace face change) (moved.resultMap result) (moved.boundaryMap face boundary)
    (moved.reindexed_over face result boundary over)

def pathEvaluation {X Y : C.Obj} (f : C.Hom X Y) :
    SignatureNativeGuardedPrefixPaths.Evaluation (moved.rule face result boundary over) (P f) :=
  SignatureNativePrefixRuleCompilation.pathEvaluation _ _ _ f _ _
    (moved.reindexed_over face result boundary over)

/-- Pull back a chosen constructor, preserving its original native value
    at the image of every new arity probe. -/
def model (chosen : Model (compile input original face result boundary over)) :
    Model (moved.rule face result boundary over) where
  old := chosen.old
  value := (moved.project.map chosen.old).thenMap chosen.value
  over := congrArg (moved.project.map chosen.old).thenMap chosen.over
  onBoundary := Map.equal_of_apply_eq fun point =>
    congrArg (fun value => value.apply (((moved.guardProjection face).map chosen.old).apply point)) chosen.onBoundary

def arrow {a b : Model (compile input original face result boundary over)} (f : Arrow a b) :
    Arrow (moved.model face result boundary over a) (moved.model face result boundary over b) where
  old := f.old
  preserves :=
    (congrArg (moved.project.map a.old).thenMap f.preserves).trans
      (congrArg (fun value => value.thenMap b.value) (moved.project.natural f.old))

end Reindex

/-- The comparison of two actual reindexed arities keeps both parameter
    and original arity, and is a whole-motion expression. -/
structure Comparison (first next : Reindex original change) where
  map : Morphism first.shape next.shape
  parameter : map.thenMap next.parameter = first.parameter
  projects : map.thenMap next.project = first.project

namespace Comparison

variable {first next : Reindex original change} (both : Comparison first next)
  (face : CofibrantParameterFace Cofibrations.original K)

private theorem parameter_over (X : C.Obj) :
    (both.map.map X).thenMap (next.parameter.map X) = first.parameter.map X :=
  congrArg (fun value => value.map X) both.parameter

/-- The forward arity comparison carries the same external guard at its
    actual parameter, including each complete motion. -/
def guard : Morphism (first.guard face) (next.guard face) where
  map X := SignatureNativePrefixGuardPullbacks.restrict (pullFace face change) (both.map.map X)
    (parameter_over both X)
  natural f := Map.equal_of_apply_eq fun point => Subtype.ext
    (congrArg (fun value => value.apply point.val) (both.map.natural f))
  preserves f := Map.equal_of_apply_eq fun point => Subtype.ext
    (congrArg (fun value => value.apply point.val) (both.map.preserves f))

theorem guard_projects :
    (both.guard face).thenMap (next.guardProjection face) = first.guardProjection face :=
  Morphism.ext (funext fun X => Map.equal_of_apply_eq fun point =>
    Subtype.ext (congrArg (fun value => (value.map X).apply point.val) both.projects))

theorem result_exact (result : Morphism input (indices P)) :
    both.map.thenMap (next.resultMap result) = first.resultMap result :=
  Morphism.ext (funext fun X => Map.equal_of_apply_eq fun point =>
    congrArg (result.map X).apply (congrArg (fun value => (value.map X).apply point) both.projects))

theorem boundary_exact (boundary : Morphism (guardShape input original face) (totals P)) :
    (both.guard face).thenMap (next.boundaryMap face boundary) = first.boundaryMap face boundary :=
  Morphism.ext (funext fun X => Map.equal_of_apply_eq fun point =>
    congrArg (boundary.map X).apply (congrArg (fun value => (value.map X).apply point) (both.guard_projects face)))

section Inverse

variable (inverse : Morphism next.shape first.shape)
  (returns : inverse.thenMap both.map = Morphism.id next.shape)

include returns in
private theorem inverse_leg {V : Shape P} {one : Morphism first.shape V} {two : Morphism next.shape V}
    (commutes : both.map.thenMap two = one) : inverse.thenMap one = two :=
  Morphism.ext (funext fun X => Map.equal_of_apply_eq fun point =>
    (congrArg (fun value => (value.map X).apply ((inverse.map X).apply point)) commutes).symm.trans
      (congrArg (two.map X).apply (congrArg (fun value => (value.map X).apply point) returns)))

/-- The inverse of a comparison also reads both coordinates strictly. -/
def reverse : Comparison next first where
  map := inverse
  parameter := inverse_leg both inverse returns both.parameter
  projects := inverse_leg both inverse returns both.projects

end Inverse

theorem guard_inverse (inverse : Comparison next first)
    (returns : both.map.thenMap inverse.map = Morphism.id first.shape) :
    (both.guard face).thenMap (inverse.guard face) = Morphism.id (first.guard face) :=
  Morphism.ext (funext fun X => Map.equal_of_apply_eq fun point =>
    Subtype.ext (congrArg (fun value => (value.map X).apply point.val) returns))

section Models

variable (result : Morphism input (indices P)) (boundary : Morphism (guardShape input original face) (totals P))
  (over : ∀ X, (boundary.map X).thenMap (carrier.obj X).projection.value =
    (inclusion ((arity input original face).face X)).thenMap (result.map X))

/-- Transport the chosen constructor through the actual arity comparison. -/
def model (chosen : Model (next.rule face result boundary over)) :
    Model (first.rule face result boundary over) where
  old := chosen.old
  value := (both.map.map chosen.old).thenMap chosen.value
  over := (congrArg (both.map.map chosen.old).thenMap chosen.over).trans
    (congrArg (fun move => move.map chosen.old) (both.result_exact result))
  onBoundary := Map.equal_of_apply_eq fun point =>
    (congrArg (fun move => move.apply (((both.guard face).map chosen.old).apply point)) chosen.onBoundary).trans
      (congrArg (fun move => (move.map chosen.old).apply point) (both.boundary_exact face boundary))

def arrow {a b : Model (next.rule face result boundary over)} (f : Arrow a b) :
    Arrow (both.model face result boundary over a) (both.model face result boundary over b) where
  old := f.old
  preserves :=
    (congrArg (both.map.map a.old).thenMap f.preserves).trans
      (congrArg (fun value => value.thenMap b.value) (both.map.natural f.old))

theorem model_value (chosen : Model (compile input original face result boundary over)) :
    (both.model face result boundary over (next.model face result boundary over chosen)).value =
      (first.model face result boundary over chosen).value :=
  congrArg (fun move => (move.map chosen.old).thenMap chosen.value) both.projects

end Models

end Comparison

section Tables

open SignatureNativePrefixTables (tabulate tabulateParameter)
open SignatureNativePrefixTablesBaseChange
  (reindexedTables reindexedParameter forgetTables compare compare_parameter compare_forget restore compare_restore restore_compare)

variable {Q : Context.{u}} {S : Shape P} (q : Map Q K) (change : Map K' K) (a : Morphism S (external P Q))

/-- Re-tabulate the actual pulled slot display before compiling the new
    guarded rule, over any previously compiled guarded prefix. -/
def tables : Reindex (tabulateParameter q a) change where
  shape := reindexedTables q change a
  parameter := reindexedParameter q change a
  project := forgetTables q change a
  parameter_eq X := SignatureNativeArityMotionTablesBaseChange.forget_parameter q change (a.map X)

/-- Fresh re-tabulation and restriction of the compiled arity read the same
    original result and guard, via the strict table comparison. -/
def tablesComparison : Comparison (tables q change a) (Reindex.cartesian (tabulateParameter q a) change) where
  map := compare q change a
  parameter := Morphism.ext (funext (compare_parameter q change a))
  projects := Morphism.ext (funext (compare_forget q change a))

def tablesRestore : Comparison (Reindex.cartesian (tabulateParameter q a) change) (tables q change a) :=
  (tablesComparison q change a).reverse (restore q change a) (restore_compare q change a)

theorem tables_guard_compare_restore (face : CofibrantParameterFace Cofibrations.original K) :
    ((tablesComparison q change a).guard face).thenMap ((tablesRestore q change a).guard face) =
      Morphism.id ((tables q change a).guard face) :=
  (tablesComparison q change a).guard_inverse face (tablesRestore q change a) (compare_restore q change a)

theorem tables_guard_restore_compare (face : CofibrantParameterFace Cofibrations.original K) :
    ((tablesRestore q change a).guard face).thenMap ((tablesComparison q change a).guard face) =
      Morphism.id ((Reindex.cartesian (tabulateParameter q a) change).guard face) :=
  (tablesRestore q change a).guard_inverse face (tablesComparison q change a) (restore_compare q change a)

end Tables

end
end NatCubical.Glue.Sections.SignatureNativePrefixGuardBaseChange
