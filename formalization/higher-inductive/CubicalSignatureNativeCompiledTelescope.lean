import CubicalSignatureNativePrefixPathRules

namespace NatCubical.Glue.Sections.SignatureNativeCompiledTelescope

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixMatchingLimits (Limits RightMatching Matching)
open SignatureNativeGuardedPrefixPaths (Evaluation extendedCarrier extendPaths)
open SignatureNativeGuardedCellModels (Rule category)
open SignatureNativeGuardedCellModelsPullbacks (nativeCarrier)
open SignatureNativePrefixExpressions (Shape Morphism indices totals external weaken ruleShape constructorValue)
open SignatureNativePrefixExactExpressions (Generated PreservesPullbacks preserves weakenGenerated)
open SignatureNativePrefixRuleCompilation (arity guardShape compile pathEvaluation)
open SignatureNativeGuardedCellFilling (inclusion)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)

universe u

noncomputable section

structure Prefix (B : Context.{u}) where
  models : SortCategory.{u+1,u+1}
  carrier : Functor models (SignatureNativeDependentSorts.category B)
  paths : Paths carrier
  limits : Limits carrier
  matching : RightMatching paths

def start (B : Context.{u}) : Prefix B :=
  ⟨SignatureNativeDependentSorts.category B, nativeCarrier B, SignatureNativePrefixPaths.native B,
    SignatureNativePrefixMatchingLimits.native B, SignatureNativePrefixMatchingLimits.rightMatchingNative B⟩

variable {B : Context.{u}} {P : Prefix B}

/-- The compiler consumes a generated arity and the actual typed expressions
    at this prefix. Evaluation and matching operations are produced by compilation. -/
structure Declaration (P : Prefix B) where
  input : Shape P.paths
  formation : Generated P.paths input
  externalProfile : Context.{u}
  parameter : Morphism input (external P.paths externalProfile)
  face : CofibrantParameterFace Cofibrations.original externalProfile
  index : Morphism input (indices P.paths)
  boundary : Morphism (guardShape input parameter face) (totals P.paths)
  over : ∀ X, (boundary.map X).thenMap (P.carrier.obj X).projection.value =
    (inclusion ((arity input parameter face).face X)).thenMap (index.map X)

namespace Declaration

variable (decl : Declaration P)

def rule : Rule P.carrier :=
  compile decl.input decl.parameter decl.face decl.index decl.boundary decl.over

def evaluation {X Y : P.models.Obj} (f : P.models.Hom X Y) : Evaluation decl.rule (P.paths f) :=
  pathEvaluation decl.input decl.parameter decl.face f decl.index decl.boundary decl.over

def next : Prefix B :=
  ⟨category decl.rule, extendedCarrier decl.rule, extendPaths decl.rule P.paths decl.evaluation,
    SignatureNativePrefixMatchingLimits.extend decl.rule P.limits,
    SignatureNativePrefixMatchingLimits.rightMatchingExtend decl.rule decl.evaluation P.matching⟩

def exactInput : PreservesPullbacks P.limits decl.input :=
  fun a b fib => preserves (P.limits.pullback a b fib) decl.formation

def exactGuard : PreservesPullbacks P.limits (guardShape decl.input decl.parameter decl.face) :=
  fun a b fib => preserves (P.limits.pullback a b fib) (.guard decl.parameter decl.face decl.formation)

/-- The emitted constructor can itself be read as an expression in the next
    declaration at any typed substitution of its original arguments. -/
def value : Morphism (weaken decl.rule decl.evaluation decl.input) (totals decl.next.paths) :=
  constructorValue decl.rule decl.evaluation

def retainedInput : Generated decl.next.paths (weaken decl.rule decl.evaluation decl.input) :=
  weakenGenerated decl.rule decl.evaluation decl.formation

open SignatureNativePrefixPathRules

/-- The path-input declaration builds both signed boundaries from the named
    endpoints and requires no separate guard or whole-path evaluation proof. -/
def pathInput {S : Shape P.paths} (generated : Generated P.paths S)
    (index : Morphism S (indices P.paths)) (ends : Bool → Morphism S (totals P.paths)) :
    Declaration P where
  input := SignatureNativePrefixPathRules.input index ends
  formation := SignatureNativePrefixPathRules.generated index ends generated
  externalProfile := SignatureNativePathInputRule.Clock
  parameter := clock index ends
  face := SignatureNativePathInputRule.clockGuard
  index := result index ends
  boundary := SignatureNativePrefixPathRules.boundary index ends
  over := boundary_over index ends

end Declaration

/-- A finite source telescope uses the actual successor for every later
    declaration. The last prefix belongs to the construction. -/
inductive Telescope : Prefix B → Prefix B → Type (u+3) where
  | empty (P : Prefix B) : Telescope P P
  | step {P Q : Prefix B} (decl : Declaration P) : Telescope decl.next Q → Telescope P Q

namespace Telescope

def length {P Q : Prefix B} : Telescope P Q → Nat
  | .empty _ => 0
  | .step _ tail => tail.length + 1

def append {P Q R : Prefix B} (first : Telescope P Q) (last : Telescope Q R) : Telescope P R :=
  match first with
  | .empty _ => last
  | .step decl tail => .step decl (tail.append last)

theorem append_length {P Q R : Prefix B} (first : Telescope P Q) (last : Telescope Q R) :
    (first.append last).length = first.length + last.length := by
  induction first with
  | empty => simp [append, length]
  | step _ tail ih => simp [append, length, ih, Nat.add_right_comm]

end Telescope

end
end NatCubical.Glue.Sections.SignatureNativeCompiledTelescope
