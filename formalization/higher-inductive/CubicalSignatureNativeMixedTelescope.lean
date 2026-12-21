import CubicalSignatureNativeMixedPrefixes
import CubicalSignatureNativeMixedCodeLineExtension
import CubicalSignatureNativeMixedCodeLineNamedExtension
import CubicalSignatureNativePrefixRecipeCompiler
import CubicalSignatureNativePrefixGuardedEndpointPaths

namespace NatCubical.Glue.Sections.SignatureNativeMixedTelescope

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape Morphism indices totals external)
open SignatureNativePrefixArityLimits (product pathShape pullback)
open SignatureNativePrefixIdentityInputs (identityArity requestShapes prescribed observed)
open SignatureNativePrefixTables (tabulate)
open SignatureNativePrefixRuleCompilation (arity guardShape compile pathEvaluation)
open SignatureNativeGuardedCellFilling (inclusion)
open SignatureNativePrefixShapePullbacks (product_pullback path_pullback compatibility_pullback)
open SignatureNativePrefixTablePullbacks (tabulate_preserves)
open SignatureNativePrefixGuardPullbacks (guard_preserves)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B}

namespace Supported

def products {J : Type u} (part : J → Shape P.paths) (has : ∀ j, P.Supported (part j)) :
    P.Supported (product part) :=
  fun a b fib => product_pullback (P.pullback a b fib).1.cone part (fun j => has j a b fib)

def paths {S : Shape P.paths} (has : P.Supported S) : P.Supported (pathShape S) :=
  fun a b fib => path_pullback (P.pullback a b fib).1.cone (has a b fib)

def compatible {L R D : Shape P.paths} (l : Morphism L D) (r : Morphism R D)
    (ls : P.Supported L) (rs : P.Supported R) (ds : P.Supported D) : P.Supported (pullback l r) :=
  fun a b fib => compatibility_pullback (P.pullback a b fib).1.cone l r (ls a b fib) (rs a b fib) (ds a b fib)

def externalTable {S : Shape P.paths} {Q K : Context.{u}} (q : Map Q K)
    (coordinate : Morphism S (external P.paths Q)) (has : P.Supported S) : P.Supported (tabulate q coordinate) :=
  fun a b fib => tabulate_preserves q coordinate (P.pullback a b fib).1.cone (has a b fib)

def guard {S : Shape P.paths} {K : Context.{u}} (parameter : Morphism S (external P.paths K))
    (face : CofibrantParameterFace Cofibrations.original K) (has : P.Supported S) :
    P.Supported (guardShape S parameter face) :=
  fun a b fib => guard_preserves S parameter face (P.pullback a b fib).1.cone (has a b fib)

/-- The compatibility witness for an identity can use any supported
    declared sort, including the one introduced by a preceding universe. -/
def relative {S E I : Shape P.paths} (over : Morphism E I)
    (index : Morphism S I) (ends : Bool → Morphism S E)
    (s : P.Supported S) (e : P.Supported E) (i : P.Supported I) :
    P.Supported (identityArity over index ends) :=
  compatible (prescribed index ends) (observed over) s (paths e)
    (products (requestShapes E I) fun
      | .endpoint _ => e
      | .index => paths i)

end Supported

structure Guarded (P : Prefix B) where
  input : Shape P.paths
  supported : P.Supported input
  profile : Context.{u}
  parameter : Morphism input (external P.paths profile)
  face : CofibrantParameterFace Cofibrations.original profile
  index : Morphism input (indices P.paths)
  boundary : Morphism (guardShape input parameter face) (totals P.paths)
  over : ∀ X, (boundary.map X).thenMap (P.carrier.obj X).projection.value =
    (inclusion ((arity input parameter face).face X)).thenMap (index.map X)

namespace Guarded

variable (decl : Guarded P)

def rule : SignatureNativeGuardedCellModels.Rule P.carrier :=
  compile decl.input decl.parameter decl.face decl.index decl.boundary decl.over

def evaluation {X Y : P.models.Obj} (f : P.models.Hom X Y) :=
  pathEvaluation decl.input decl.parameter decl.face f decl.index decl.boundary decl.over

def next : Prefix B := P.guard decl.rule decl.evaluation

def guard_supported : P.Supported (guardShape decl.input decl.parameter decl.face) :=
  Supported.guard decl.parameter decl.face decl.supported

def weaken_supported {T : Shape P.paths} (has : P.Supported T) :
    decl.next.Supported (SignatureNativePrefixExpressions.weaken decl.rule decl.evaluation T) :=
  fun a b fib => has a.old b.old fib

end Guarded

/-- The actual next model category is available at every declaration of
    the mixed telescope. A universe may read any supported earlier arity. -/
inductive Telescope : Prefix B → Prefix B → Type (u+3) where
  | endAt (P : Prefix B) : Telescope P P
  | guarded {P Q : Prefix B} (d : Guarded P) : Telescope d.next Q → Telescope P Q
  | sort {P Q : Prefix B} (S : Shape P.paths) (has : P.Supported S) :
      Telescope (P.adjoinUniverse S) Q → Telescope P Q
  | endpointGuard {P Q : Prefix B} {S : Shape P.paths}
      {entry : SignatureNativePrefixCodeLineModels.Endpoint S}
      {motion : SignatureNativePrefixEndpointTotals.Motions entry}
      (rule : SignatureNativePrefixGuardedEndpoints.Rule entry motion)
      (names : SignatureNativePrefixEndpointPathNames.Naming entry motion)
      (fibres : SignatureNativePrefixGuardedEndpoints.TerminalFibres rule P.terminal.obj)
      (base : P.Supported S)
      (support : SignatureNativePrefixCodeLineMatchingGlue.EndpointSupport P entry) :
      Telescope (SignatureNativePrefixGuardedEndpoints.adjoin rule names fibres base support) Q → Telescope P Q
  | codeLine {P Q : Prefix B} {S : Shape P.paths}
      (ends : Bool → SignatureNativePrefixCodeLineModels.Endpoint S)
      (checked : SignatureNativeMixedCodeLineExtension.Ready P ends) :
      Telescope (SignatureNativeMixedCodeLineExtension.adjoin P ends checked) Q → Telescope P Q
  | repairedCodeLine {P Q : Prefix B} {S : Shape P.paths}
      (ends : Bool → SignatureNativePrefixCodeLineModels.Endpoint S)
      (unitEnds : ∀ side, (ends side).family P.terminal.obj =
        SignatureNativePointedRoofs.unitFamily (S.space P.terminal.obj))
      (selectedPath : ∀ {X Y : SignatureNativePrefixCodeLineModels.Model ends}
        (f : SignatureNativePrefixCodeLineModels.Arrow X Y), SignatureNativePrefixCodeLineLimits.PathReady f)
      (cones : SignatureNativeMixedCodeLineExtension.Cones P ends) :
      Telescope (SignatureNativeMixedCodeLineExtension.withCones P ends unitEnds selectedPath cones) Q → Telescope P Q
  | namedCodeLine {P Q : Prefix B} {S : Shape P.paths}
      (ends : Bool → SignatureNativePrefixCodeLineModels.Endpoint S)
      (terminal : SignatureNativeMixedCodeLineNamedExtension.TerminalChoice P ends)
      (motion : ∀ side, SignatureNativePrefixEndpointTotals.Motions (ends side))
      (named : ∀ side, SignatureNativePrefixEndpointPathNames.Naming (ends side) (motion side))
      (cones : SignatureNativeMixedCodeLineExtension.Cones P ends) :
      Telescope (SignatureNativeMixedCodeLineNamedExtension.withNamed P ends terminal motion named cones) Q → Telescope P Q

namespace Telescope

def length {P Q : Prefix B} : Telescope P Q → Nat
  | .endAt _ => 0
  | .guarded _ tail => tail.length+1
  | .sort _ _ tail => tail.length+1
  | .endpointGuard _ _ _ _ _ tail => tail.length+1
  | .codeLine _ _ tail => tail.length+1
  | .repairedCodeLine _ _ _ _ tail => tail.length+1
  | .namedCodeLine _ _ _ _ _ tail => tail.length+1

def append {P Q R : Prefix B} (first : Telescope P Q) (last : Telescope Q R) : Telescope P R :=
  match first with
  | .endAt _ => last
  | .guarded d tail => .guarded d (tail.append last)
  | .sort S has tail => .sort S has (tail.append last)
  | .endpointGuard rule names fibres base support tail => .endpointGuard rule names fibres base support (tail.append last)
  | .codeLine ends checked tail => .codeLine ends checked (tail.append last)
  | .repairedCodeLine ends unitEnds select cones tail => .repairedCodeLine ends unitEnds select cones (tail.append last)
  | .namedCodeLine ends terminal motion named cones tail => .namedCodeLine ends terminal motion named cones (tail.append last)

theorem append_length {P Q R : Prefix B} (a : Telescope P Q) (b : Telescope Q R) :
    (a.append b).length = a.length + b.length := by
  induction a <;> simp [append, length, *, Nat.add_right_comm]

end Telescope

end
end NatCubical.Glue.Sections.SignatureNativeMixedTelescope
