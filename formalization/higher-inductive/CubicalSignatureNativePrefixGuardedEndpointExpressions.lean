import CubicalSignatureNativePrefixGuardedEndpointPaths
import CubicalSignatureNativePrefixExactExpressions

namespace NatCubical.Glue.Sections.SignatureNativePrefixGuardedEndpoints

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions total projection)
open SignatureNativePrefixEndpointPathNames (Request Naming)
open SignatureNativePrefixExactExpressions (Generated)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {D : Shape P} {entry : Endpoint D} {motion : Motions entry}
  (rule : Rule entry motion) (names : Naming entry motion)

abbrev extendedPaths : Paths (earlierCarrier rule) :=
  fun {_ _} f => diagram names f

/-- Forget the new field when reading any previously evaluated shape.
    Even its full model path is evaluated at the original prefix. -/
def weaken (S : Shape P) : Shape (extendedPaths rule names) where
  space X := S.space X.old
  change f := S.change f.old
  change_id X := S.change_id X.old
  change_comp f g := S.change_comp f.old g.old
  motion f := S.motion f.old
  motion_lower f := S.motion_lower f.old
  motion_upper f := S.motion_upper f.old
  motion_graph f := S.motion_graph f.old

def weakenMap {S T : Shape P} (value : Morphism S T) :
    Morphism (weaken rule names S) (weaken rule names T) where
  map X := value.map X.old
  natural f := value.natural f.old
  preserves f := value.preserves f.old

def weakenGenerated : {S : Shape P} → Generated P S →
    Generated (extendedPaths rule names) (weaken rule names S)
  | _, .index => .index
  | _, .total => .total
  | _, .fixed K => .fixed K
  | _, .paths prior => .paths (weakenGenerated prior)
  | _, .products family prior => .products (fun i => weaken rule names (family i))
      (fun i => weakenGenerated (prior i))
  | _, .compatible l r prl prr cod =>
      .compatible (weakenMap rule names l) (weakenMap rule names r)
        (weakenGenerated prl) (weakenGenerated prr) (weakenGenerated cod)
  | _, .table q coordinate prior =>
      .table q (weakenMap rule names coordinate) (weakenGenerated prior)
  | _, .guard parameter face prior =>
      .guard (weakenMap rule names parameter) face (weakenGenerated prior)

/-- The actual chosen constructor value is an evaluated map. On a model
    path, the newly constructed apex reads the entire path of that value. -/
def constructorValue :
    Morphism (weaken rule names rule.input) (weaken rule names (total entry motion)) where
  map X := X.value
  natural f := f.preserves
  preserves f := pathValue_full names f

theorem constructor_over :
    (constructorValue rule names).thenMap (weakenMap rule names (projection entry motion)) =
      weakenMap rule names rule.result :=
  Morphism.ext (funext fun X => X.over)

theorem constructor_boundary :
    (weakenMap rule names rule.includeGuard).thenMap (constructorValue rule names) =
      weakenMap rule names rule.boundary :=
  Morphism.ext (funext fun X => X.onBoundary)

section Prefix

variable {old : Prefix B} {A : Shape old.paths} {E : Endpoint A} {M : Motions E}
  (decl : Rule E M) (read : Naming E M) (fibres : TerminalFibres decl old.terminal.obj)
  (base : old.Supported A) (support : EndpointSupport old E)

abbrev next := adjoin decl read fibres base support

/-- A prior evaluated shape retains its exact chosen matching limits
    through the extension. Its new cones observe the old cones literally. -/
def weakenSupported {S : Shape old.paths} (has : old.Supported S) :
    (next decl read fibres base support).Supported (weaken decl read S) :=
  fun a b fib => has a.old b.old fib

def weakenEndpoint {S : Shape old.paths} (earlier : Endpoint S) : Endpoint (weaken decl read S) where
  family X := earlier.family X.old
  change f := earlier.change f.old
  map_id X := earlier.map_id X.old
  map_comp a b := earlier.map_comp a.old b.old

def weakenEndpointSupport {S : Shape old.paths} {earlier : Endpoint S} (has : EndpointSupport old earlier) :
    EndpointSupport (next decl read fibres base support) (weakenEndpoint decl read earlier) :=
  fun a b fib => has a.old b.old fib

def weakenMotions {S : Shape old.paths} {earlier : Endpoint S} (trajectory : Motions earlier) :
    Motions (weakenEndpoint decl read earlier) where
  value f := trajectory.value f.old
  projects f := trajectory.projects f.old
  lower f := trajectory.lower f.old
  upper f := trajectory.upper f.old
  graph f := trajectory.graph f.old

variable {S : Shape old.paths} {earlier : Endpoint S} {trajectory : Motions earlier}

private def readEarlier {X Y : (category decl).Obj} (f : Arrow X Y) {V : Context.{u}}
    (request : Request (weakenEndpoint decl read earlier) f V) : Request earlier f.old V :=
  ⟨request.base, request.cap, request.full, request.cap_over, request.full_over, request.starts⟩

/-- Ignoring the new field preserves exact names of whole requests in
    an earlier output family. The old path is the chosen path on the old arrow. -/
def weakenNaming (named : Naming earlier trajectory) :
    Naming (weakenEndpoint decl read earlier) (weakenMotions decl read trajectory) where
  value {_ _} f {_} request := named.value f.old (readEarlier decl read f request)
  atBase {_ _} f {_} request := named.atBase f.old (readEarlier decl read f request)
  atCap {_ _} f {_} request := named.atCap f.old (readEarlier decl read f request)
  atFull {_ _} f {_} request := named.atFull f.old (readEarlier decl read f request)
  ext {_ _} f {_ _ _} base cap line := named.ext f.old base cap line

end Prefix
end
end NatCubical.Glue.Sections.SignatureNativePrefixGuardedEndpoints
