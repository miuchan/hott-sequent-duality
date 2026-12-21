import CubicalSignatureNativePrefixRestrictions
import CubicalSignatureNativeCompiledBoundaryComparison

namespace NatCubical.Glue.Sections.SignatureNativeRetainedWrittenBoundaries

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativeMixedTelescope (Telescope)
open SignatureNativePrefixRestrictions (Restriction ofTelescope ofTelescope_coordinates)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixExactExpressions (Generated)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions total projection)
open SignatureNativePrefixCheckedEndpointBoundaries (Target ValueRead Clause)
open SignatureNativePrefixResolutionDescent (Guard)
open SignatureNativeCompiledBoundaryComparison (Presentation)
open SignatureNativePrefixGuardedEndpoints (Rule)

universe u v

noncomputable section

variable {B : Context.{u}} {old next : Prefix B}
  (r : Restriction old next) (coordinates : r.Coordinates)

/-- Each constructor of the evaluated arity language is retained by
    restricting to the actual earlier models and their whole paths. -/
def generated : {S : Shape old.paths} → Generated old.paths S → Generated next.paths (r.shape S)
  | _, .index => coordinates.index.symm ▸ .index
  | _, .total => coordinates.total.symm ▸ .total
  | _, .fixed K => .fixed K
  | _, .paths body => .paths (generated body)
  | _, .products part children => .products (fun j => r.shape (part j)) (fun j => generated (children j))
  | _, .compatible left right first second common =>
    .compatible (r.morphism left) (r.morphism right) (generated first) (generated second) (generated common)
  | _, .table q slot body => .table q (r.morphism slot) (generated body)
  | _, .guard p face body => .guard (r.morphism p) face (generated body)

def site {scope : Scope.{u}} (location : Site old.paths scope) : Site next.paths scope where
  input := r.shape location.input
  generated := generated r coordinates location.generated
  parameter := r.morphism location.parameter
  chart X := location.chart (r.functor.obj X)
  over X := location.over (r.functor.obj X)

variable {S : Shape old.paths}

def endpoint (entry : Endpoint S) : Endpoint (r.shape S) where
  family X := entry.family (r.functor.obj X)
  change f := entry.change (r.functor.map f)
  map_id X := (congrArg (fun arrow => (entry.change arrow).value) (r.functor.map_id X)).trans (entry.map_id _)
  map_comp f g := (congrArg (fun arrow => (entry.change arrow).value) (r.functor.map_comp f g)).trans (entry.map_comp _ _)

/-- The retained display uses the exact old family and whole path,
    with the apex comparison as its original input. -/
def motions {entry : Endpoint S} (motion : Motions entry) : Motions (endpoint r entry) where
  value f := (r.shape (total entry motion)).motion f
  projects f := (r.morphism (projection entry motion)).preserves f |>.symm
  lower f := (r.shape (total entry motion)).motion_lower f
  upper f := (r.shape (total entry motion)).motion_upper f
  graph f := (r.shape (total entry motion)).motion_graph f

variable {entry : Endpoint S} {motion : Motions entry} {host : Host.{u}}
  {scope : Scope.{u}} {location : Site old.paths scope} {written : RawTerm}

def target (check : Target entry host location written) : Target (endpoint r entry) host (site r coordinates location) written where
  code := check.code
  checked := check.checked
  index := r.morphism check.index
  names X := check.names (r.functor.obj X)

def value (read : ValueRead motion host location written) : ValueRead (motions r motion) host (site r coordinates location) written where
  lexical := read.lexical
  checked := read.checked
  code := read.code
  member := read.member
  erased := read.erased
  native := r.morphism read.native
  observes X := read.observes (r.functor.obj X)

variable {check : Target entry host location written}

def clause (piece : Clause check motion) : Clause (target r coordinates check) (motions r motion) where
  face := piece.face
  written := piece.written
  read := value r coordinates piece.read
  selected := piece.selected
  checked := piece.checked
  atIndex := congrArg r.morphism piece.atIndex

variable {I : Type v} {full : Guard scope.base} (system : Presentation (motion := motion) check full I)

/-- Reinterpret the same written face and corner certificates after an
    actual sequence of extensions of the native model prefix. -/
def presentation : Presentation (motion := motions r motion) (target r coordinates check) full I where
  clauses i := clause r coordinates (system.clauses i)
  cover := system.cover
  recheck i := ⟨(system.recheck i).written, (system.recheck i).read, (system.recheck i).original⟩
  corners i j := system.corners i j

def rule (original : Rule entry motion) : Rule (endpoint r entry) (motions r motion) where
  profile := original.profile
  input := r.shape original.input
  parameter := r.morphism original.parameter
  face := original.face
  result := r.morphism original.result
  boundary := r.morphism original.boundary
  describes := congrArg r.morphism original.describes

/-- Compiling the retained presentation uses the literal earlier
    native rule, including both the output index and whole boundary. -/
theorem boundary_exact : (presentation r coordinates system).rule.boundary = r.morphism system.rule.boundary := by
  let moved := presentation r coordinates system
  apply SignatureNativePrefixResolutionDescent.ext (site r coordinates location).parameter moved.cover
  intro i
  have before := SignatureNativePrefixCheckedBoundaryCech.reads system.clauses full system.cover system.recheck system.corners i
  have after := SignatureNativePrefixCheckedBoundaryCech.reads moved.clauses full moved.cover moved.recheck moved.corners i
  exact after.trans (congrArg r.morphism before.symm)

theorem rule_exact : (presentation r coordinates system).rule = rule r system.rule := by
  have boundary := boundary_exact r coordinates system
  unfold Presentation.rule SignatureNativePrefixCheckedBoundaryCech.rule SignatureNativePrefixGuardedEndpoints.compileBoundary rule
  cases boundary
  rfl

/-- Every checked boundary can be retained throughout a mixed model
    telescope without an independently chosen semantic arity transport. -/
def through (tape : Telescope old next) := presentation (ofTelescope tape) (ofTelescope_coordinates tape) system

end
end NatCubical.Glue.Sections.SignatureNativeRetainedWrittenBoundaries
