import CubicalLexicalSyntax
import CubicalLexicalDeclarations
import CubicalParameterExpectedOrdinary
import CubicalParameterExpectedCubical
import CubicalParameterSurfaceOrdinarySynthesis
import CubicalSurfaceCubicalHeads

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)
open DependentPaths (Ambient Endpoints endpointSite formPath pathType)

/-- Named primitives and proof-producing local tests supplied by the
host. A host can decline a test outside its represented data. -/
structure LexicalHost where
  conversions : Conversions
  typeName : ∀ {context : Presheaf.{0}} {count : Nat}, Telescope context count → Nat → Option (ExpectedType context)
  termName : ∀ {context : Presheaf.{0}} {count : Nat} (scope : Telescope context count),
    Nat → Option (SurfaceReading scope)
  pathHead : ∀ {context : Presheaf.{0}} (expected : ExpectedType context),
    Option (ExpectedType.StandardPathHead expected)
  pathBoundary : ∀ {context : Presheaf.{0}} (ambient : Ambient context),
    Option (DependentPaths.BoundaryCheck ambient)
  glueBoundary : ∀ {context : Presheaf.{0}} (input : DisplayedGlueInput.{0} context),
    Option (DependentGlue.BoundaryCheck input)
  kanBoundary : ∀ {context : Presheaf.{0}} {arity : Nat} (faces : Fin arity → DependentKan.Exterior context)
    (ambient : Ambient context), Option (DependentKan.BoundaryCheck faces ambient)

namespace Lexical

structure TypeReading (context : Presheaf.{0}) where
  expected : ExpectedType context
  canonicalPath : Option (ExpectedType.StandardPathHead expected) := none

/-- The wall table carries the *whole* checked line at each actual
restricted telescope, including its chosen typed family. -/
structure WallReadings {context : Presheaf.{0}} (scope : Telescope context count)
    {ambient : Ambient context} (form : Derivation _ ambient) where
  arity : Nat
  guards : Fin arity → WrittenFace scope
  checked : (i : Fin arity) → SurfaceAt (.dimension (.face scope (guards i).interpret.face))
    (.pull form (guards i).interpret.includeInterval)

private def endpoints {context : Presheaf.{0}} {scope : Telescope context count}
    {ambient : Ambient context} (form : Derivation _ ambient)
    (lower : SurfaceAt scope (.pull form (endpointSite context false)))
    (upper : SurfaceAt scope (.pull form (endpointSite context true))) :
    Endpoints ambient
  | false => lower.member
  | true => upper.member

/-- Assemble the actual Kan box after all its lexical premises have
been checked in their own telescopes. -/
def checkKanBoundary (host : LexicalHost) {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
    {ambient : TypeReading (Russell.UATransport.intervalProduct context)}
    (lower : SurfaceAt scope (.pull ambient.expected.form (endpointSite context false)))
    (sides : WallReadings scope ambient.expected.form) : Option (SurfaceReading scope) :=
  let faces : Fin sides.arity → DependentKan.Exterior context := fun i => (sides.guards i).interpret
  match host.kanBoundary faces ambient.expected.type with
  | none => none
  | some boundary =>
    if accepted : boundary.test lower.member (fun i => (sides.checked i).member) = true then
      some (SurfaceReading.ofDecorated (.compose faces sides.guards rfl ambient.expected.form lower.term
        (fun i => (sides.checked i).term) ((boundary.exact _ _).mp accepted)))
    else none

mutual

def inferTypeWithDeclarations (host : LexicalHost) {context : Presheaf.{0}} {count : Nat} (scope : Telescope context count)
    (declarations : VariableDeclarations scope)
    (code : LexicalType count scope.dimensionCount) : Option (TypeReading context) := do
  match code with
  | .name label =>
    return ⟨← host.typeName scope label, none⟩
  | .pi domain codomain =>
    let head ← inferTypeWithDeclarations host scope declarations domain
    let tail ← inferTypeWithDeclarations host (.term scope head.expected.type) (declarations.termExtension head.expected.form) codomain
    return ⟨⟨head.expected.type.pi tail.expected.type, .pi head.expected.form tail.expected.form⟩, none⟩
  | .sigma domain codomain =>
    let head ← inferTypeWithDeclarations host scope declarations domain
    let tail ← inferTypeWithDeclarations host (.term scope head.expected.type) (declarations.termExtension head.expected.form) codomain
    return ⟨⟨head.expected.type.sigma tail.expected.type, .sigma head.expected.form tail.expected.form⟩, none⟩
  | .path family lower upper =>
    let opened ← inferTypeWithDeclarations host (.dimension scope) declarations.dimensionExtension family
    let form := opened.expected.form
    let low ← checkWithDeclarations host scope declarations lower ⟨⟨_, .pull form (endpointSite context false)⟩, none⟩
    let high ← checkWithDeclarations host scope declarations upper ⟨⟨_, .pull form (endpointSite context true)⟩, none⟩
    let ends := endpoints form low high
    return ⟨⟨pathType ends, formPath form ends⟩, some (.formed form ends)⟩
termination_by (code.weight, 0)
decreasing_by
  all_goals simp_wf
  all_goals try simp only [LexicalType.weight]
  all_goals
    first
    | apply Prod.Lex.right
      decide
    | apply Prod.Lex.left
      first
      | exact Nat.lt_succ_self _
      | exact Nat.lt_succ_of_le (Nat.le_add_left _ _)
      | exact Nat.lt_succ_of_le (Nat.le_add_right _ _)
      | exact Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
      | omega

def synthesizeWithDeclarations (host : LexicalHost) {context : Presheaf.{0}} {count : Nat} (scope : Telescope context count)
    (declarations : VariableDeclarations scope)
    (term : LexicalTerm count scope.dimensionCount) : Option (SurfaceReading scope) := do
  match term with
  | .name label => host.termName scope label
  | .variable index => some (declarations.readVariable index)
  | .apply function argument =>
    let fn ← synthesizeWithDeclarations host scope declarations function
    let product ← fn.productHead
    let arg ← checkWithDeclarations host scope declarations argument ⟨⟨product.domain, product.head⟩, none⟩
    return product.applyExact arg.term
  | .first operand => (← synthesizeWithDeclarations host scope declarations operand).first
  | .second operand => (← synthesizeWithDeclarations host scope declarations operand).second
  | .pathApply path position => (← synthesizeWithDeclarations host scope declarations path).pathApplyScoped position
  | .unglue operand => (← synthesizeWithDeclarations host scope declarations operand).unglue
  | .annotate type operand =>
    let expected ← inferTypeWithDeclarations host scope declarations type
    let result ← checkWithDeclarations host scope declarations operand expected
    return SurfaceReading.ofDecorated result.term
  | .compose family cap walls =>
    let ambient ← inferTypeWithDeclarations host (.dimension scope) declarations.dimensionExtension family
    let form := ambient.expected.form
    let lower ← checkWithDeclarations host scope declarations cap ⟨⟨_, .pull form (endpointSite context false)⟩, none⟩
    let sides ← checkWallsWithDeclarations host scope declarations form walls
    checkKanBoundary host lower sides
  | _ => none
termination_by (term.weight, 0)
decreasing_by
  all_goals simp_wf
  all_goals try simp only [LexicalTerm.weight]
  all_goals
    first
    | apply Prod.Lex.right
      decide
    | apply Prod.Lex.left
      first
      | exact Nat.lt_succ_self _
      | exact Nat.lt_succ_of_le (Nat.le_add_left _ _)
      | exact Nat.lt_succ_of_le (Nat.le_add_right _ _)
      | exact Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
      | omega

def checkWithDeclarations (host : LexicalHost) {context : Presheaf.{0}} {count : Nat} (scope : Telescope context count)
    (declarations : VariableDeclarations scope)
    (term : LexicalTerm count scope.dimensionCount) (expected : TypeReading context) :
    Option (SurfaceAt scope expected.expected.form) :=
  match term with
  | .lambda body =>
    expected.expected.checkLambda
      (fun {domain} {_} head tail => checkWithDeclarations host (.term scope domain) (declarations.termExtension head) body ⟨⟨_, tail⟩, none⟩)
  | .pair lhs rhs =>
    expected.expected.checkPair (fun head => checkWithDeclarations host scope declarations lhs ⟨⟨_, head⟩, none⟩)
      (fun next => checkWithDeclarations host scope declarations rhs ⟨⟨_, next⟩, none⟩)
  | .pathAbstract body =>
    let checkBody : ExpectedType.PathBodyCheck scope :=
      fun goal => checkWithDeclarations host (.dimension scope) declarations.dimensionExtension body ⟨goal, none⟩
    match expected.canonicalPath with
    | some head => head.checkOptional checkBody host.pathBoundary
    | none => expected.expected.checkPathOptional host.pathHead checkBody host.pathBoundary
  | .glue base part =>
    expected.expected.checkGlueOptional (fun goal => checkWithDeclarations host scope declarations base ⟨goal, none⟩)
      (fun face goal => checkWithDeclarations host (.face scope face) (declarations.faceExtension face) part ⟨goal, none⟩) host.glueBoundary
  | term => (synthesizeWithDeclarations host scope declarations term).bind (fun read => read.coerce host.conversions expected.expected.form)
termination_by (term.weight, 1)
decreasing_by
  all_goals simp_wf
  all_goals try simp only [LexicalTerm.weight]
  all_goals
    first
    | apply Prod.Lex.right
      decide
    | apply Prod.Lex.left
      first
      | exact Nat.lt_succ_self _
      | exact Nat.lt_succ_of_le (Nat.le_add_left _ _)
      | exact Nat.lt_succ_of_le (Nat.le_add_right _ _)
      | exact Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
      | omega

def checkWallsWithDeclarations (host : LexicalHost) {context : Presheaf.{0}} {count : Nat} (scope : Telescope context count)
    (declarations : VariableDeclarations scope)
    {ambient : Ambient context} (form : Derivation _ ambient)
    (walls : LexicalWalls count scope.dimensionCount) : Option (WallReadings scope form) := do
  match walls with
  | .empty => some ⟨0, fun i => i.elim0, fun i => i.elim0⟩
  | .extend guard line rest =>
    let written := WrittenFace.ofScoped scope guard
    let face := written.interpret
    let localScope := Telescope.dimension (Telescope.face scope face.face)
    let checked ← checkWithDeclarations host localScope (declarations.faceExtension face.face).dimensionExtension line ⟨⟨_, .pull form face.includeInterval⟩, none⟩
    let tail ← checkWallsWithDeclarations host scope declarations form rest
    return ⟨tail.arity + 1, Fin.cases written tail.guards, Fin.cases checked tail.checked⟩
termination_by (walls.weight, 0)
decreasing_by
  all_goals simp_wf
  all_goals try simp only [LexicalWalls.weight]
  all_goals
    first
    | apply Prod.Lex.right
      decide
    | apply Prod.Lex.left
      first
      | exact Nat.lt_succ_self _
      | exact Nat.lt_succ_of_le (Nat.le_add_left _ _)
      | exact Nat.lt_succ_of_le (Nat.le_add_right _ _)
      | exact Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
      | omega

end

def inferType (host : LexicalHost) {context : Presheaf.{0}} {count : Nat} (scope : Telescope context count)
    (code : LexicalType count scope.dimensionCount) : Option (TypeReading context) :=
  inferTypeWithDeclarations host scope (VariableDeclarations.default scope) code

def synthesize (host : LexicalHost) {context : Presheaf.{0}} {count : Nat} (scope : Telescope context count)
    (term : LexicalTerm count scope.dimensionCount) : Option (SurfaceReading scope) :=
  synthesizeWithDeclarations host scope (VariableDeclarations.default scope) term

def check (host : LexicalHost) {context : Presheaf.{0}} {count : Nat} (scope : Telescope context count)
    (term : LexicalTerm count scope.dimensionCount) (expected : TypeReading context) :
    Option (SurfaceAt scope expected.expected.form) :=
  checkWithDeclarations host scope (VariableDeclarations.default scope) term expected

end Lexical

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma
