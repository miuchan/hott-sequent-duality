import CubicalLexicalElaboration
import CubicalParameterSurfaceValues

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)
open MixedSubstitution (Code)
open DependentPaths (Ambient Endpoints endpointSite formPath pathType)

variable {context : Presheaf.{0}} {scope : Telescope context count}

def checkAtType (host : LexicalHost) (declarations : VariableDeclarations scope)
    (type : LexicalType count scope.dimensionCount) (term : LexicalTerm count scope.dimensionCount) :
    Option (SurfaceReading scope) := do
  let expected ← inferTypeWithDeclarations host scope declarations type
  let result ← checkWithDeclarations host scope declarations term expected
  return SurfaceReading.ofDecorated result.term

theorem check_reading (host : LexicalHost) (declarations : VariableDeclarations scope)
    (term : LexicalTerm count scope.dimensionCount) (expected : TypeReading context)
    {checked : SurfaceAt scope expected.expected.form}
    (_found : checkWithDeclarations host scope declarations term expected = some checked) :
    checked.term.inferredMember = ⟨expected.expected.type, checked.member, expected.expected.form⟩ :=
  congrArg (InferredMember.mk _ checked.member) checked.formation

/-- An argument is checked at the actual domain recovered from the
function. It need not synthesize a type before that domain is known. -/
theorem synthesize_apply_exact (host : LexicalHost) (declarations : VariableDeclarations scope)
    (fn arg : LexicalTerm count scope.dimensionCount) (result : SurfaceReading scope) :
    synthesizeWithDeclarations host scope declarations (.apply fn arg) = some result ↔
      ∃ function, synthesizeWithDeclarations host scope declarations fn = some function ∧
        ∃ product, function.productHead = some product ∧
          ∃ argument : SurfaceAt scope product.head,
            checkWithDeclarations host scope declarations arg ⟨⟨product.domain, product.head⟩, none⟩ = some argument ∧
            product.applyExact argument.term = result := by
  rw [synthesizeWithDeclarations]
  simp [Option.bind_eq_bind, Option.bind_eq_some_iff, Pure.pure]

/-- An explicit lexical Path type generates its own canonical line
witness, so subsequent introduction at that type can use it directly. -/
theorem inferType_path_has_head (host : LexicalHost) (declarations : VariableDeclarations scope)
    (family : LexicalType count (scope.dimensionCount + 1)) (lower upper : LexicalTerm count scope.dimensionCount)
    {found : TypeReading context}
    (accepted : inferTypeWithDeclarations host scope declarations (.path family lower upper) = some found) :
    ∃ head : ExpectedType.StandardPathHead found.expected, found.canonicalPath = some head := by
  rw [inferTypeWithDeclarations] at accepted
  obtain ⟨opened, _, rest⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨low, _, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨high, _, selected⟩ := Option.bind_eq_some_iff.mp rest
  cases Option.some.inj selected
  exact ⟨_, rfl⟩

def wallCount : LexicalWalls terms dimensions → Nat
  | .empty => 0
  | .extend _ _ rest => wallCount rest + 1

theorem checked_wall_count (host : LexicalHost) (declarations : VariableDeclarations scope)
    {ambient : Ambient context} (form : Derivation _ ambient) :
    (walls : LexicalWalls count scope.dimensionCount) →
    {compiled : WallReadings scope form} →
    checkWallsWithDeclarations host scope declarations form walls = some compiled →
    compiled.arity = wallCount walls
  | .empty, _, checked => by
    rw [checkWallsWithDeclarations] at checked
    cases Option.some.inj checked
    rfl
  | .extend face line rest, _, checked => by
    rw [checkWallsWithDeclarations] at checked
    obtain ⟨wall, _, lowered⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨tail, selected, exact⟩ := Option.bind_eq_some_iff.mp lowered
    cases Option.some.inj exact
    exact congrArg (fun n => n + 1) (checked_wall_count host declarations form rest selected)
termination_by walls => walls.weight
decreasing_by simp_wf; simp only [LexicalWalls.weight]; omega

def wallGuards : LexicalWalls terms dimensions → List (BoundSides.Dimension dimensions)
  | .empty => []
  | .extend guard _ rest => guard :: wallGuards rest

/-- The finite checked family has exactly the guards as written, in
the same order. Each recorded code denotes its actual scoped face. -/
theorem checked_wall_guards (host : LexicalHost) (declarations : VariableDeclarations scope)
    {ambient : Ambient context} (form : Derivation _ ambient) :
    (walls : LexicalWalls count scope.dimensionCount) →
    {compiled : WallReadings scope form} →
    checkWallsWithDeclarations host scope declarations form walls = some compiled →
    List.ofFn compiled.guards = (wallGuards walls).map (WrittenFace.ofScoped scope)
  | .empty, _, checked => by
    rw [checkWallsWithDeclarations] at checked
    cases Option.some.inj checked
    rfl
  | .extend head line rest, _, checked => by
    rw [checkWallsWithDeclarations] at checked
    obtain ⟨wall, _, lowered⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨tail, selected, exact⟩ := Option.bind_eq_some_iff.mp lowered
    cases Option.some.inj exact
    simp only [List.ofFn_succ, Fin.cases_zero, Fin.cases_succ, wallGuards, List.map_cons]
    simpa using congrArg (List.cons (WrittenFace.ofScoped scope head))
      (checked_wall_guards host declarations form rest selected)
termination_by walls => walls.weight
decreasing_by simp_wf; simp only [LexicalWalls.weight]; omega

def elaborate (host : LexicalHost) (declarations : VariableDeclarations scope)
    (term : LexicalTerm count scope.dimensionCount) : Option (ParameterSurface scope) :=
  (synthesizeWithDeclarations host scope declarations term).map fun read => .decorated read.term

theorem elaborate_reading (host : LexicalHost) (declarations : VariableDeclarations scope)
    (term : LexicalTerm count scope.dimensionCount) (receiver : Conversions) :
    (elaborate host declarations term).bind (ParameterSurface.infer receiver) =
      (synthesizeWithDeclarations host scope declarations term).map SurfaceReading.inferredMember := by
  unfold elaborate
  cases synthesizeWithDeclarations host scope declarations term <;> rfl

theorem elaborate_cutFree (host : LexicalHost) (declarations : VariableDeclarations scope)
    (term : LexicalTerm count scope.dimensionCount) {result : ParameterSurface scope}
    (found : elaborate host declarations term = some result) :
    result.CutFreeSyntax := by
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp found
  trivial

def elaborateAlong {new : Presheaf.{0}} {target : Telescope new newCount} {change : Map new context}
    (host : LexicalHost) (declarations : VariableDeclarations scope) (term : LexicalTerm count scope.dimensionCount)
    (_written : Code new scope change) : Option (ParameterSurface target) :=
  (synthesizeWithDeclarations host scope declarations term).map (fun read => .decorated (read.term.pull target change))

theorem elaborateAlong_reading {new : Presheaf.{0}} {target : Telescope new newCount} {change : Map new context}
    (host : LexicalHost) (declarations : VariableDeclarations scope) (term : LexicalTerm count scope.dimensionCount)
    (written : Code new scope change) (receiver : Conversions) :
    (elaborateAlong (target := target) host declarations term written).bind (ParameterSurface.infer receiver) =
      (synthesizeWithDeclarations host scope declarations term).map (fun read =>
        ⟨read.type.reindex change, read.member.pull change, .pull read.formation change⟩) := by
  unfold elaborateAlong
  cases synthesizeWithDeclarations host scope declarations term with
  | none => rfl
  | some source => exact congrArg some (source.pull_reading target change)

def normalize (host : LexicalHost) (declarations : VariableDeclarations scope)
    (term : LexicalTerm count scope.dimensionCount) : Option (ParameterSurface scope) :=
  (synthesizeWithDeclarations host scope declarations term).map fun obtained =>
    .decorated obtained.term.normalizeValues.term

theorem normalize_reading (host : LexicalHost) (declarations : VariableDeclarations scope)
    (term : LexicalTerm count scope.dimensionCount) (receiver : Conversions) :
    (normalize host declarations term).bind (ParameterSurface.infer receiver) =
      (synthesizeWithDeclarations host scope declarations term).map SurfaceReading.inferredMember := by
  unfold normalize
  cases synthesizeWithDeclarations host scope declarations term with
  | none => rfl
  | some result => exact congrArg some (ParameterDecorated.normalizeValues_reading result.term)

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical
