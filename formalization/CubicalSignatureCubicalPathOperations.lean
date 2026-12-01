import CubicalSignatureBrownPathRows

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalPathOperations

open BoundSides (CubeSub Dimension)
open Signature LedgerIteration ConstructorCharts ScheduledTarget
open RawPrefixRecovery.Models (Rows Full)
open BrownMappingPaths

universe m

section Operations

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {sig : Signature J} {X : Diagram.{m,m,m} J}

/-- The actual presheaf of simultaneous cubical inputs at a common
cube degree, retaining the declared structural sort of each slot. -/
def inputs (sig : Signature J) (X : Diagram.{m,m,m} J) (op : sig.Operation) : Presheaf.{m} :=
  BrownMultiMatching.product fun slot : (sig.head op).inputs.scope.Variable =>
    X.carrier ((sig.head op).inputs.scope.sort slot)

structure NaturalOperations (sig : Signature J) (X : Diagram.{m,m,m} J) where
  degrees : ∀ (op : sig.Operation) (slot : (sig.head op).inputs.scope.Variable),
    (sig.head op).inputs.scope.cube slot = (sig.head op).cube
  apply : ∀ op, Map (inputs sig X op) (X.carrier (sig.head op).sort)

namespace NaturalOperations

variable (operations : NaturalOperations sig X)

/-- Synchronous interpretation of the same operations with an extra
fresh coordinate. The map acts on the actual lifted input cubes. -/
def paths : NaturalOperations sig (pathDiagram X) where
  degrees := operations.degrees
  apply op := applyPaths (operations.apply op)

def run (op : sig.Operation) (env : (sig.head op).inputs.scope.Env X) :
    (X.carrier (sig.head op).sort).At (sig.head op).cube :=
  (operations.apply op).apply (fun slot => operations.degrees op slot ▸ env slot)

/-- Constructor witnesses are their full typed input environments. -/
def records : Rows (C := C) sig X where
  Row op := (sig.head op).inputs.scope.Env X
  input env slot := env slot
  output {op} env := operations.run op env

theorem functional : TargetEvaluation.Functional (operations.records (C := C)) :=
  fun _first _next same => congrArg _ (funext same)

variable {scope : DemandScope.{m,m,m} J}

/-- Evaluation of actual typed terms using this natural algebra.
Applications can have arbitrary small arities and well-founded calls. -/
def evaluate :
    ∀ {i d}, DemandTerm (sig.profile C) scope i d → scope.Env X → (X.carrier i).At d
  | _, _, .var name, env => env name
  | _, _, .restrict sub child, env => (X.carrier _).restrict (evaluate child env) sub
  | _, _, .project arrow child, env => (X.arrow arrow).apply (evaluate child env)
  | _, _, .call op children, env => operations.run op (fun slot => evaluate (children slot) env)

theorem evaluates {i d} (term : DemandTerm (sig.profile C) scope i d) (env : scope.Env X) :
    DemandTerm.Eval (operations.records (C := C)) env term (operations.evaluate term env) := by
  induction term with
  | var name => exact .var name
  | restrict sub child ih => exact .restrict sub ih
  | project arrow child ih => exact .project arrow ih
  | call op children ih =>
    exact DemandTerm.Eval.call (records := operations.records) (env := env) children
      (fun slot => operations.evaluate (children slot) env) ih

theorem eval_iff {i d} (term : DemandTerm (sig.profile C) scope i d) (env : scope.Env X) (value : (X.carrier i).At d) :
    DemandTerm.Eval (operations.records (C := C)) env term value ↔ value = operations.evaluate term env :=
  ⟨fun checked => TargetEvaluation.unique _ env operations.functional term checked (operations.evaluates term env),
    fun same => same.symm ▸ operations.evaluates term env⟩

def test (check : DemandTest (sig.profile C) scope) (env : scope.Env X) : Prop :=
  match check with
  | .defined _ => True
  | .equal first next => operations.evaluate first env = operations.evaluate next env

theorem test_iff (check : DemandTest (sig.profile C) scope) (env : scope.Env X) :
    check.Holds (operations.records (C := C)) env ↔ operations.test check env := by
  cases check with
  | defined term => exact ⟨fun _ => True.intro, fun _ => ⟨_, operations.evaluates term env⟩⟩
  | equal first next =>
    exact ⟨fun ⟨value, lower, upper⟩ =>
      ((operations.eval_iff first env value).mp lower).symm.trans ((operations.eval_iff next env value).mp upper),
      fun same => ⟨_, operations.evaluates first env, same.symm ▸ operations.evaluates next env⟩⟩

/-- All the written domain and computation conditions reduce to
explicit equations of values of the original typed expressions. -/
structure Checks (written : Presentation sig) : Prop where
  guards : ∀ op (env : (sig.head op).inputs.scope.Env X) guard,
    operations.test ((written.domains.context op).test C guard) env
  laws : ∀ {i d} (law : written.Law i d),
    let equation := written.equation law
    ∀ (env : (sig.head equation.op).inputs.scope.Env X),
      operations.evaluate (equation.result.lower C) env =
        (equation.lower C).observe (operations.run equation.op env)

theorem full (written : Presentation sig) (checks : operations.Checks (C := C) written) :
    Full written (operations.records (C := C)) where
  left := {
    functional := operations.functional
    eligible env _ := ⟨env, fun _ => rfl⟩
    reverse {op} env guard :=
      (operations.test_iff ((written.domains.context op).test C guard) env).mpr (checks.guards op env guard) }
  right := fun law env =>
    (checks.laws law env) ▸ operations.evaluates ((written.equation law).result.lower C) env

theorem full_iff (written : Presentation sig) :
    Full written (operations.records (C := C)) ↔ operations.Checks (C := C) written := by
  constructor
  · intro valid
    refine ⟨fun op env guard => (operations.test_iff _ env).mp (valid.1.reverse env guard), ?_⟩
    intro i d law
    dsimp only
    intro env
    exact ((operations.eval_iff ((written.equation law).result.lower C) env _).mp (valid.2 law env)).symm
  · exact operations.full written

/-- If every written guard is a definedness test, all such checks
follow by evaluating the well-founded written constructor terms. -/
theorem defined_guards (written : Presentation sig)
    (defined : ∀ op guard, ∃ (i : J.Obj) (d : Nat) (term : DemandTerm (sig.profile C) (sig.head op).inputs.scope i d),
      (written.domains.context op).test C guard = .defined term)
    (laws : ∀ {i d} (law : written.Law i d),
      let equation := written.equation law
      ∀ (env : (sig.head equation.op).inputs.scope.Env X),
        operations.evaluate (equation.result.lower C) env =
          (equation.lower C).observe (operations.run equation.op env)) :
    operations.Checks (C := C) written := by
  refine ⟨?_, laws⟩
  intro op env guard
  obtain ⟨i,d,term,same⟩ := defined op guard
  rw [same]
  exact True.intro

private theorem restrict_cast (A : Presheaf.{m}) {d e : Nat} (same : d = e)
    (line : A.At (d+1)) (side : Bool) :
    A.restrict ((congrArg (fun degree => degree + 1) same) ▸ line) (CubeSub.close side) =
      same ▸ A.restrict line (CubeSub.close side) := by
  cases same
  rfl

private theorem weaken_cast (A : Presheaf.{m}) {d e : Nat} (same : d = e)
    (value : A.At d) :
    A.restrict (same ▸ value) CubeSub.weaken =
      (congrArg (fun degree => degree + 1) same) ▸ A.restrict value CubeSub.weaken := by
  cases same
  rfl

private theorem castPaths (A : Presheaf.{m}) {d e : Nat} (same : d = e) (value : (BrownMappingPaths.paths A).At d) :
    ((same ▸ value) : (BrownMappingPaths.paths A).At e) =
      ((congrArg (fun degree => degree+1) same) ▸ value : A.At (e+1)) := by
  cases same
  rfl

/-- Closing the fresh coordinate on a generated row is a literal
strict row restriction. Naturality is used at the actual input tuple. -/
def endpointRows (side : Bool) :
    DemandInterpretation.Map (operations.paths.records (C := C)) (operations.records (C := C)) (endpointDiagram X side) where
  row env := env.map (endpointDiagram X side)
  input _ _ := rfl
  output {op} env := by
    let tuple := fun slot => operations.paths.degrees op slot ▸ env slot
    have inputs : (fun slot => operations.degrees op slot ▸ (env.map (endpointDiagram X side)) slot) =
        ((inputs sig X op).restrict tuple (CubeSub.close side)) := by
      funext slot
      have eq := restrict_cast (X.carrier ((sig.head op).inputs.scope.sort slot)) (operations.degrees op slot) (env slot) side
      have move := castPaths (X.carrier ((sig.head op).inputs.scope.sort slot)) (operations.degrees op slot) (env slot)
      exact eq.symm.trans (congrArg (fun value => (X.carrier _).restrict value (CubeSub.close side)) move.symm)
    exact (congrArg (operations.apply op).apply inputs).trans ((operations.apply op).natural tuple (CubeSub.close side)).symm

/-- The constant path is the actual weakening of the entire input tuple.
This strict map keeps the exact original row witness at both endpoints. -/
def constantRows :
    DemandInterpretation.Map (operations.records (C := C)) (operations.paths.records (C := C)) (constantDiagram X) where
  row env := env.map (constantDiagram X)
  input _ _ := rfl
  output {op} env := by
    let tuple := fun slot => operations.degrees op slot ▸ env slot
    have inputs : (fun slot => operations.paths.degrees op slot ▸ (env.map (constantDiagram X)) slot) =
        ((inputs sig X op).restrict tuple CubeSub.weaken) := by
      funext slot
      have eq := weaken_cast (X.carrier ((sig.head op).inputs.scope.sort slot)) (operations.degrees op slot) (env slot)
      have move := castPaths (X.carrier ((sig.head op).inputs.scope.sort slot)) (operations.degrees op slot)
        ((env.map (constantDiagram X)) slot)
      exact move.trans eq.symm
    exact (congrArg (operations.apply op).apply inputs).trans ((operations.apply op).natural tuple CubeSub.weaken).symm

theorem endpoint_constant (side : Bool) (op : sig.Operation) (row : (operations.records (C := C)).Row op) :
    (operations.endpointRows (C := C) side).row ((operations.constantRows (C := C)).row row) = row :=
  funext fun slot => restrict_weaken_close _ (row slot) side

end NaturalOperations

end Operations

section Pointwise

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {sig : Signature J} {X : Diagram.{m,m,m} J} {scope : DemandScope.{m,m,m} J}

/-- A pointwise term uses actual typed calls and structural
projections, at the ambient cube degree of the whole expression. -/
inductive Pointwise (sig : Signature J) (scope : DemandScope.{m,m,m} J) : J.Obj → Type m
  | var (name : scope.Variable) : Pointwise sig scope (scope.sort name)
  | project {i j} (arrow : J.Hom i j) : Pointwise sig scope i → Pointwise sig scope j
  | call (op : sig.Operation)
      (arguments : ∀ slot, Pointwise sig scope ((sig.head op).inputs.scope.sort slot)) :
      Pointwise sig scope (sig.head op).sort

def sameDegreeInputs (scope : DemandScope.{m,m,m} J) (X : Diagram.{m,m,m} J) : Presheaf.{m} :=
  BrownMultiMatching.product fun name => X.carrier (scope.sort name)

variable (operations : NaturalOperations sig X)

/-- Interpret a pointwise expression as one natural map, valid at
every cube degree. -/
def Pointwise.meaning : ∀ {i}, Pointwise sig scope i → Map (sameDegreeInputs scope X) (X.carrier i)
  | _, .var name => ⟨fun env => env name, fun _ _ => rfl⟩
  | _, .project arrow child => (Pointwise.meaning child).thenMap (X.arrow arrow)
  | _, .call op arguments =>
    (⟨fun env slot => (Pointwise.meaning (arguments slot)).apply env, fun env move =>
      funext fun slot => (Pointwise.meaning (arguments slot)).natural env move⟩ :
      Map (sameDegreeInputs scope X) (inputs sig X op)).thenMap (operations.apply op)

theorem Pointwise.meaning_paths {i : J.Obj} (term : Pointwise sig scope i) :
    term.meaning operations.paths = applyPaths (term.meaning operations) := by
  apply Map.equal_of_apply_eq
  intro d env
  induction term with
  | var _ => rfl
  | project arrow term recursive => exact congrArg (X.arrow arrow).apply recursive
  | call op arguments recursive => exact congrArg (operations.apply op).apply (funext recursive)

/-- The reader records that a written demand term has only pointwise
operations at its declared rank. -/
inductive Pointwise.Reads : ∀ {i d}, DemandTerm (sig.profile C) scope i d → Pointwise sig scope i → Prop
  | var (name : scope.Variable) : Reads (.var name) (.var name)
  | project {i j d} (arrow : J.Hom i j) {term : DemandTerm (sig.profile C) scope i d} {poly : Pointwise sig scope i} :
      Reads term poly → Reads (.project arrow term) (.project arrow poly)
  | call (op : sig.Operation)
      {children : ∀ slot : (sig.profile C).Slot op,
        DemandTerm (sig.profile C) scope ((sig.profile C).inputSort op slot) ((sig.profile C).inputCube op slot)}
      {polynomials : ∀ slot, Pointwise sig scope ((sig.head op).inputs.scope.sort slot)}
      (reads : ∀ slot, Reads (children slot) (polynomials slot)) :
      Reads (DemandTerm.call (R := sig.profile C) (scope := scope) op children) (.call op polynomials)

def atDegree {d : Nat} (ranks : ∀ name, scope.cube name = d)
    (env : scope.Env X) : (sameDegreeInputs scope X).At d :=
  fun name => ranks name ▸ env name

private theorem cast_pointwise {i : J.Obj} {d e : Nat} (change : d = e)
    (poly : Pointwise sig scope i) {ranks : ∀ name, scope.cube name = d}
    {nextRanks : ∀ name, scope.cube name = e} (env : scope.Env X) :
    cast (congrArg (X.carrier i).At change) ((poly.meaning operations).apply (atDegree ranks env)) =
      (poly.meaning operations).apply (atDegree nextRanks env) := by
  cases change
  have same : ranks = nextRanks := Subsingleton.elim _ _
  subst nextRanks
  rfl

theorem Pointwise.Reads.computes {i : J.Obj} {d : Nat} {written : DemandTerm (sig.profile C) scope i d}
    {poly : Pointwise sig scope i} (reads : Pointwise.Reads written poly)
    (ranks : ∀ name, scope.cube name = d) (env : scope.Env X) :
    operations.evaluate written env = (poly.meaning operations).apply (atDegree ranks env) := by
  induction reads with
  | var name =>
    have same : ranks name = rfl := Subsingleton.elim _ _
    change env name = ranks name ▸ env name
    rw [same]
  | project arrow reads recursive =>
    exact congrArg (X.arrow arrow).apply (recursive ranks)
  | @call op children polynomials reads recursive =>
    change (operations.apply op).apply _ = (operations.apply op).apply _
    apply congrArg (operations.apply op).apply
    funext slot
    let same := operations.degrees op slot
    let previous := fun name => (ranks name).trans same.symm
    let sort := (sig.head op).inputs.scope.sort slot
    let move := cast (congrArg (X.carrier sort).At same)
    have normalizeCast (A : Presheaf.{m}) {d e : Nat} (degree : d = e) (value : A.At d) :
        ((degree ▸ value) : A.At e) = cast (congrArg A.At degree) value := by cases degree; rfl
    have castEval := normalizeCast (X.carrier sort) same (operations.evaluate (children slot) env)
    exact castEval.trans ((congrArg move (recursive slot previous)).trans
      (cast_pointwise operations same (polynomials slot) (ranks := previous) (nextRanks := ranks) env))

/-- Equality of the actual pointwise natural maps proves the
corresponding written equality test at the ordinary and path ranks. -/
theorem pointwise_test {i : J.Obj} {d : Nat}
    {first next : DemandTerm (sig.profile C) scope i d} {left right : Pointwise sig scope i}
    (readsLeft : Pointwise.Reads first left) (readsRight : Pointwise.Reads next right)
    (same : left.meaning operations = right.meaning operations) (ranks : ∀ name, scope.cube name = d)
    (env : scope.Env (pathDiagram X)) :
    operations.paths.test (.equal first next) env := by
  have natural : left.meaning operations.paths = right.meaning operations.paths :=
    (left.meaning_paths operations).trans ((congrArg applyPaths same).trans (right.meaning_paths operations).symm)
  exact (readsLeft.computes operations.paths ranks env).trans
    ((congrArg (fun map => map.apply (atDegree ranks env)) natural).trans (readsRight.computes operations.paths ranks env).symm)

/-- A definedness guard requires only evaluation. A written equality
guard can be justified by equality of the two natural interpretations
at every degree, through explicit readers of both expressions. -/
inductive NaturalGuard : DemandTest (sig.profile C) scope → Prop
  | defined {i d} (term : DemandTerm (sig.profile C) scope i d) : NaturalGuard (.defined term)
  | equal {i d} {first next : DemandTerm (sig.profile C) scope i d} {a b : Pointwise sig scope i}
      (firstRead : Pointwise.Reads first a) (nextRead : Pointwise.Reads next b)
      (rank : ∀ name, scope.cube name = d) (values : a.meaning operations = b.meaning operations) :
      NaturalGuard (.equal first next)

namespace NaturalGuard

variable {operations} {test : DemandTest (sig.profile C) scope}

theorem checks (witness : NaturalGuard operations test) (env : scope.Env X) :
    operations.test test env := by
  cases witness with
  | defined term => exact True.intro
  | equal firstRead nextRead rank values =>
    exact (firstRead.computes operations rank env).trans
      ((congrArg (fun map => map.apply (atDegree rank env)) values).trans
        (nextRead.computes operations rank env).symm)

theorem paths (witness : NaturalGuard operations test) : NaturalGuard operations.paths test := by
  cases witness with
  | defined term => exact .defined term
  | @equal i d first next a b firstRead nextRead rank values =>
    exact .equal firstRead nextRead rank
      ((a.meaning_paths operations).trans ((congrArg applyPaths values).trans (b.meaning_paths operations).symm))

end NaturalGuard

private def subject {i : J.Obj} {d : Nat} (equation : Signature.Equation sig i d) :
    Pointwise sig (sig.head equation.op).inputs.scope i :=
  .project equation.project (.call equation.op fun slot => .var slot)

/-- A pointwise written law observes the original output in its
unchanged cube and compares two actual natural terms. -/
structure NaturalLaw {i : J.Obj} {d : Nat} (equation : Signature.Equation sig i d) : Prop where
  rank : (sig.head equation.op).cube = d
  face : HEq equation.face (CubeSub.identity : CubeSub d d)
  values : ∃ poly : Pointwise sig (sig.head equation.op).inputs.scope i,
    Pointwise.Reads (equation.result.lower C) poly ∧
      poly.meaning operations = (subject equation).meaning operations

namespace NaturalLaw

variable {operations} {i : J.Obj} {d : Nat} {equation : Signature.Equation sig i d} (law : NaturalLaw (C := C) operations equation)
include law

theorem paths : NaturalLaw (C := C) operations.paths equation := by
  obtain ⟨poly, reads, values⟩ := law.values
  exact ⟨law.rank, law.face, poly, reads, (poly.meaning_paths operations).trans
    ((congrArg applyPaths values).trans ((subject equation).meaning_paths operations).symm)⟩

omit law in
private theorem identityFace (A : Presheaf.{m}) {first next : Nat} (rank : first = next)
    (face : CubeSub first next) (same : HEq face (CubeSub.identity : CubeSub next next)) (value : A.At first) :
    A.restrict value face = cast (congrArg A.At rank) value := by
  cases rank
  exact (congrArg (A.restrict value) (eq_of_heq same)).trans (A.identity value)

theorem computes (env : (sig.head equation.op).inputs.scope.Env X) :
    operations.evaluate (equation.result.lower C) env =
      (equation.lower C).observe (operations.run equation.op env) := by
  obtain ⟨poly, reads, values⟩ := law.values
  let ranks := fun slot => (operations.degrees equation.op slot).trans law.rank
  let call : Pointwise sig (sig.head equation.op).inputs.scope (sig.head equation.op).sort :=
    .call equation.op fun slot => .var slot
  have moved : (X.carrier (sig.head equation.op).sort).restrict (operations.run equation.op env) equation.face =
      (call.meaning operations).apply (atDegree ranks env) :=
    (identityFace _ law.rank equation.face law.face (operations.run equation.op env)).trans
      (cast_pointwise operations law.rank call (ranks := operations.degrees equation.op) (nextRanks := ranks) env)
  exact (reads.computes operations ranks env).trans
    ((congrArg (fun map => map.apply (atDegree ranks env)) values).trans
      (congrArg (X.arrow equation.project).apply moved).symm)

end NaturalLaw

/-- A path-independent certificate from the actual pointwise readings
of the written guard and law syntax. -/
structure NaturalChecks (written : Presentation sig) : Prop where
  guards : ∀ op guard, NaturalGuard operations ((written.domains.context op).test C guard)
  laws : ∀ {i d} (law : written.Law i d), NaturalLaw (C := C) operations (written.equation law)

namespace NaturalChecks

variable {operations} {written : Presentation sig}

theorem checks (natural : NaturalChecks (C := C) operations written) :
    operations.Checks (C := C) written :=
  ⟨fun op env guard => (natural.guards op guard).checks env, fun law env => (natural.laws law).computes env⟩

theorem paths (natural : NaturalChecks (C := C) operations written) :
    NaturalChecks (C := C) operations.paths written :=
  ⟨fun op guard => (natural.guards op guard).paths, fun law => (natural.laws law).paths⟩

end NaturalChecks

end Pointwise

section Accepted

open DeclarativeRaw.Named (Names)
open RoofLocalization (Model)

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} {header : Table.Checked sorts table}
  {body : Body (J := J) table} {I : Type m} {parts : I → Prefix (C := C) header body}
  (covers : Cover header body parts) {X : Diagram.{m,m,m} J} (operations : NaturalOperations header.signature X)

set_option hygiene false in
local notation "Written" => (stage (sortEq := sortEq) covers).written

def model (checks : operations.Checks (C := C) Written) : Model covers sortEq :=
  ⟨X, operations.records, operations.full Written checks⟩

/-- The row interpretation uses all actual input lines, with no
quotient by endpoints. Its laws are exactly the shifted value checks
on the accepted written terms. -/
def directPathRows
    (checks : operations.Checks (C := C) Written)
    (pathChecks : operations.paths.Checks (C := C) Written) :
    CheckedPathRows covers (model covers operations checks) where
  rows := operations.paths.records
  full := operations.paths.full Written pathChecks
  atEnd := operations.endpointRows
  reflexive := operations.constantRows
  constantEnds := operations.endpoint_constant

/-- Pointwise written equations certify the generated checked path
rows with no separate law assumptions at the path ranks. -/
def directPathRowsOfNatural (natural : NaturalChecks (C := C) operations Written) :
    CheckedPathRows covers (model covers operations natural.checks) :=
  directPathRows covers operations natural.checks natural.paths.checks

end Accepted

namespace AcceptedHigherExample

open ProfileCompiler.Independent
open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)
open AppendConstruction
open RawPrefixRecovery.ScopedDependencyAssembly
open CoherentArityModels.AcceptedBinary (accepted symbol)

private def chainOf {J : SortCategory.{0,0}} {S : DirectedStages.{0}}
    {C : DiagramChain.{0,0,0,0} S J} {sorts : Names Unit J.Obj} {sortEq : DecidableEq J.Obj}
    (_ : AdaptiveSequential.Stage (VarLabel := Unit) (Token := Unit) C sorts sortEq) := C

private abbrev actualChain := chainOf accepted

private def namesOf {J : SortCategory.{0,0}} {S : DirectedStages.{0}}
    {C : DiagramChain.{0,0,0,0} S J} {sorts : Names Unit J.Obj} {sortEq : DecidableEq J.Obj}
    (_ : AdaptiveSequential.Stage (VarLabel := Unit) (Token := Unit) C sorts sortEq) := sorts

private abbrev decisionOf {J : SortCategory.{0,0}} {S : DirectedStages.{0}}
    {C : DiagramChain.{0,0,0,0} S J} {sorts : Names Unit J.Obj} {sortEq : DecidableEq J.Obj}
    (_ : AdaptiveSequential.Stage (VarLabel := Unit) (Token := Unit) C sorts sortEq) := sortEq

private abbrev sortEq := decisionOf accepted

private noncomputable def scopeSource : ScopedRaw accepted.compiled.headers accepted.body :=
  Classical.choice ((scoped_raw_iff accepted.compiled.headers accepted.body sortEq).mpr
    ⟨accepted.compiled.named, accepted.compiled.read, accepted.compiled.scope,
      accepted.compiled.named.scope_replay sortEq Assembly.classical Assembly.classical_complete accepted.compiled.scope,
      accepted.compiled.guards.2.2.1⟩)

private def retainAll : Selection accepted.compiled.headers accepted.body where
  keeps _ := True
  closed _ _ := True.intro

private theorem foundPrefix :
    ∃ part : PrefixLimits.Prefix (C := actualChain) accepted.compiled.headers accepted.body, part.visible = (fun _ => True) := by
  have original := (whole_check_conditions scopeSource _ sortEq).mp (Option.isSome_of_eq_some accepted.replays)
  have guards := conditions_restrict scopeSource _ sortEq retainAll original
  let checked := accept scopeSource retainAll _ sortEq guards
  obtain ⟨part, same, _, _, _⟩ :=
    PrefixLimits.Prefix.exists_of_compiled
      (header := accepted.compiled.headers) (body := accepted.body) (fun _ => True) checked rfl
      (fun key => key.val) (fun key => key.val)
      (scoped_raw_domain scopeSource retainAll)
      (scoped_raw_index scopeSource retainAll)
      (scoped_raw_cell scopeSource retainAll)
  exact ⟨part,same⟩

private noncomputable def parts (_ : Unit) :
    PrefixLimits.Prefix (C := actualChain) accepted.compiled.headers accepted.body := Classical.choose foundPrefix

private theorem cover : PrefixLimits.Cover accepted.compiled.headers accepted.body parts :=
  PrefixLimits.Cover.of_roots accepted.compiled.headers accepted.body (parts := parts)
    (fun root => ⟨(), congrFun (Classical.choose_spec foundPrefix).symm root ▸ True.intro⟩)
    (fun name => name.elim) (fun name => name.elim)

private theorem joinedCompilation : PrefixLimits.compile (sortEq := sortEq) cover = accepted.compiled :=
  Option.some.inj ((PrefixLimits.compiler_exact (sortEq := sortEq) cover).symm.trans accepted.replays)

private theorem sameWritten : (PrefixLimits.stage (sortEq := sortEq) cover).written = accepted.written := by
  let read (candidate : AdaptiveSequential.Compiled actualChain (namesOf accepted) sortEq accepted.body) :=
    ({ accepted with compiled := candidate }).written
  have keep {first next} (same : first = next) : HEq (read first) (read next) := by
    cases same
    rfl
  exact eq_of_heq (keep joinedCompilation)

private def categoryOf {J : SortCategory.{0,0}} {S : DirectedStages.{0}}
    {C : DiagramChain.{0,0,0,0} S J} {sorts : Names Unit J.Obj} {sortEq : DecidableEq J.Obj}
    (_ : AdaptiveSequential.Stage (VarLabel := Unit) (Token := Unit) C sorts sortEq) := J

private abbrev actualSorts := categoryOf accepted

private def intervalDiagram : Diagram.{0,0,0} actualSorts where
  carrier _ := representable 1
  arrow _ := Map.identityMap _
  identity _ := rfl
  compose _ _ _ := rfl

private def meetCube {d : Nat} (first next : (representable 1).At d) : (representable 1).At d :=
  Quot.lift (fun a => Quot.lift (fun b => Quot.mk _ (fun name => .meet (a name) (b name)))
    (fun _ _ same => Quot.sound fun name valuation => by
      change ((a name).erase.eval valuation && _) = ((a name).erase.eval valuation && _)
      rw [same name valuation]) next)
    (fun a b same => by
      induction next using Quot.ind with
      | mk c =>
        apply Quot.sound
        intro name valuation
        change (_ && (c name).erase.eval valuation) = (_ && (c name).erase.eval valuation)
        rw [same name valuation]) first

private theorem meet_natural {d e : Nat} (first next : (representable 1).At d) (sub : CubeSub d e) :
    (representable 1).restrict (meetCube first next) sub =
      meetCube ((representable 1).restrict first sub) ((representable 1).restrict next sub) := by
  induction first using Quot.ind with
  | mk first =>
    induction next using Quot.ind with
    | mk next => rfl

private theorem one_symbol (op : accepted.signature.Operation) : op = symbol := by
  rcases op with ⟨root,alt⟩
  cases root
  cases alt
  rfl

private def firstSlot (op : accepted.signature.Operation) : (accepted.signature.head op).inputs.scope.Variable := by
  cases one_symbol op
  exact .inl (.inr PUnit.unit)

private def nextSlot (op : accepted.signature.Operation) : (accepted.signature.head op).inputs.scope.Variable := by
  cases one_symbol op
  exact .inr PUnit.unit

private def operations : NaturalOperations accepted.signature intervalDiagram where
  degrees op slot := by
    cases one_symbol op
    rcases slot with (impossible | first) | next
    · exact impossible.elim
    · rfl
    · rfl
  apply op := ⟨fun env => meetCube (env (firstSlot op)) (env (nextSlot op)),
    fun env move => meet_natural (env (firstSlot op)) (env (nextSlot op)) move⟩

private theorem empty_checks {X : Diagram.{0,0,0} actualSorts}
    (operations : NaturalOperations accepted.signature X) :
    NaturalChecks (C := actualChain) operations accepted.written := by
  refine ⟨?_, ?_⟩
  · intro op guard
    cases one_symbol op
    rcases guard with (no | ⟨_, notFirst⟩) | ⟨_, notSecond⟩
    · exact no.elim
    · cases notFirst
    · cases notSecond
  · intro i d law
    cases law with
    | index law => exact law.elim
    | endpoint law _ => exact law.elim

private theorem checkedSyntax :
    NaturalChecks (C := actualChain) operations (PrefixLimits.stage (sortEq := sortEq) cover).written :=
  sameWritten.symm ▸ empty_checks operations

/-- The accepted binary source is realized by the actual cubical
interval meet, with the same natural operation on the lifted cubes. -/
noncomputable def checked : CheckedPathRows cover (model cover operations checkedSyntax.checks) :=
  directPathRowsOfNatural cover operations checkedSyntax

private abbrev thinLoop : (representable 1).At 1 := Quot.mk _ (fun _ => .bottom)

private abbrev thickLoop : (representable 1).At 1 :=
  Quot.mk _ (fun _ => .meet (.literal 0 true) (.literal 0 false))

private abbrev oneLine : (representable 1).At 1 := Quot.mk _ (fun _ => .top)

private def recovered (point : (representable 1).At 1) : Bool :=
  Quot.lift (fun sub => (sub 0).erase.eval (fun _ => true))
    (fun _ _ same => same 0 (fun _ => true)) point

private def givenRow (line : (representable 1).At 1) : checked.rows.Row symbol := fun slot => by
  rcases slot with (missing | first) | next
  · exact missing.elim
  · exact line
  · exact oneLine

private theorem recovers_thin : recovered (checked.rows.output (givenRow thinLoop)) = false :=
  rfl

private theorem recovers_thick : recovered (checked.rows.output (givenRow thickLoop)) = true :=
  rfl

/-- The output of a directly generated path row distinguishes two
genuine cubical loops with the same pair of endpoints. -/
theorem parallel_outputs_differ :
    checked.rows.output (givenRow thinLoop) ≠ checked.rows.output (givenRow thickLoop) := by
  intro same
  exact Bool.noConfusion (recovers_thin.symm.trans ((congrArg recovered same).trans recovers_thick))

theorem parallel_outputs_same_endpoint (side : Bool) :
    ((endpointDiagram intervalDiagram side).component ()).apply (checked.rows.output (givenRow thinLoop)) =
      ((endpointDiagram intervalDiagram side).component ()).apply (checked.rows.output (givenRow thickLoop)) := by
  apply Quot.sound
  intro name valuation
  cases side <;> rfl

end AcceptedHigherExample

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalPathOperations
