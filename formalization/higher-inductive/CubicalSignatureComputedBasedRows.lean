import CubicalSignatureAdaptiveSourceSemantics
import CubicalSignatureBasedJReplay
import CubicalSignatureIntrinsicBoundaries

namespace NatCubical.Glue.Sections.SignatureComputedBasedRows

open BoundSides (CubeSub)
open SignatureIdentityCompiler
open ConstructorIdentityIntegration (NamedLine)
open PrincipalMatching PrincipalMatching.DecodedConstructors
open PrincipalMatching.DecodedConstructors.ProfileCompiler
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction
open DeclarativeRaw.Named (Names)
open LedgerIteration ConstructorCharts ScheduledTarget

universe m u

section BasedValues

variable {Γ : Context.{u}} {binder : Binder Γ} (motive : MotiveJudgement binder)
  {carrier : Presheaf.{m}} (read : Map motive.family.family.total carrier)

/-- Evaluate the actual compiled eliminator, with its simultaneous
endpoint and proof substitution, at the supplied parameter. -/
def elimination (arguments : Arguments binder) (expression : Expr (motive.elimination arguments))
    (parameter : Γ.At d) : carrier.At d :=
  read.apply (expression.compile.code.execute.apply parameter)

theorem elimination_exact (arguments : Arguments binder) (expression : Expr (motive.elimination arguments))
    (parameter : Γ.At d) :
    elimination motive read arguments expression parameter = read.apply ((motive.elimination arguments).apply parameter) := by
  unfold elimination
  rw [expression.compile.exactName]

theorem elimination_restrict (arguments : Arguments binder) (expression : Expr (motive.elimination arguments))
    (parameter : Γ.At d) (substitution : CubeSub d e) :
    carrier.restrict (elimination motive read arguments expression parameter) substitution =
      elimination motive read arguments expression (Γ.restrict parameter substitution) := by
  exact (read.natural _ substitution).trans (congrArg read.apply (expression.compile.code.execute.natural _ substitution))

/-- Decoding the compiled computation retains the chosen reversed
filler as a complete cubical line. -/
def computation (expression : Expr motive.computation) (parameter : Γ.At d) : carrier.At (d+1) :=
  read.apply (motive.betaLineValue (expression.compile.code.execute.apply parameter))

theorem computation_exact (expression : Expr motive.computation) (parameter : Γ.At d) :
    computation motive read expression parameter = read.apply (motive.decoded.motive.beta parameter) := by
  unfold computation
  rw [expression.compile.exactName, motive.computation_line]

theorem computation_restrict (expression : Expr motive.computation)
    (parameter : Γ.At d) (substitution : CubeSub d e) :
    carrier.restrict (computation motive read expression parameter) substitution.lift =
      computation motive read expression (Γ.restrict parameter substitution) := by
  rw [computation_exact, computation_exact]
  exact (read.natural (motive.decoded.motive.beta parameter) substitution.lift).trans
    (congrArg read.apply (motive.decoded.motive.beta_natural parameter substitution))

/-- In this orientation the lower endpoint is the computation of
`J` at reflexivity and the upper endpoint is the written method. -/
theorem computation_endpoint (expression : Expr motive.computation) (parameter : Γ.At d) (side : Bool) :
    carrier.restrict (computation motive read expression parameter) (CubeSub.close side) =
      if side then read.apply (motive.method.apply parameter)
      else read.apply ((motive.elimination (Arguments.reflexivity binder)).apply parameter) := by
  rw [computation_exact]
  refine (read.natural (motive.decoded.motive.beta parameter) (CubeSub.close side)).trans ?_
  cases side
  · exact congrArg read.apply (motive.decoded.motive.beta_lower parameter)
  · exact congrArg read.apply (motive.decoded.motive.beta_upper parameter)

def namedComputation (expression : Expr motive.computation) : NamedLine Γ carrier where
  value := computation motive read expression
  natural := computation_restrict motive read expression
  endpoint
    | false => (motive.elimination (Arguments.reflexivity binder)).thenMap read
    | true => motive.method.thenMap read
  end_at parameter side := by cases side <;> exact computation_endpoint motive read expression parameter _

end BasedValues

section Assigned

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} {body : Independent.Body (J := J) table}
  (accepted : AdaptiveSequential.Compiled C sorts sortEq body) {X Y : Diagram.{m,m,m} J}

variable (seed : accepted.Rows X) (op : accepted.headers.signature.Operation) {Parameters : Type m}
  (arguments : Parameters → (accepted.headers.signature.head op).inputs.scope.Env X)
  (value : Parameters → (X.carrier (accepted.headers.signature.head op).sort).At (accepted.headers.signature.head op).cube)

private abbrev Assign (candidate : accepted.headers.signature.Operation) :=
  {_parameter : Parameters // candidate = op}

/-- Add specified outputs at one resolved operation. The existing
rows retain their witnesses, input tuples, and outputs. -/
def adjoin : accepted.Rows X where
  Row candidate := seed.Row candidate ⊕ Assign accepted op (Parameters := Parameters) candidate
  input
    | .inl original, slot => seed.input original slot
    | .inr parameter, slot => by
      obtain ⟨parameter, rfl⟩ := parameter
      exact arguments parameter slot
  output
    | .inl original => seed.output original
    | .inr parameter => by
      obtain ⟨parameter, rfl⟩ := parameter
      exact value parameter

def originalRows :
    DemandInterpretation.Map seed (adjoin accepted seed op arguments value) (RowImage.identity X) where
  row row := .inl row
  input _ _ := rfl
  output _ := rfl

def assignedRow (parameter : Parameters) : (adjoin accepted seed op arguments value).Row op :=
  .inr ⟨parameter, rfl⟩

theorem assigned_input (parameter : Parameters) (slot : (accepted.headers.signature.head op).inputs.scope.Variable) :
    (adjoin accepted seed op arguments value).input (assignedRow accepted seed op arguments value parameter) slot =
      arguments parameter slot := rfl

theorem assigned_output (parameter : Parameters) :
    (adjoin accepted seed op arguments value).output (assignedRow accepted seed op arguments value parameter) =
      value parameter := rfl

/-- Interpreting the enlarged seed consists of the original map and
row witnesses for all specified outputs at their exact input tuples. -/
def interpret (target : accepted.Rows Y) (map : DiagramMap X Y)
    (old : DemandInterpretation.Map seed target map)
    (new : ∀ parameter, {row : target.Row op //
      (∀ slot, target.input row slot = (map.component _).apply (arguments parameter slot)) ∧
      target.output row = (map.component _).apply (value parameter)}) :
    DemandInterpretation.Map (adjoin accepted seed op arguments value) target map where
  row
    | .inl row => old.row row
    | .inr parameter => by
      obtain ⟨parameter, rfl⟩ := parameter
      exact (new parameter).val
  input
    | .inl row, slot => old.input row slot
    | .inr parameter, slot => by
      obtain ⟨parameter, rfl⟩ := parameter
      exact (new parameter).property.1 slot
  output
    | .inl row => old.output row
    | .inr parameter => by
      obtain ⟨parameter, rfl⟩ := parameter
      exact (new parameter).property.2

theorem interpretation_iff (target : accepted.Rows Y) (map : DiagramMap X Y) :
    Nonempty (DemandInterpretation.Map (adjoin accepted seed op arguments value) target map) ↔
      Nonempty (DemandInterpretation.Map seed target map) ∧
        ∀ parameter, ∃ row : target.Row op,
          (∀ slot, target.input row slot = (map.component _).apply (arguments parameter slot)) ∧
          target.output row = (map.component _).apply (value parameter) := by
  constructor
  · rintro ⟨extension⟩
    refine ⟨⟨composeRows (originalRows accepted seed op arguments value) extension⟩, ?_⟩
    intro parameter
    let row := assignedRow accepted seed op arguments value parameter
    exact ⟨extension.row row, extension.input row, extension.output row⟩
  · rintro ⟨⟨old⟩, assigned⟩
    exact ⟨interpret accepted seed op arguments value target map old
      (fun parameter => ⟨Classical.choose (assigned parameter), Classical.choose_spec (assigned parameter)⟩)⟩

/-- A map of assignments gives a strict map of the enlarged seeds,
including the selected input tables and whole output cubes. -/
def adjoinMap {Next : Type m} (targetSeed : accepted.Rows Y)
    (targetInputs : Next → (accepted.headers.signature.head op).inputs.scope.Env Y)
    (targetValue : Next →
      (Y.carrier (accepted.headers.signature.head op).sort).At (accepted.headers.signature.head op).cube)
    (map : DiagramMap X Y) (old : DemandInterpretation.Map seed targetSeed map)
    (parameters : Parameters → Next)
    (input_map : ∀ parameter slot, targetInputs (parameters parameter) slot =
      (map.component _).apply (arguments parameter slot))
    (output_map : ∀ parameter, targetValue (parameters parameter) =
      (map.component _).apply (value parameter)) :
    DemandInterpretation.Map (adjoin accepted seed op arguments value)
      (adjoin accepted targetSeed op targetInputs targetValue) map :=
  interpret accepted seed op arguments value _ map
    (composeRows old (originalRows accepted targetSeed op targetInputs targetValue))
    (fun parameter => ⟨assignedRow accepted targetSeed op targetInputs targetValue (parameters parameter),
      input_map parameter, output_map parameter⟩)

noncomputable def generatedRow (parameter : Parameters) :
    (accepted.freeRows (adjoin accepted seed op arguments value)).Row op :=
  (accepted.unitRows (adjoin accepted seed op arguments value)).row (assignedRow accepted seed op arguments value parameter)

theorem generated_input (parameter : Parameters) (slot : (accepted.headers.signature.head op).inputs.scope.Variable) :
    (accepted.freeRows (adjoin accepted seed op arguments value)).input
        (generatedRow accepted seed op arguments value parameter) slot =
      ((accepted.unit (adjoin accepted seed op arguments value)).component _).apply (arguments parameter slot) :=
  (accepted.unitRows (adjoin accepted seed op arguments value)).input
    (assignedRow accepted seed op arguments value parameter) slot

/-- The relative free model keeps the entire assigned cube under its
seed map, at the actual generated row. -/
theorem generated_output (parameter : Parameters) :
    (accepted.freeRows (adjoin accepted seed op arguments value)).output
        (generatedRow accepted seed op arguments value parameter) =
      ((accepted.unit (adjoin accepted seed op arguments value)).component _).apply (value parameter) :=
  (accepted.unitRows (adjoin accepted seed op arguments value)).output (assignedRow accepted seed op arguments value parameter)

/-- A typed call on an assigned tuple evaluates to the entire
generated cube of that tuple. -/
theorem generated_call (parameter : Parameters) {scope : DemandScope.{m,m,m} J}
    (inputs : scope.Env (accepted.Free (adjoin accepted seed op arguments value)))
    (children : ∀ slot : (accepted.headers.signature.head op).inputs.scope.Variable,
      Signature.Code accepted.headers.signature scope
        ((accepted.headers.signature.head op).inputs.scope.sort slot)
        ((accepted.headers.signature.head op).inputs.scope.cube slot))
    (reads : ∀ slot, DemandTerm.Eval (accepted.freeRows (adjoin accepted seed op arguments value))
      inputs ((children slot).lower C)
        (((accepted.unit (adjoin accepted seed op arguments value)).component _).apply (arguments parameter slot))) :
    DemandTerm.Eval (accepted.freeRows (adjoin accepted seed op arguments value)) inputs
      ((Signature.Code.apply op children).lower C)
      (((accepted.unit (adjoin accepted seed op arguments value)).component _).apply (value parameter)) := by
  let rows := accepted.freeRows (adjoin accepted seed op arguments value)
  let row := generatedRow accepted seed op arguments value parameter
  have readsRow : ∀ slot, DemandTerm.Eval rows inputs ((children slot).lower C) (rows.input row slot) :=
    fun slot => (generated_input accepted seed op arguments value parameter slot).symm ▸ reads slot
  have evaluated := DemandTerm.Eval.call (records := rows) (env := inputs)
    (fun slot => (children slot).lower C) row readsRow
  exact generated_output accepted seed op arguments value parameter ▸ evaluated

/-- The relative free model admits a strict map extending a chosen
carrier map exactly when that map realizes every assigned whole cube. -/
theorem free_factor_iff (target : accepted.Rows Y) (full : accepted.Models target)
    (separated : RowImage.Separated target) (map : DiagramMap X Y) :
    (∃ extension : RowImage.Strict (accepted.freeRows (adjoin accepted seed op arguments value)) target,
      composeMap (accepted.unit (adjoin accepted seed op arguments value)) extension.1 = map) ↔
        Nonempty (DemandInterpretation.Map seed target map) ∧
          ∀ parameter, ∃ row : target.Row op,
            (∀ slot, target.input row slot = (map.component _).apply (arguments parameter slot)) ∧
            target.output row = (map.component _).apply (value parameter) := by
  rw [← interpretation_iff accepted seed op arguments value target map]
  let enlarged := adjoin accepted seed op arguments value
  constructor
  · rintro ⟨extension, factors⟩
    exact ⟨factors ▸ composeRows (accepted.unitRows enlarged) extension.2⟩
  · rintro ⟨seedMap⟩
    obtain ⟨extension, factors, _⟩ := accepted.free_strict_initial enlarged target full separated ⟨map, seedMap⟩
    exact ⟨extension, congrArg Sigma.fst factors⟩

end Assigned

section CheckedOperations

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} {body : Independent.Body (J := J) table}
  (accepted : AdaptiveSequential.Compiled C sorts sortEq body) {X : Diagram.{m,m,m} J}
  (seed : accepted.Rows X) {name : Table.HeadName (RootLabel := Label) (Token := Token)}
  (head : accepted.headers.names.Reference name)
  {Parameters : Type m} (arguments : Parameters → (accepted.headers.signature.head head.val).inputs.scope.Env X)
  {Γ : Context.{u}} {binder : Binder Γ} (motive : MotiveJudgement binder)
  (read : Map motive.family.family.total (X.carrier (accepted.headers.signature.head head.val).sort))
  {d : Nat} (parameter : Parameters → Γ.At d)

/-- Install a checked eliminator at the actual named operation and
all selected typed input tuples. -/
def eliminationSeed (rank : d = (accepted.headers.signature.head head.val).cube)
    (based : Arguments binder) (expression : Expr (motive.elimination based)) : accepted.Rows X :=
  adjoin accepted seed head.val arguments
    (fun point => rank ▸ elimination motive read based expression (parameter point))

noncomputable def eliminationRow (rank : d = (accepted.headers.signature.head head.val).cube)
    (based : Arguments binder) (expression : Expr (motive.elimination based)) (point : Parameters) :
    (accepted.freeRows (eliminationSeed accepted seed head arguments motive read parameter rank based expression)).Row head.val :=
  generatedRow accepted seed head.val arguments
    (fun point => rank ▸ elimination motive read based expression (parameter point)) point

theorem eliminationRow_exact (rank : d = (accepted.headers.signature.head head.val).cube)
    (based : Arguments binder) (expression : Expr (motive.elimination based)) (point : Parameters) :
    let checkedSeed := eliminationSeed accepted seed head arguments motive read parameter rank based expression
    let row := eliminationRow accepted seed head arguments motive read parameter rank based expression point
    let sort := (accepted.headers.signature.head head.val).sort
    (accepted.freeRows checkedSeed).output row = ((accepted.unit checkedSeed).component sort).apply
      (rank ▸ read.apply ((motive.elimination based).apply (parameter point)) :
        (X.carrier sort).At (accepted.headers.signature.head head.val).cube) := by
  let result (point : Parameters) := rank ▸ elimination motive read based expression (parameter point)
  exact (generated_output accepted seed head.val arguments result point).trans (congrArg
    (fun cube => ((accepted.unit (adjoin accepted seed head.val arguments result)).component _).apply (rank ▸ cube))
    (elimination_exact motive read based expression (parameter point)))

variable (rank : d + 1 = (accepted.headers.signature.head head.val).cube)
  (expression : Expr motive.computation)

/-- Install the whole chosen computation cube rather than a row
specified only by its signed endpoints. -/
def computationSeed : accepted.Rows X :=
  adjoin accepted seed head.val arguments
    (fun point => rank ▸ computation motive read expression (parameter point))

noncomputable def computationRow (point : Parameters) :
    (accepted.freeRows (computationSeed accepted seed head arguments motive read parameter rank expression)).Row head.val :=
  generatedRow accepted seed head.val arguments
    (fun point => rank ▸ computation motive read expression (parameter point)) point

theorem computationRow_exact (point : Parameters) :
    let checkedSeed := computationSeed accepted seed head arguments motive read parameter rank expression
    (accepted.freeRows checkedSeed).output (computationRow accepted seed head arguments motive read parameter rank expression point) =
      ((accepted.unit checkedSeed).component (accepted.headers.signature.head head.val).sort).apply
        (rank ▸ read.apply (motive.decoded.motive.beta (parameter point)) :
          (X.carrier (accepted.headers.signature.head head.val).sort).At (accepted.headers.signature.head head.val).cube) := by
  let value (point : Parameters) := rank ▸ computation motive read expression (parameter point)
  have exactCube := generated_output accepted seed head.val arguments value point
  exact exactCube.trans (congrArg
    (fun (cube : (X.carrier (accepted.headers.signature.head head.val).sort).At (d+1)) =>
      ((accepted.unit (adjoin accepted seed head.val arguments value)).component _).apply (rank ▸ cube))
    (computation_exact motive read expression (parameter point)))

private theorem restrict_retag {A : Presheaf.{m}} {old next tail : Nat}
    (rank : old = next) (cube : A.At old) (face : CubeSub old tail) :
    A.restrict (rank ▸ cube) (rank ▸ face) = A.restrict cube face := by
  cases rank
  rfl

theorem computationRow_faces (point : Parameters) (side : Bool) :
    let checkedSeed := computationSeed accepted seed head arguments motive read parameter rank expression
    let row := computationRow accepted seed head arguments motive read parameter rank expression point
    let sort := (accepted.headers.signature.head head.val).sort
    ((accepted.Free checkedSeed).carrier sort).restrict ((accepted.freeRows checkedSeed).output row)
      (rank ▸ (CubeSub.close side : CubeSub (d+1) d) : CubeSub (accepted.headers.signature.head head.val).cube d) =
        ((accepted.unit checkedSeed).component sort).apply
          (if side then read.apply (motive.method.apply (parameter point))
            else read.apply ((motive.elimination (Arguments.reflexivity binder)).apply (parameter point))) := by
  let checkedSeed := computationSeed accepted seed head arguments motive read parameter rank expression
  let sort := (accepted.headers.signature.head head.val).sort
  let unit := (accepted.unit checkedSeed).component sort
  let value (point : Parameters) := rank ▸ computation motive read expression (parameter point)
  let actual := computationRow accepted seed head arguments motive read parameter rank expression point
  let face := (rank ▸ (CubeSub.close side : CubeSub (d+1) d) : CubeSub (accepted.headers.signature.head head.val).cube d)
  show ((accepted.Free checkedSeed).carrier sort).restrict ((accepted.freeRows checkedSeed).output actual) face = _
  have output := generated_output accepted seed head.val arguments value point
  exact (congrArg (fun cube => ((accepted.Free checkedSeed).carrier sort).restrict cube face) output).trans
    ((unit.natural _ face).trans
      (congrArg unit.apply ((restrict_retag rank _ (CubeSub.close side)).trans
        (computation_endpoint motive read expression (parameter point) side))))

/-- The assigned computation row commutes with recomputation in a
pulled-back motive and with arbitrary restrictions of the proof cube. -/
theorem computationRow_reindexed {Δ : Context.{u}} (change : Map Δ Γ) (localParameter : Parameters → Δ.At d)
    (code : Expr motive.code) (method : Expr motive.method) (point : Parameters) (substitution : CubeSub (d+1) e) :
    let actualParameter : Parameters → Γ.At d := fun point => change.apply (localParameter point)
    let expression := Expr.computation motive code method
    let checkedSeed := computationSeed accepted seed head arguments motive read actualParameter rank expression
    let row := computationRow accepted seed head arguments motive read actualParameter rank expression point
    let sort := (accepted.headers.signature.head head.val).sort
    let pulled := motive.decoded.motive.reindex change
    ((accepted.Free checkedSeed).carrier sort).restrict ((accepted.freeRows checkedSeed).output row)
      (rank ▸ substitution : CubeSub (accepted.headers.signature.head head.val).cube e) =
        ((accepted.unit checkedSeed).component sort).apply
          (read.apply ((motive.decoded.motive.reindexMap change).values.value.apply
            (pulled.total.restrict (pulled.beta (localParameter point)) substitution))) := by
  let actualParameter : Parameters → Γ.At d := fun point => change.apply (localParameter point)
  let expression := Expr.computation motive code method
  let checkedSeed := computationSeed accepted seed head arguments motive read actualParameter rank expression
  let sort := (accepted.headers.signature.head head.val).sort
  let unit := (accepted.unit checkedSeed).component sort
  let value (point : Parameters) := rank ▸ computation motive read expression (actualParameter point)
  let row := computationRow accepted seed head arguments motive read actualParameter rank expression point
  let face := (rank ▸ substitution : CubeSub (accepted.headers.signature.head head.val).cube e)
  show ((accepted.Free checkedSeed).carrier sort).restrict ((accepted.freeRows checkedSeed).output row) face = _
  have real := generated_output accepted seed head.val arguments value point
  have lifted := SignatureBasedJReplay.beta_reindexed_mixed motive code method change (localParameter point) substitution
  exact (congrArg (fun cube => ((accepted.Free checkedSeed).carrier sort).restrict cube face) real).trans
    ((unit.natural _ face).trans
      (congrArg unit.apply ((restrict_retag rank _ substitution).trans
        ((read.natural _ substitution).trans (congrArg read.apply lifted.symm)))))

end CheckedOperations

section FromLexicalReading

open SignatureBasedJReplay (CheckedJ CheckedBeta)

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} {body : Independent.Body (J := J) table}
  (accepted : AdaptiveSequential.Compiled C sorts sortEq body) {X Y : Diagram.{m,m,m} J}
  (seed : accepted.Rows X) {name : Table.HeadName (RootLabel := Label) (Token := Token)}
  (head : accepted.headers.names.Reference name)
  {Parameters : Type m} (arguments : Parameters → (accepted.headers.signature.head head.val).inputs.scope.Env X)
  {signature : InterleavedSignature J} {registry : HeadResolution.Registry signature}
  {domains : Signature.Domains signature.lower}
  {records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains records}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget records (domains.templates C)}
  {Value : Context.{u} → Type (u+2)} {supplier : SignatureCompleteTerms.Supplier registry environment Value}
  {adapter : SignatureCompleteTerms.Adapter Value} {Γ : Context.{u}} {locals : List (Value Γ)}
  {start bodyTerm method endpoint proof : SignatureCompleteTerms.Raw registry} {output : Value Γ}
  {d : Nat} (parameter : Parameters → Γ.At d)

/-- The actual lexical reading determines the motive, method, and
simultaneously checked arguments used for the assigned row. -/
def checkedEliminationSeed
    (source : CheckedJ registry environment external full supplier adapter locals start bodyTerm method endpoint proof output)
    (read : Map source.inputs.motiveJudgement.family.family.total
      (X.carrier (accepted.headers.signature.head head.val).sort))
    (rank : d = (accepted.headers.signature.head head.val).cube) : accepted.Rows X :=
  eliminationSeed accepted seed head arguments source.inputs.motiveJudgement read parameter rank
    source.kernel.arguments source.kernel.expression

/-- The actual lexical computation reading selects the complete
computed cube assigned to the named operation. -/
def checkedComputationSeed
    (source : CheckedBeta registry environment external full supplier adapter locals start bodyTerm method output)
    (read : Map source.inputs.motiveJudgement.family.family.total
      (X.carrier (accepted.headers.signature.head head.val).sort))
    (rank : d + 1 = (accepted.headers.signature.head head.val).cube) : accepted.Rows X :=
  let inputs := source.inputs
  computationSeed accepted seed head arguments inputs.motiveJudgement read parameter rank
    (.computation inputs.motiveJudgement inputs.bodyExpr inputs.methodExpr)

theorem checked_computation_row
    (source : CheckedBeta registry environment external full supplier adapter locals start bodyTerm method output)
    (read : Map source.inputs.motiveJudgement.family.family.total
      (X.carrier (accepted.headers.signature.head head.val).sort))
    (rank : d + 1 = (accepted.headers.signature.head head.val).cube) (point : Parameters) :
    let checkedSeed := checkedComputationSeed accepted seed head arguments parameter source read rank
    let rows := accepted.freeRows checkedSeed
    let sort := (accepted.headers.signature.head head.val).sort
    ∃ row : rows.Row head.val,
      (∀ slot, rows.input row slot = ((accepted.unit checkedSeed).component _).apply (arguments point slot)) ∧
      rows.output row = ((accepted.unit checkedSeed).component sort).apply
        (rank ▸ read.apply (source.inputs.motiveJudgement.decoded.motive.beta (parameter point)) :
          (X.carrier sort).At (accepted.headers.signature.head head.val).cube) := by
  let inputs := source.inputs
  let expression := Expr.computation inputs.motiveJudgement inputs.bodyExpr inputs.methodExpr
  let value (point : Parameters) := rank ▸ computation inputs.motiveJudgement read expression (parameter point)
  exact ⟨computationRow accepted seed head arguments inputs.motiveJudgement read parameter rank expression point,
    generated_input accepted seed head.val arguments value point,
    computationRow_exact accepted seed head arguments inputs.motiveJudgement read parameter rank expression point⟩

end FromLexicalReading

section SymbolicCalls

open SignatureIntrinsicBoundaries (Symbolic)
open SignatureLexicalBoundaryLowering (HeadNames)
open SignatureNestedInfinitary (Resolved)
open InfinitaryOperands (Slot)

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} {body : Independent.Body (J := J) table}
  (accepted : AdaptiveSequential.Compiled C sorts sortEq body) {X : Diagram.{m,m,m} J} (seed : accepted.Rows X)
  {registry : HeadResolution.Registry accepted.headers.interleaved}
  (heads : HeadNames accepted.headers registry) {headToken externalTokens}
  (selected : Resolved registry headToken externalTokens)
  {Parameters : Type m}
  (arguments : Parameters → (accepted.headers.signature.head selected.val).inputs.scope.Env X)
  (value : Parameters → (X.carrier (accepted.headers.signature.head selected.val).sort).At
    (accepted.headers.signature.head selected.val).cube)
  {scope : DemandScope.{m,m,m} J} {variables : Names VarLabel scope.Variable}
  (children : ∀ slot : Slot selected.val,
    Symbolic accepted.headers variables ((accepted.headers.signature.head selected.val).inputs.scope.sort slot)
      ((accepted.headers.signature.head selected.val).inputs.scope.cube slot))

set_option hygiene false in
local notation "Enlarged" => adjoin accepted seed selected.val arguments value

/-- The constructor-body reader reuses the actual resolved operation
and all its scoped operands. Its output is the specified whole cube
when interpreted in the relative free model. -/
theorem generated_symbolic_call (point : Parameters) (inputs : scope.Env (accepted.Free Enlarged))
    (reads : ∀ slot, DemandTerm.Eval (accepted.freeRows Enlarged) inputs ((children slot).code.lower C)
      (((accepted.unit Enlarged).component _).apply (arguments point slot))) :
    DemandTerm.Eval (accepted.freeRows Enlarged) inputs
      ((Symbolic.call heads selected children).code.lower C)
      (((accepted.unit Enlarged).component _).apply (value point)) :=
  generated_call accepted seed selected.val arguments value point inputs (fun slot => (children slot).code) reads

end SymbolicCalls

end NatCubical.Glue.Sections.SignatureComputedBasedRows
