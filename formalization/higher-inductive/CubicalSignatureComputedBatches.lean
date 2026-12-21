import CubicalSignatureComputedBasedRows

namespace NatCubical.Glue.Sections.SignatureComputedBatches

open PrincipalMatching PrincipalMatching.DecodedConstructors
open PrincipalMatching.DecodedConstructors.ProfileCompiler
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction
open DeclarativeRaw.Named (Names)
open LedgerIteration ConstructorCharts ScheduledTarget

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} {body : Independent.Body (J := J) table}
  (accepted : AdaptiveSequential.Compiled C sorts sortEq body) (X : Diagram.{m,m,m} J)

/-- A small family of computation sites can assign different typed
tuples and cubes at each of the actual checked operations. -/
structure Batch where
  Site : Type m
  Parameter : Site → Type m
  operation : Site → accepted.headers.signature.Operation
  inputs : ∀ site, Parameter site → (accepted.headers.signature.head (operation site)).inputs.scope.Env X
  value : ∀ site, Parameter site →
    (X.carrier (accepted.headers.signature.head (operation site)).sort).At
      (accepted.headers.signature.head (operation site)).cube

namespace Batch

variable {accepted X} (batch : Batch accepted X) (seed : accepted.Rows X)
  {Y : Diagram.{m,m,m} J}

private abbrev Assigned (operation : accepted.headers.signature.Operation) :=
  (site : batch.Site) × { _point : batch.Parameter site // operation = batch.operation site }

/-- Existing witnesses are embedded in the enlarged seed. Each added
witness retains its site, parameters and actual operation address. -/
def adjoin : accepted.Rows X where
  Row operation := seed.Row operation ⊕ batch.Assigned operation
  input
    | .inl old, slot => seed.input old slot
    | .inr ⟨site, point, same⟩, slot => by
      cases same
      exact batch.inputs site point slot
  output
    | .inl old => seed.output old
    | .inr ⟨site, point, same⟩ => by
      cases same
      exact batch.value site point

def original : DemandInterpretation.Map seed (batch.adjoin seed) (RowImage.identity X) where
  row previous := .inl previous
  input _ _ := rfl
  output _ := rfl

def assigned (site : batch.Site) (point : batch.Parameter site) :
    (batch.adjoin seed).Row (batch.operation site) :=
  .inr ⟨site, point, rfl⟩

theorem assigned_inputs (site : batch.Site) (point : batch.Parameter site)
    (slot : (accepted.headers.signature.head (batch.operation site)).inputs.scope.Variable) :
    (batch.adjoin seed).input (batch.assigned seed site point) slot = batch.inputs site point slot := rfl

theorem assigned_value (site : batch.Site) (point : batch.Parameter site) :
    (batch.adjoin seed).output (batch.assigned seed site point) = batch.value site point := rfl

variable (target : accepted.Rows Y) (map : DiagramMap X Y)

def Realizes (site : batch.Site) (point : batch.Parameter site) (row : target.Row (batch.operation site)) : Prop :=
  (∀ slot, target.input row slot = (map.component _).apply (batch.inputs site point slot)) ∧
    target.output row = (map.component _).apply (batch.value site point)

def interpret (old : DemandInterpretation.Map seed target map)
    (assignments : ∀ site point, {row : target.Row (batch.operation site) // batch.Realizes target map site point row}) :
    DemandInterpretation.Map (batch.adjoin seed) target map where
  row
    | .inl previous => old.row previous
    | .inr ⟨site, point, same⟩ => by
      cases same
      exact (assignments site point).val
  input
    | .inl previous, slot => old.input previous slot
    | .inr ⟨site, point, same⟩, slot => by
      cases same
      exact (assignments site point).property.1 slot
  output
    | .inl previous => old.output previous
    | .inr ⟨site, point, same⟩ => by
      cases same
      exact (assignments site point).property.2

theorem interpretation_iff :
    Nonempty (DemandInterpretation.Map (batch.adjoin seed) target map) ↔
      Nonempty (DemandInterpretation.Map seed target map) ∧
      ∀ site point, ∃ row, batch.Realizes target map site point row := by
  constructor
  · rintro ⟨extension⟩
    refine ⟨⟨composeRows (batch.original seed) extension⟩, ?_⟩
    intro site point
    exact ⟨extension.row (batch.assigned seed site point), extension.input (batch.assigned seed site point),
      extension.output (batch.assigned seed site point)⟩
  · rintro ⟨⟨old⟩, assignments⟩
    exact ⟨batch.interpret seed target map old fun site point =>
      ⟨Classical.choose (assignments site point), Classical.choose_spec (assignments site point)⟩⟩

/-- The universal property of the actual relative free model includes
all assigned cubes at their exact typed input tuples. -/
theorem free_factor_iff (full : accepted.Models target) (separated : RowImage.Separated target) :
    (∃ extension : RowImage.Strict (accepted.freeRows (batch.adjoin seed)) target,
      composeMap (accepted.unit (batch.adjoin seed)) extension.1 = map) ↔
        Nonempty (DemandInterpretation.Map seed target map) ∧
          ∀ site point, ∃ row, batch.Realizes target map site point row := by
  rw [← batch.interpretation_iff seed target map]
  constructor
  · rintro ⟨extension, factors⟩
    exact ⟨factors ▸ composeRows (accepted.unitRows (batch.adjoin seed)) extension.2⟩
  · rintro ⟨seedMap⟩
    obtain ⟨extension, factors, _⟩ :=
      accepted.free_strict_initial (batch.adjoin seed) target full separated ⟨map, seedMap⟩
    exact ⟨extension, congrArg Sigma.fst factors⟩

noncomputable def generatedRow (site : batch.Site) (point : batch.Parameter site) :
    (accepted.freeRows (batch.adjoin seed)).Row (batch.operation site) :=
  (accepted.unitRows (batch.adjoin seed)).row (batch.assigned seed site point)

theorem generated_exact (site : batch.Site) (point : batch.Parameter site) :
    batch.Realizes (accepted.freeRows (batch.adjoin seed)) (accepted.unit (batch.adjoin seed))
      site point (batch.generatedRow seed site point) :=
  ⟨(accepted.unitRows (batch.adjoin seed)).input (batch.assigned seed site point),
    (accepted.unitRows (batch.adjoin seed)).output (batch.assigned seed site point)⟩

open SignatureIntrinsicBoundaries (Symbolic)
open SignatureLexicalBoundaryLowering (callArguments call_argument)

variable {scope : DemandScope.{m,m,m} J} {variables : Names VarLabel scope.Variable}
  {name : Table.HeadName (RootLabel := Label) (Token := Token)}
  (ref : accepted.headers.names.Reference name)
  (children : ∀ slot : (accepted.headers.signature.head ref.val).inputs.scope.Variable,
    Symbolic accepted.headers variables ((accepted.headers.signature.head ref.val).inputs.scope.sort slot)
      ((accepted.headers.signature.head ref.val).inputs.scope.cube slot))

/-- Calls of generated operations use their exact written name and
the actual scope of that operation, including arbitrary small arities. -/
noncomputable def symbolicCall :
    Symbolic accepted.headers variables (accepted.headers.signature.head ref.val).sort
      (accepted.headers.signature.head ref.val).cube where
  term := .call name (callArguments accepted.headers ref fun slot => (children slot).term)
  code := .apply ref.val fun slot => (children slot).code
  read := .call ref fun slot => by
    change DeclarativeRaw.Named.Reads variables
      ((callArguments accepted.headers ref (fun slot => (children slot).term) _ _).lower accepted.headers)
      (children slot).code
    rw [call_argument]
    exact (children slot).read

/-- The call of an actual generated operation computes the full
assigned cube in the free model at the selected runtime tuple. -/
theorem generated_call (site : batch.Site) (assigned : batch.operation site = ref.val)
    (point : batch.Parameter site) (valuation : scope.Env (accepted.Free (batch.adjoin seed)))
    (reads : ∀ slot, DemandTerm.Eval (accepted.freeRows (batch.adjoin seed)) valuation ((children slot).code.lower C)
      (((accepted.unit (batch.adjoin seed)).component _).apply
        ((assigned ▸ batch.inputs site point : (accepted.headers.signature.head ref.val).inputs.scope.Env X) slot))) :
    DemandTerm.Eval (accepted.freeRows (batch.adjoin seed)) valuation
      ((symbolicCall ref children).code.lower C)
      (((accepted.unit (batch.adjoin seed)).component (accepted.headers.signature.head ref.val).sort).apply
        (assigned ▸ batch.value site point :
          (X.carrier (accepted.headers.signature.head ref.val).sort).At (accepted.headers.signature.head ref.val).cube)) := by
  let original := batch.generatedRow seed site point
  let model := accepted.freeRows (batch.adjoin seed)
  let row : model.Row ref.val := assigned ▸ original
  let unit := accepted.unit (batch.adjoin seed)
  have move : ∀ {origin dest : accepted.headers.signature.Operation} (eq : origin = dest) (old : model.Row origin)
      (input : (accepted.headers.signature.head origin).inputs.scope.Env X)
      (value : (X.carrier (accepted.headers.signature.head origin).sort).At (accepted.headers.signature.head origin).cube),
      (∀ slot, model.input old slot = (unit.component _).apply (input slot)) →
      model.output old = (unit.component _).apply value →
      (∀ slot, model.input (eq ▸ old : model.Row dest) slot =
        (unit.component _).apply ((eq ▸ input : (accepted.headers.signature.head dest).inputs.scope.Env X) slot)) ∧
      model.output (eq ▸ old : model.Row dest) =
        (unit.component (accepted.headers.signature.head dest).sort).apply
          (eq ▸ value : (X.carrier (accepted.headers.signature.head dest).sort).At (accepted.headers.signature.head dest).cube) := by
    intro _ _ eq old input value inputs output
    cases eq
    exact ⟨inputs, output⟩
  have exactRow := batch.generated_exact seed site point
  have atRow := move assigned original (batch.inputs site point) (batch.value site point) exactRow.1 exactRow.2
  exact atRow.2 ▸ DemandTerm.Eval.call (records := model) (env := valuation)
    (fun slot => (children slot).code.lower C) row (fun slot => (atRow.1 slot).symm ▸ reads slot)

end Batch

end NatCubical.Glue.Sections.SignatureComputedBatches
