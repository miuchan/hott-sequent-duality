import CubicalSignatureDynamicComputationSource
import CubicalSignatureDynamicComputationReadings
import CubicalSignatureGeneratedComputationExample
import CubicalSignatureWrittenHITExample
import CubicalSignatureAppendedComputationGuards

namespace NatCubical.Glue.Sections.SignatureDynamicComputationExample

open PrincipalMatching PrincipalMatching.DecodedConstructors
open ProfileCompiler ProfileCompiler.Independent
open AppendConstruction.AdaptiveSequential
open AppendConstruction (newTyped newDomain NewRead)
open SignatureGeneratedComputations
open SignatureGeneratedComputationGuards (Pairing NamesAtBeta)
open SignatureIntrinsicBoundaries (Symbolic)
open SignatureIdentityCompiler SignatureLexicalTypeClosure
open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names Telescope)
open BoundSides (CubeSub)
open LedgerIteration

private abbrev sorts := UnboundedProfile.sorts
private abbrev chain := UnboundedProfile.chain
private abbrev Address := OrdinalRawCompiler.Position.{0} 2
private abbrev lowerAddress : Address := ULift.up 0
private abbrev betaAddress : Address := ULift.up 1

private def stageOf {sorts : Names Unit UnboundedProfile.sorts.Obj}
    {sortEq : DecidableEq UnboundedProfile.sorts.Obj}
    {Root Label : Type} {table : Table Unit Unit Unit Root Label}
    {body : Independent.Body table} (accepted : Compiled chain sorts sortEq body) :
    Stage (VarLabel := Unit) (Token := Unit) chain sorts sortEq :=
  ⟨Root, Label, table, body, accepted⟩

private abbrev before := stageOf SignatureWrittenHITExample.accepted

private abbrev namesOf {sorts : Names Unit UnboundedProfile.sorts.Obj} {sortEq : DecidableEq UnboundedProfile.sorts.Obj}
    (_ : Stage (VarLabel := Unit) (Token := Unit) chain sorts sortEq) := sorts

private abbrev decisionOf {sorts : Names Unit UnboundedProfile.sorts.Obj} {sortEq : DecidableEq UnboundedProfile.sorts.Obj}
    (_ : Stage (VarLabel := Unit) (Token := Unit) chain sorts sortEq) := sortEq

private abbrev sorts' := namesOf before
private abbrev sortEq := decisionOf before

private def diagramOf {sorts : Names Unit UnboundedProfile.sorts.Obj}
    {sortEq : DecidableEq UnboundedProfile.sorts.Obj} {Root Label : Type}
    {table : Table Unit Unit Unit Root Label} {body : Independent.Body table}
    {accepted : Compiled chain sorts sortEq body} {X : Diagram UnboundedProfile.sorts}
    (_ : accepted.Rows X) := X

private abbrev initial := diagramOf SignatureWrittenHITExample.seed
private noncomputable abbrev intermediate := before.compiled.Free SignatureWrittenHITExample.seed
private noncomputable abbrev intermediateRows := before.compiled.freeRows SignatureWrittenHITExample.seed

private noncomputable def earlierPointRow : intermediateRows.Row SignatureWrittenHITExample.baseOp :=
  Classical.choice SignatureWrittenHITExample.base_row_exists

noncomputable def chosenPoint : (intermediate.carrier ()).At 0 :=
  intermediateRows.output earlierPointRow

theorem no_initial_point : ¬ Nonempty ((initial.carrier ()).At 0) := fun ⟨point⟩ => point.elim

theorem no_initial_row : ¬ Nonempty (SignatureWrittenHITExample.seed.Row SignatureWrittenHITExample.baseOp) :=
  fun ⟨row⟩ => row.elim

theorem chosen_point_is_new :
    ¬ ∃ value : (initial.carrier ()).At 0,
      ((before.compiled.unit SignatureWrittenHITExample.seed).component ()).apply value = chosenPoint := by
  rintro ⟨impossible, _⟩
  exact no_initial_point ⟨impossible⟩

noncomputable def current : SignatureDynamicComputationSource.State chain sorts' sortEq Unit Unit :=
  ⟨before, intermediate, intermediateRows⟩

private def constantFromPoint {X : Presheaf.{0}} (point : X.At 0) (Γ : Context.{0}) : Map Γ X where
  apply _ := X.restrict point Fin.elim0
  natural _ sub := (X.compose point Fin.elim0 sub).trans
    (congrArg (X.restrict point) (funext fun coordinate => coordinate.elim0))

private theorem constant_at_closed {X : Presheaf.{0}} (point : X.At 0) (Γ : Context.{0}) (argument : Γ.At 0) :
    (constantFromPoint point Γ).apply argument = point := by
  change X.restrict point Fin.elim0 = point
  exact (congrArg (X.restrict point) (funext fun coordinate => coordinate.elim0)).trans (X.identity point)


private def emptyNames : Names Unit (PEmpty : Type) where
  lookup _ := none
  denotes _ _ := False
  exact _ _ := by simp

private def memberNames : Names Unit ((PEmpty : Type) ⊕ PUnit) where
  lookup _ := some (Sum.inr PUnit.unit)
  denotes _ _ := True
  exact _ slot := by cases slot with | inl void => exact void.elim | inr one => cases one; simp

private def unary : Parameters (VarLabel := Unit) sorts' (Prefix.empty sorts) :=
  .extend emptyNames (fun _ : PUnit => .literal () 0) (fun _ => ((), 0)) (fun _ => .literal rfl) (.stop memberNames)

private noncomputable abbrev oldSites := SignatureGeneratedComputationExample.sites
private noncomputable abbrev oldRuntime := SignatureGeneratedComputationExample.runtime

private noncomputable def sites (position : Address) := { oldSites position with parameters := unary }

private noncomputable def pointAtSort (i : sorts.Obj) : (intermediate.carrier i).At 0 := by
  cases i
  exact chosenPoint

private noncomputable def moveRuntime {J : SortCategory.{0,0}} {signature : InterleavedSignature J}
    {registry : HeadResolution.Registry signature} {sorts : Names Unit J.Obj}
    {sites : Address → Site.{0,0} (VarLabel := Unit) sorts registry}
    {S : DirectedStages.{0}} {C : DiagramChain.{0,0,0,0} S J}
    {domains : Signature.Domains signature.lower} {Y : Diagram J}
    {records : DemandInterpretation (signature.lower.profile C) Y}
    {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{0,0} domains records}
    {external : SignatureExternalProducts.Host.{0}} {full : FullTarget records (domains.templates C)}
    {supplier : SignatureCompleteTerms.Supplier registry environment Value}
    {adapter : SignatureCompleteTerms.Adapter Value} {X Z : Diagram J}
    (old : Runtime sites environment external full supplier adapter X)
    (parameters : Parameters (VarLabel := Unit) sorts (Prefix.empty J))
    (samples : ∀ position, old.Parameter position → parameters.inputs.scope.Env Z)
    (point : ∀ i, (Z.carrier i).At 0) :
    Runtime (fun position => { sites position with parameters := parameters }) environment external full supplier adapter Z where
  locals := old.locals
  Parameter := old.Parameter
  point := old.point
  inputs := samples
  interpretation position reading :=
    constantFromPoint (point (sites position).resultSort) reading.target

noncomputable def runtime := moveRuntime oldRuntime unary
  (fun _ _ slot => match slot with | .inl void => void.elim | .inr _ => chosenPoint) pointAtSort

private theorem runtime_reads : runtime.check.isSome := by
  have old := (oldRuntime.compile_iff _ _).mp (Option.isSome_of_eq_some SignatureGeneratedComputationExample.compiles)
  apply runtime.check_iff.mpr
  exact old.2

private noncomputable def readings := runtime.check.get runtime_reads

private noncomputable def pair : Pairing sites :=
  ⟨betaAddress, lowerAddress, .localVar 0, .localVar 2, .localVar 1, rfl, rfl⟩

private noncomputable def naming : NamesAtBeta (Token := Unit) sites pair where
  names := memberNames
  token
    | .inl void => void.elim
    | .inr _ => ⟨(), True.intro⟩


private noncomputable abbrev fresh := Allocated.table (Token := Unit) sites
private noncomputable abbrev joined := Table.append before.table fresh
private noncomputable abbrev freshHeads := Allocated.checked (Token := Unit) sites
private noncomputable abbrev headings := Allocated.appendedHeader sites before.compiled.headers
private noncomputable abbrev betaOp := Allocated.appendedOp (Token := Unit) sites before.compiled.headers betaAddress

private noncomputable abbrev betaSlot : (headings.signature.head betaOp).inputs.scope.Variable :=
  Sum.inr PUnit.unit

private noncomputable def upper :
    Symbolic headings (SignatureAppendedComputationGuards.variables before sites pair naming) () 0 :=
  let named := SignatureAppendedComputationGuards.variableNamed before sites pair naming betaSlot
  Symbolic.ofVariable named.val betaSlot named.property

private noncomputable def pairs (_ : PUnit) := pair
private noncomputable def names (_ : PUnit) := naming
private noncomputable def methods (_ : PUnit) := upper
private noncomputable def domains (op : fresh.RawOperation) : Domains (J := sorts) joined (fresh.rawLayout op) :=
  .extend .empty emptyNames (fun _ => none)

private noncomputable abbrev added :=
  SignatureAppendedComputationGuards.additions before sites pairs names methods domains

private noncomputable def request :=
  SignatureAppendedComputationGuards.request before sites pairs names methods domains

private noncomputable def plainContext (op : headings.signature.Operation) :
    Signature.Context headings.signature (headings.signature.head op).inputs := by
  rcases op with ⟨old | new, choice⟩
  · exact .empty
  · exact .extend .empty (fun _ => none)

private noncomputable def freshFit (op : freshHeads.signature.Operation) :
    Layout.Fits sorts (fresh.rawLayout (freshHeads.rawOperation op))
      (headings.signature.head (newTyped before.compiled.headers freshHeads op)).inputs :=
  .extend .empty

private noncomputable def freshNamed (op : freshHeads.signature.Operation) :
    Telescope Unit headings.names (headings.signature.head (newTyped before.compiled.headers freshHeads op)).inputs :=
  .extend .empty ((Layout.Fits.empty (J := sorts)).bindings emptyNames) (fun _ => none)

private theorem freshLowered (op : freshHeads.signature.Operation) :
    Domains.lower headings sortEq Assembly.classical ((headings).inputFit (newTyped before.compiled.headers freshHeads op))
      (newDomain before.compiled.headers freshHeads added op) = some (freshNamed op) := by
  have same : headings.inputFit (newTyped before.compiled.headers freshHeads op) = freshFit op :=
    Subsingleton.elim _ _
  rw [same]
  change (DeclarativeRaw.Named.Assembly.collect Assembly.classical
    (fun _ : PUnit => some (none : Option (DeclarativeRaw.Named.IndexDecl Unit headings.names .empty () 0)))).bind _ = _
  rw (config := { transparency := .default })
    [DeclarativeRaw.Named.Assembly.collect_of_exact _ Assembly.classical_complete (fun _ => none) (fun _ => rfl)]
  rfl

private noncomputable def domainRead (op : freshHeads.signature.Operation) :
    NewRead.DomainResult before.compiled.headers freshHeads added sortEq Assembly.classical op :=
  ⟨freshNamed op, freshLowered op, ⟨plainContext _, .extend .empty (fun _ => .absent)⟩⟩

private noncomputable abbrev rawRead :=
  SignatureAppendedComputationGuards.read before sites pairs names methods domains domainRead

private noncomputable abbrev whole := scopedAppend before freshHeads added rawRead

private theorem prefixes (op : freshHeads.signature.Operation) :
    AdaptiveGuards.PrefixReads (C := chain) whole.scope.domains (domainRead op).checked.context := by
  refine ⟨True.intro, ?_⟩
  rintro ⟨_, impossible⟩
  cases impossible

private theorem copied (position : PUnit) :
    SignatureAppendedComputationGuards.Copied before sites pairs names methods domains domainRead position := rfl


private theorem upper_licensed (position : PUnit) :
    (methods position).code.Licensed whole.scope.domains chain
      (AdaptiveGuards.Writer (whole.scope.domains.context (Allocated.appendedOp sites before.compiled.headers (pairs position).beta))) :=
  Signature.Code.Licensed.var (scope := (headings.signature.head betaOp).inputs.scope) betaSlot

private noncomputable def evidence :=
  SignatureAppendedComputationGuards.accepted before sites pairs names methods domains domainRead prefixes copied upper_licensed

noncomputable def written := SignatureSequentialComputationSource.Request.ofRuntime runtime added

noncomputable def accepted : written.Accepted := ⟨evidence, readings⟩

noncomputable def program : SignatureDynamicComputationSource.Program current :=
  .extend written (fun _ => .stop)

noncomputable def execution : SignatureDynamicComputationSource.Checked program :=
  ⟨current.advance accepted, .extend accepted .stop⟩

theorem compiles : program.compile = some execution :=
  SignatureDynamicComputationSource.Program.compile_replay execution

theorem appended_exact :
    check written.adaptive.written chain sorts' sortEq = some (current.advance accepted).stage.compiled :=
  accepted.guarded_replay


private noncomputable abbrev terminal := execution.terminal
private noncomputable abbrev unitMap := (current.unit accepted).component ()
private noncomputable abbrev newRow := current.generatedRow accepted betaAddress ()

private noncomputable abbrev oldPointOp : terminal.stage.signature.Operation :=
  accepted.inheritedOperation SignatureWrittenHITExample.baseOp

private noncomputable def copiedPointRow : terminal.rows.Row oldPointOp :=
  (current.oldRows accepted).row (op := SignatureWrittenHITExample.baseOp) earlierPointRow

theorem copied_point_exact :
    terminal.rows.output copiedPointRow = unitMap.apply chosenPoint :=
  (current.oldRows accepted).output (op := SignatureWrittenHITExample.baseOp) earlierPointRow

/-- The fresh computation row takes its argument from the actual earlier
    row, whose point did not exist in the original seed. -/
theorem dynamic_input :
    terminal.rows.input newRow betaSlot = terminal.rows.output copiedPointRow := by
  exact ((current.generated_exact accepted betaAddress ()).1 betaSlot).trans copied_point_exact.symm

private theorem allocated_value :
    accepted.batch.value betaAddress () =
      (intermediate.carrier ()).restrict chosenPoint (CubeSub.weaken : CubeSub 0 1) := by
  change (readings betaAddress).evaluate
    (runtime.interpretation betaAddress (readings betaAddress)) (runtime.point betaAddress ()) = _
  generalize found : readings betaAddress = checked
  change Reading _ _ _ _ _ _ (.jBeta (.localVar 0) (.localVar 2) (.localVar 1)) at checked
  cases checked with
  | computation _ =>
    change (intermediate.carrier ()).restrict chosenPoint Fin.elim0 =
      (intermediate.carrier ()).restrict chosenPoint CubeSub.weaken
    exact congrArg ((intermediate.carrier ()).restrict chosenPoint) (funext fun coordinate => coordinate.elim0)

theorem computed_output :
    terminal.rows.output newRow =
      (terminal.carrier.carrier ()).restrict (terminal.rows.output copiedPointRow) CubeSub.weaken := by
  have actual := (current.generated_exact accepted betaAddress ()).2
  exact actual.trans ((congrArg unitMap.apply allocated_value).trans
    ((unitMap.natural chosenPoint CubeSub.weaken).symm.trans
      (congrArg (fun value => (terminal.carrier.carrier ()).restrict value CubeSub.weaken) copied_point_exact.symm)))

theorem computed_faces (side : Bool) :
    (terminal.carrier.carrier ()).restrict (terminal.rows.output newRow) (CubeSub.close side) =
      terminal.rows.output copiedPointRow :=
  (congrArg (fun line => (terminal.carrier.carrier ()).restrict line (CubeSub.close side)) computed_output).trans
    (restrict_weaken_close _ _ side)

theorem actual_terminal_model : terminal.stage.Full terminal.rows := current.advance_full accepted

private noncomputable def cell : terminal.stage.compiled.scope.direct.Cell :=
  SignatureAppendedComputationGuards.freshName before sites pairs names methods domains domainRead PUnit.unit

private theorem subject_exact : terminal.stage.written.cell cell = betaOp :=
  SignatureAppendedComputationGuards.fresh_subject before sites pairs names methods domains domainRead PUnit.unit

theorem actual_signed_evaluates (side : Bool) :
    let path := terminal.stage.written.identity cell
    let row : terminal.rows.Row (terminal.stage.written.cell cell) := subject_exact.symm ▸ newRow
    DemandTerm.Eval terminal.rows (fun slot => terminal.rows.input row slot) ((path.endpoint side).lower chain)
      (((terminal.carrier.carrier _)).restrict (terminal.rows.output row) (path.face side)) :=
  (terminal.stage.compiled.original_endpoint terminal.rows actual_terminal_model cell side
    (subject_exact.symm ▸ newRow)).2


private theorem companion_value : accepted.batch.value lowerAddress () = chosenPoint := by
  change (readings lowerAddress).evaluate
    (runtime.interpretation lowerAddress (readings lowerAddress)) (runtime.point lowerAddress ()) = _
  generalize found : readings lowerAddress = checked
  change Reading _ _ _ _ _ _ (.j (.localVar 0) (.localVar 2) (.localVar 1) (.localVar 0)
    (.refl (.localVar 0))) at checked
  cases checked with
  | elimination selection => exact constant_at_closed chosenPoint _ _

theorem computed_companion :
    terminal.rows.output (current.generatedRow accepted lowerAddress ()) =
      terminal.rows.output copiedPointRow :=
  ((current.generated_exact accepted lowerAddress ()).2).trans
    ((congrArg unitMap.apply companion_value).trans copied_point_exact.symm)

open SignatureDynamicComputationReadings (TermFamily)
open SignatureLexicalBoundaryLowering (HeadNames)
open SignatureNestedInfinitary (Resolved)

private def printPrior (name : Nat) : before.Label := ULift.up name

private def printToken (_ : Nat) : Unit := ()

private def priorRegistry := before.compiled.headers.numericRegistry printPrior printToken

private def originalBase : Resolved priorRegistry 0 [] :=
  ⟨SignatureWrittenHITExample.baseOp, ⟨rfl, rfl⟩⟩

private abbrev sourceScope : DemandScope sorts := (Arity.empty (J := sorts)).scope

private noncomputable def originalSymbol : Symbolic before.compiled.headers (scope := sourceScope) emptyNames () 0 :=
  Symbolic.call (HeadNames.numeric before.compiled.headers printPrior printToken) originalBase (fun slot => slot.elim)

private noncomputable def terms : TermFamily accepted.step where
  Site := PUnit
  Parameter _ := PUnit
  operation _ := betaOp
  fresh _ := ⟨betaAddress, rfl⟩
  scope _ _ := sourceScope
  names _ _ := emptyNames
  argument _ _ slot := by
    rcases slot with absent | chosen
    · exact absent.elim
    · exact originalSymbol
  output _ _ := originalSymbol.refl

private def valuation : terms.Valuation intermediate := fun _ _ slot => slot.elim

private theorem source_eval :
    DemandTerm.Eval intermediateRows (valuation PUnit.unit PUnit.unit) (originalSymbol.code.lower chain) chosenPoint :=
  DemandTerm.Eval.call (records := intermediateRows) (op := SignatureWrittenHITExample.baseOp) _
    earlierPointRow (fun slot => slot.elim)

private noncomputable def sourceReadings : terms.Readings intermediateRows valuation where
  inputs _ _ slot := match slot with | .inl void => void.elim | .inr _ => chosenPoint
  value _ _ := (intermediate.carrier ()).restrict chosenPoint CubeSub.weaken
  argumentRead _ _ slot := by
    rcases slot with absent | chosen
    · exact absent.elim
    · exact source_eval
  outputRead _ _ := DemandTerm.Eval.restrict CubeSub.weaken source_eval

/-- The earlier point and the output line can also be read directly
    as symbolic expressions in the actual intermediate free model. -/
theorem dynamic_reads_replay :
    terms.readFree SignatureWrittenHITExample.seed valuation = some sourceReadings :=
  terms.readFree_replay SignatureWrittenHITExample.seed sourceReadings

/-- The terminal assigned row satisfies the same expressions after
    widening them through the actual native append. -/
theorem dynamic_terms_evaluate_in_terminal :
    terms.WidenedRowComputes terminal.rows (TermFamily.Valuation.map terms valuation (current.unit accepted))
      PUnit.unit PUnit.unit newRow := by
  apply (terms.rowComputes_iff_widened terminal.rows _ PUnit.unit PUnit.unit newRow).mp
  have oldMap := current.oldRows accepted
  refine ⟨?_, ?_⟩
  · intro slot
    rcases slot with absent | ⟨⟩
    · exact absent.elim
    · have source := (sourceReadings.argumentRead PUnit.unit PUnit.unit betaSlot).map oldMap
      exact (dynamic_input.trans copied_point_exact).symm ▸ source
  · have source := (sourceReadings.outputRead PUnit.unit PUnit.unit).map oldMap
    have actual := (current.generated_exact accepted betaAddress ()).2
    rw (config := {transparency := .default}) [allocated_value] at actual
    exact actual.symm ▸ source

end NatCubical.Glue.Sections.SignatureDynamicComputationExample
