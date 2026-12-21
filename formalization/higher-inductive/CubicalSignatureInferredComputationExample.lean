import CubicalSignatureGeneratedComputationGuards
import CubicalSignatureInferredParameters
import CubicalSignatureGeneratedComputationExample

namespace NatCubical.Glue.Sections.SignatureInferredComputationExample

open PrincipalMatching PrincipalMatching.DecodedConstructors
open ProfileCompiler ProfileCompiler.Independent
open AppendConstruction.AdaptiveSequential
open SignatureGeneratedComputations
open SignatureIdentityCompiler SignatureSurface SignatureLexicalTypeClosure
open LedgerIteration
open DeclarativeRaw.Named (Names)
open BoundSides (CubeSub)

private abbrev Position := OrdinalRawCompiler.Position.{0} 2
private abbrev jPos : Position := ULift.up 0
private abbrev betaPos : Position := ULift.up 1
private abbrev sorts := UnboundedProfile.sorts
private abbrev chain := UnboundedProfile.chain

private noncomputable abbrev priorSite := SignatureGeneratedComputationExample.sites
private noncomputable abbrev priorRuntime := SignatureGeneratedComputationExample.runtime

private def selectedLine {line : FreeChosenCircle.space.At 1} {point : FreeChosenCircle.space.At 0}
    (_ : FreeChosenCircle.space.restrict line (CubeSub.close false) = point) : FreeChosenCircle.space.At 1 := line

private noncomputable def methodCube : FreeChosenCircle.space.At 0 :=
  FreeChosenCircle.space.restrict (selectedLine SignatureGeneratedComputationExample.lexical_face) (CubeSub.close true)

private noncomputable def scopedSource : SignatureComputationScopes.State Value :=
  ⟨(priorSite betaPos).context, priorRuntime.locals betaPos⟩

private def reprofile {J : SortCategory.{0,0}} {signature : InterleavedSignature J}
    {registry : HeadResolution.Registry signature} {SortLabel Old New : Type}
    {sorts : Names SortLabel J.Obj} (site : Site (VarLabel := Old) sorts registry)
    (parameters : Parameters (VarLabel := New) sorts (Prefix.empty J)) :
    Site (VarLabel := New) sorts registry where
  source := site.source
  context := site.context
  parameter := site.parameter
  resultToken := site.resultToken
  resultSort := site.resultSort
  sortRead := site.sortRead
  parameters := parameters

private def refitRuntime {J : SortCategory.{0,0}} {signature : InterleavedSignature J}
    {registry : HeadResolution.Registry signature} {SortLabel Old New : Type}
    {sorts : Names SortLabel J.Obj} {sites : Position → Site.{0,0} (VarLabel := Old) sorts registry}
    {S : DirectedStages.{0}} {C : DiagramChain.{0,0,0,0} S J}
    {domains : Signature.Domains signature.lower} {Y : Diagram J}
    {records : DemandInterpretation (signature.lower.profile C) Y}
    {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{0,0} domains records}
    {external : SignatureExternalProducts.Host.{0}} {full : FullTarget records (domains.templates C)}
    {supplier : SignatureCompleteTerms.Supplier registry environment Value}
    {adapter : SignatureCompleteTerms.Adapter Value} {X : Diagram J}
    (old : Runtime sites environment external full supplier adapter X)
    (parameters : Parameters (VarLabel := New) sorts (Prefix.empty J))
    (sample : ∀ position, old.Parameter position → parameters.inputs.scope.Env X) :
    Runtime (fun position => reprofile (sites position) parameters) environment external full supplier adapter X where
  locals := old.locals
  Parameter := old.Parameter
  point := old.point
  inputs := sample
  interpretation := old.interpretation

private theorem prior_reads : priorRuntime.check.isSome := by
  apply priorRuntime.check_iff.mpr
  exact ((priorRuntime.compile_iff _ _).mp (Option.isSome_of_eq_some SignatureGeneratedComputationExample.compiles)).2


theorem source_locals :
    ∃ (code : Term scopedSource.context russellUniverse.{0})
      (family : Map scopedSource.context russellUniverse.{0}) (method : MemberAt family),
      scopedSource.locals = [.core (.code code), .core (.member family method)] :=
  ⟨_, _, _, rfl⟩

private abbrev sortNamesOf {J : SortCategory.{0,0}} {signature : InterleavedSignature J}
    {registry : HeadResolution.Registry signature} {SortLabel VarLabel : Type}
    {names : Names SortLabel J.Obj} (_ : Site (VarLabel := VarLabel) names registry) := names

private noncomputable abbrev scopeSortNames : Names Unit sorts.Obj := sortNamesOf (priorSite betaPos)

private theorem declared_sort : scopeSortNames.denotes () () := rfl


open SignatureInferredParameters

private def classifyScope : Classifies (J := sorts) (SortLabel := Unit) (VarLabel := Nat) scopedSource.context :=
  fun _ _ _ _ _ shape profile => shape = .literal () 0 ∧ profile = ((), 0)

private def keepMembers (_ : Nat) : Synthesized scopedSource.context → Bool
  | .member _ _ => true
  | _ => false

private abbrev emptyPrefix : PrefixState sorts Nat := .empty
private abbrev retainedPrefix : PrefixState sorts Nat := emptyPrefix.extend Labels.numeric 1 ((), 0)

private def expected : Parameters (VarLabel := Nat) scopeSortNames (Prefix.empty sorts) :=
  .extend emptyPrefix.names (fun _ : PUnit => .literal () 0) (fun _ => ((), 0))
    (fun _ => .literal declared_sort) (.stop retainedPrefix.names)

private def memberProfile (actual : Synthesized scopedSource.context) :
    Unique scopeSortNames classifyScope emptyPrefix 1 actual := by
  refine ⟨⟨.literal () 0, ((), 0), .literal declared_sort, rfl, rfl⟩, ?_⟩
  intro alternative
  obtain ⟨shape, profile, read, rfl, rfl⟩ := alternative
  rfl

private theorem trace_exists :
    ∃ trace : Trace Labels.numeric scopeSortNames classifyScope keepMembers scopedSource.locals emptyPrefix (order scopedSource),
      trace.parameters = expected := by
  obtain ⟨code, family, method, locals⟩ := source_locals
  have namedPoint : scopedSource.locals[0]? = some (.core (.code code)) := by rw [locals]; rfl
  have namedMethod : scopedSource.locals[1]? = some (.core (.member family method)) := by rw [locals]; rfl
  let tail : Trace Labels.numeric scopeSortNames classifyScope keepMembers scopedSource.locals retainedPrefix [0] :=
    .omitted (.core (.code code)) namedPoint (.code code) rfl rfl .done
  let entire : Trace Labels.numeric scopeSortNames classifyScope keepMembers scopedSource.locals emptyPrefix [1, 0] :=
    .retained (.core (.member family method)) namedMethod (.member family method) rfl rfl (memberProfile _) tail
  exact ⟨entire, rfl⟩

private noncomputable def inferred := Classical.choose trace_exists

private theorem inferred_parameters : inferred.parameters = expected := Classical.choose_spec trace_exists


theorem generated_profile :
    ((infer Labels.numeric scopeSortNames scopedSource classifyScope keepMembers).map Trace.parameters) = some expected := by
  rw [infer_replay Labels.numeric scopeSortNames scopedSource classifyScope keepMembers inferred]
  exact congrArg some inferred_parameters

open SignatureGeneratedComputationGuards
open ConstructorOperands (Layout)
open FiniteRawScope (WrittenLayouts)

noncomputable def sites (position : Position) := reprofile (priorSite position) expected

private noncomputable def runtime := refitRuntime priorRuntime expected fun _ _ slot =>
  match slot with
  | .inl impossible => impossible.elim
  | .inr _ => methodCube

private noncomputable def pair : Pairing sites where
  beta := betaPos
  companion := jPos
  point := .localVar 0
  motive := .localVar 2
  method := .localVar 1
  source := rfl
  companionExact := rfl

private noncomputable abbrev table := Allocated.table (Token := Unit) sites

private noncomputable def naming : NamesAtBeta (Token := Unit) sites pair where
  names := retainedPrefix.names
  token := fun
    | .inl impossible => impossible.elim
    | .inr _ => ⟨1, rfl⟩

private noncomputable def generatedLower := lowerEquation sites pair naming

private noncomputable def expectedLower : Independent.Equation (J := sorts) table () 0 where
  subject := Allocated.name betaPos
  observe := ⟨(), 1, (), CubeSub.close false⟩
  names _ := retainedPrefix.names
  rhs _ := .call (Allocated.name jPos) fun _ _ => .var 1


private theorem names_exact (ref : table.RawReference (Allocated.name (Token := Unit) betaPos)) :
    namesFor sites pair naming ref = retainedPrefix.names := by
  have selected : Allocated.rawReference (Token := Unit) sites betaPos = ref :=
    Subtype.ext (Option.some.inj ((Allocated.rawReference sites betaPos).property.symm.trans ref.property))
  subst ref
  rfl

private theorem spelling_exact
    (slot : ((Allocated.checked (Token := Unit) sites).signature.head (Allocated.op (Token := Unit) sites betaPos)).inputs.scope.Variable) :
    (spelling sites pair naming slot).val = 1 := by
  have named := (spelling sites pair naming slot).property
  simp only [variables, Layout.Fits.bindings] at named
  generalize printed : (spelling sites pair naming slot).val = token at named ⊢
  rw (config := { transparency := .default }) [names_exact] at named
  change retainedPrefix.names.denotes token
    (((Allocated.checked (Token := Unit) sites).inputFit (Allocated.op (Token := Unit) sites betaPos)).decode slot) at named
  generalize decoded :
    (((Allocated.checked (Token := Unit) sites).inputFit (Allocated.op (Token := Unit) sites betaPos)).decode slot) = raw at named
  rcases raw with absent | _
  · exact absent.elim
  · exact named

private theorem generated_lower_exact : generatedLower = expectedLower := by
  unfold generatedLower lowerEquation expectedLower
  congr
  · funext ref
    exact names_exact ref
  · funext ref
    unfold lowerTerm
    congr
    funext operation slot
    have named (ref : table.RawReference (Allocated.name (Token := Unit) jPos))
        (slot : (table.rawLayout ref.val).Slot) :
        lowerToken sites pair naming ref slot = 1 := by
      change (spelling sites pair naming _).val = 1
      exact spelling_exact _
    exact congrArg Independent.Term.var (named operation slot)

private noncomputable def pairs (_ : Unit) := pair
private noncomputable def names (_ : Unit) := naming
private noncomputable def generatedBody := SignatureGeneratedComputationGuards.body (Token := Unit) sites pairs names

private noncomputable def bodyFor (law : Independent.Equation (J := sorts) table () 0) :
    Independent.Body (J := sorts) table := by
  refine ⟨generatedBody.arguments, generatedBody.IndexLaw, ?_, generatedBody.Identity, generatedBody.identity⟩
  intro i d rule
  obtain ⟨⟨⟩, rfl, rfl⟩ := rule
  exact law

private theorem original_body : bodyFor generatedLower = generatedBody := by
  unfold bodyFor
  congr

private noncomputable def layouts (law : Independent.Equation (J := sorts) table () 0) :
    WrittenLayouts (bodyFor law) where
  roots := Layout.ordinal 2
  binders _ := .product Layout.unit .result
  indices :=
    { entries := [⟨(), 0, ⟨(), rfl, rfl⟩⟩]
      covers address := by
        obtain ⟨i, d, ⟨⟨⟩, rfl, rfl⟩⟩ := address
        exact List.mem_cons_self }
  cells := AdaptiveGuards.ArityLayout.cover Layout.empty

private def sortEq : DecidableEq sorts.Obj := inferInstanceAs (DecidableEq Unit)
private def arrowEq (i k : sorts.Obj) : DecidableEq (sorts.Hom i k) := inferInstanceAs (DecidableEq Unit)

private noncomputable def run (law : Independent.Equation (J := sorts) table () 0) :=
  (layouts law).compile chain scopeSortNames sortEq arrowEq


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem normalized_accepts : (run expectedLower).isSome := by decide

private noncomputable def normalized := (run expectedLower).get normalized_accepts

private theorem normalized_replays : check (bodyFor expectedLower) chain scopeSortNames sortEq = some normalized :=
  ((layouts expectedLower).compile_exact chain scopeSortNames sortEq arrowEq).symm.trans
    (Option.some_get normalized_accepts).symm

private theorem runtime_reads : runtime.check.isSome :=
  runtime.check_iff.mpr (priorRuntime.check_iff.mp prior_reads)

private noncomputable def readings := runtime.check.get runtime_reads
private noncomputable def placement : Placement sites normalized.headers :=
  Placement.standalone sites normalized.headers (standalone_header normalized)

private noncomputable def batch := runtime.toBatch normalized placement readings

private theorem normalized_compiles : runtime.compile (bodyFor expectedLower) sortEq = some ⟨normalized, batch⟩ := by
  unfold Runtime.compile
  change (check (bodyFor expectedLower) chain scopeSortNames sortEq).bind _ = _
  rw [normalized_replays]
  change (runtime.install normalized placement).bind _ = _
  rw [runtime.install_replay normalized placement readings]
  rfl

private def diagramOf {J : SortCategory.{0,0}} {S : DirectedStages.{0}} {C : DiagramChain.{0,0,0,0} S J}
    {SortLabel VarLabel Token Root Label : Type} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
    {table : Table SortLabel VarLabel Token Root Label} {body : Independent.Body (J := J) table}
    {checked : Compiled C sorts sortEq body} {X : Diagram J}
    (_ : SignatureComputedBatches.Batch checked X) := X

private noncomputable abbrev targetD := diagramOf batch

private def emptySeed {body : Independent.Body (J := sorts) table}
    (approved : Compiled chain scopeSortNames sortEq body) : approved.Rows targetD where
  Row _ := PEmpty
  input row _ := row.elim
  output row := row.elim

private noncomputable abbrev emptyRows := emptySeed normalized

private noncomputable abbrev seed := batch.adjoin emptyRows

private noncomputable abbrev jRow := batch.generatedRow emptyRows jPos ()
private noncomputable abbrev betaRow := batch.generatedRow emptyRows betaPos ()

private def methodSlot :
    (normalized.headers.signature.head (batch.operation betaPos)).inputs.scope.Variable :=
  .inr PUnit.unit

private theorem normalized_retains_method :
    (normalized.freeRows seed).input betaRow methodSlot =
      ((normalized.unit seed).component ()).apply methodCube := by
  exact (batch.generated_exact emptyRows betaPos ()).1 methodSlot

private theorem normalized_guarded : normalized.Models (normalized.freeRows seed) :=
  normalized.free_is_source_model seed

private def lowerLaw : normalized.written.Law () 0 := .index ⟨(), rfl, rfl⟩

private theorem lower_code :
    (normalized.written.equation lowerLaw).result =
      .apply (batch.operation jPos) (fun
      | .inl absent => absent.elim
      | .inr mark => Signature.Code.var (sig := normalized.headers.signature)
        (scope := (normalized.headers.signature.head (normalized.written.equation lowerLaw).op).inputs.scope)
        (Sum.inr mark)) := by
  change Signature.Code.apply (batch.operation jPos) _ = _
  congr
  funext slot
  rcases slot with impossible | mark
  · exact impossible.elim
  · cases mark
    rfl

private theorem normalized_incidence :
    ((normalized.Free seed).carrier ()).restrict ((normalized.freeRows seed).output betaRow) (CubeSub.close false) =
      (normalized.freeRows seed).output jRow := by
  have evaluated := (normalized.free_original_law seed lowerLaw betaRow).2
  rw [lower_code] at evaluated
  have hasSameInput :
      ∀ slot, (normalized.freeRows seed).input betaRow slot = (normalized.freeRows seed).input jRow slot := by
    intro slot
    rcases slot with impossible | mark
    · exact impossible.elim
    · cases mark
      exact normalized_retains_method.trans (((batch.generated_exact emptyRows jPos ()).1 (.inr PUnit.unit)).symm)
  have same := TargetEvaluation.unique (normalized.freeRows seed) _ (normalized.free_full seed).functional _
    evaluated (DemandTerm.Eval.call (records := normalized.freeRows seed) (op := batch.operation jPos) _ jRow
      (fun slot => by
        rcases slot with impossible | mark
        · exact impossible.elim
        · exact hasSameInput (Sum.inr mark) ▸
          DemandTerm.Eval.var (records := normalized.freeRows seed)
            (env := fun arg => (normalized.freeRows seed).input betaRow arg) (Sum.inr mark)))
  exact ((normalized.Free seed).identity _).symm.trans same


private theorem normalize_generated_body : generatedBody = bodyFor expectedLower :=
  original_body.symm.trans (congrArg bodyFor generated_lower_exact)

/-- The actual automatic compilation yields the canonical model with
    the inferred method slot and its computation incidence. -/
def Regression (body : Independent.Body (J := sorts) table) : Prop :=
  ∃ (checked : Compiled chain scopeSortNames sortEq body),
    let placed := Placement.standalone sites checked.headers (standalone_header checked)
    let produced := runtime.toBatch checked placed readings
    let base := emptySeed checked
    let seeded := produced.adjoin base
    let rows := checked.freeRows seeded
    let beta := produced.generatedRow base betaPos ()
    let lower := produced.generatedRow base jPos ()
    runtime.compile body sortEq = some ⟨checked, produced⟩ ∧
      checked.Models rows ∧
      ∃ (retained : (checked.headers.signature.head (produced.operation betaPos)).inputs.scope.Variable)
        (line : ((checked.Free seeded).carrier ()).At 1) (term : ((checked.Free seeded).carrier ()).At 0),
        HEq (rows.input beta retained) (((checked.unit seeded).component ()).apply methodCube) ∧
          HEq (rows.output beta) line ∧ HEq (rows.output lower) term ∧
          ((checked.Free seeded).carrier ()).restrict line (CubeSub.close false) = term

theorem generated_regression : Regression generatedBody := by
  have exactModel : Regression (bodyFor expectedLower) := by
    refine ⟨normalized, normalized_compiles, normalized_guarded, methodSlot, (normalized.freeRows seed).output betaRow,
      (normalized.freeRows seed).output jRow, heq_of_eq normalized_retains_method,
      HEq.rfl, HEq.rfl, normalized_incidence⟩
  exact normalize_generated_body.symm ▸ exactModel


/-- A retained method parameter feeds the generated beta/companion pair.
    The original automatically generated body is the body that succeeds. -/
theorem end_to_end :
    ((infer Labels.numeric scopeSortNames scopedSource classifyScope keepMembers).map Trace.parameters) =
        some (sites betaPos).parameters ∧ Regression generatedBody :=
  ⟨generated_profile, generated_regression⟩

end NatCubical.Glue.Sections.SignatureInferredComputationExample
