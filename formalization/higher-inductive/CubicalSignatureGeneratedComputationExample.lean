import CubicalSignatureGeneratedComputationSemantics
import CubicalSignatureGeneratedReflexiveCompanions
import CubicalSignatureGeneratedComputations
import CubicalSignatureBasedJExample

namespace NatCubical.Glue.Sections.SignatureGeneratedComputationExample

open SignatureIdentityCompiler SignatureSurface SignatureLexicalTypeClosure
open SignatureBasedJReplay
open PrincipalMatching PrincipalMatching.DecodedConstructors
open BoundSides (CubeSub)

private noncomputable def betaMotive := Classical.choose SignatureBasedJExample.beta_checks
private abbrev withMotive := Classical.choose_spec SignatureBasedJExample.beta_checks
private noncomputable def betaBody := Classical.choose withMotive
private abbrev withBody := Classical.choose_spec withMotive
private noncomputable def betaMethod := Classical.choose withBody
private abbrev originBeta := Classical.choose_spec withBody
private abbrev readsBeta := originBeta.2

private noncomputable def certifiedBeta :=
  Classical.choice ((jBeta_exact _ _ _ _ _ _).mp readsBeta)

private noncomputable def jMotive := Classical.choose SignatureBasedJExample.j_checks
private abbrev withJMotive := Classical.choose_spec SignatureBasedJExample.j_checks
private noncomputable def jResult := Classical.choose withJMotive
private abbrev originJ := Classical.choose_spec withJMotive
private abbrev readsJ := originJ.1

private noncomputable def certifiedJ :=
  Classical.choice ((j_exact _ _ _ _ _ _).mp readsJ)

private theorem raw_incidence :
    HEq (certifiedBeta.line.endpoint false) certifiedJ.kernel.expression.compile.code.execute ∧
      certifiedBeta.line.endpoint true = certifiedBeta.inputs.motiveJudgement.method :=
  certifiedBeta.compares_checked_j certifiedJ (fun _ => rfl)

private abbrev actualContextOf {Γ : Context.{0}} {b : Binder Γ} (_ : MotiveJudgement b) := Γ

private noncomputable abbrev fixtureContext := actualContextOf betaMotive

private abbrev actualRegistryOf {J : SortCategory.{0,0}} {signature : InterleavedSignature J}
    {registry : HeadResolution.Registry signature}
    {Γ : Context.{0}} {host : SignatureCompleteSignature.TypeHost.{0,_} (SignatureCompleteTerms.Raw registry)}
    {locals : SignatureCompleteSignature.Locals Γ}
    {raw : SignatureCompleteTerms.Raw registry} {value : Value Γ}
    (_ : host.term Γ locals raw = some value) := registry

private noncomputable abbrev fixtureRegistry := actualRegistryOf readsBeta

private def siteParameter : fixtureContext.At 0 := PUnit.unit


open SignatureGeneratedComputations
open ProfileCompiler ProfileCompiler.Independent
open AppendConstruction.AdaptiveSequential
open DeclarativeRaw.Named (Names)
open OrdinalRawCompiler (Position)
open ConstructorOperands (Layout)
open FiniteRawScope (WrittenLayouts)

private abbrev sorts := UnboundedProfile.sorts
private abbrev chain := UnboundedProfile.chain

private def unused {A : Type} : Names Unit A where
  lookup _ := none
  denotes _ _ := False
  exact _ _ := by simp

private def sortNames : Names Unit sorts.Obj where
  lookup _ := some ()
  denotes _ sort := () = sort
  exact _ _ := ⟨Option.some.inj, congrArg some⟩

private abbrev jPos : Position 2 := ULift.up 0
private abbrev betaPos : Position 2 := ULift.up 1

private noncomputable def writtenBeta : Site.{0,0} (VarLabel := Unit) sortNames fixtureRegistry where
  source := .jBeta (.localVar 0) (.localVar 2) (.localVar 1)
  context := fixtureContext
  parameter := ⟨0, siteParameter⟩
  resultToken := ()
  resultSort := ()
  sortRead := rfl
  parameters := .stop unused

private noncomputable def companion :=
  SignatureGeneratedReflexiveCompanions.companionSite writtenBeta rfl

noncomputable def sites (position : Position 2) : Site.{0,0} (VarLabel := Unit) sortNames fixtureRegistry :=
  { writtenBeta with source := if position.down.val = 0 then companion.source else writtenBeta.source }

theorem generated_companion : SignatureGeneratedReflexiveCompanions.companionOf (sites betaPos) = some (sites jPos) := rfl

theorem sites_preserve_source :
    (sites jPos).source.raw = SignatureBasedJExample.rawJ ∧
      (sites betaPos).source.raw = SignatureBasedJExample.rawBeta := ⟨rfl, rfl⟩

private noncomputable abbrev table := Allocated.table (Token := Unit) sites

private noncomputable def namedLowerFace : Independent.Equation (J := sorts) table () 0 where
  subject := Allocated.name betaPos
  observe := ⟨(), 1, (), CubeSub.close false⟩
  names _ := unused
  rhs _ := .call (Allocated.name jPos) fun _ slot => slot.elim

/-- The lower face is an actual indexed equation of the generated
    signature, so adaptive guard checking establishes the incidence. -/
noncomputable def rawBody : Independent.Body (J := sorts) table where
  arguments _ := .empty
  IndexLaw _ d := PLift (d = 0)
  index {i d} name := by
    cases i
    obtain ⟨rfl⟩ := name
    exact namedLowerFace
  Identity := PEmpty
  identity name := name.elim

private noncomputable def layouts : WrittenLayouts rawBody where
  roots := Layout.ordinal 2
  binders _ := .result
  indices :=
    { entries := [⟨(), 0, ⟨rfl⟩⟩]
      covers address := by
        obtain ⟨⟨⟩, d, ⟨rfl⟩⟩ := address
        exact List.mem_cons_self }
  cells := AdaptiveGuards.ArityLayout.cover Layout.empty

private def sortEq : DecidableEq sorts.Obj := inferInstanceAs (DecidableEq Unit)
private def arrowEq (i k : sorts.Obj) : DecidableEq (sorts.Hom i k) := inferInstanceAs (DecidableEq Unit)

private noncomputable def run := layouts.compile chain sortNames sortEq arrowEq

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem accepts : run.isSome := by decide

noncomputable def approved := run.get accepts

theorem adaptive_replays : check rawBody chain sortNames sortEq = some approved :=
  (layouts.compile_exact chain sortNames sortEq arrowEq).symm.trans (Option.some_get accepts).symm

theorem automatic_header : approved.headers = Allocated.checked (Token := Unit) sites :=
  Option.some.inj ((Table.check_replay sortNames table DeclarativeRaw.Assembly.classical
    DeclarativeRaw.Assembly.classical_complete approved.headers).symm.trans
      (Allocated.check_replay (Token := Unit) sites DeclarativeRaw.Assembly.classical
        DeclarativeRaw.Assembly.classical_complete))


private def terminal {A : Context.{0}} : Map A Russell.terminalContext :=
  ⟨fun _ => (), fun _ _ => rfl⟩

private noncomputable def circle := FreeChosenCircleFamily.type.reindex (terminal (A := fixtureContext))

private noncomputable def startName : Term fixtureContext russellUniverse.{0} :=
  Term.named circle.classify

private noncomputable def sourceBinder := Binder.codes startName.name

private noncomputable def sourceMotiveName :
    Term sourceBinder.scope russellUniverse.{0} :=
  ⟨sourceBinder.forget.thenMap startName.name, .substitute startName.expr (.named sourceBinder.forget)⟩

private theorem prepares_code {Γ : Context.{0}} {binder : Binder Γ}
    (host : SignatureSurface.Host.{0}) (name : Term binder.scope russellUniverse.{0}) (method : Synthesized Γ)
    {data : (motive : MotiveJudgement binder) × (Expr motive.code × Expr motive.method)}
    (found : Binding.motive host binder name method = some data) : data.1.code = name.name := by
  cases method
  case code => cases found
  case codePath => cases found
  case member type member =>
    unfold Binding.motive at found
    obtain ⟨supplied, sanctioned, exactData⟩ := Option.bind_eq_some_iff.mp found
    exact (congrArg (fun info => info.1.code) (Option.some.inj exactData)).symm

private theorem decodedSource :
    Russell.decodeFibrant sourceMotiveName.name = FreeChosenCircleFamily.type.reindex terminal := by
  change Russell.decodeFibrant (sourceBinder.forget.thenMap circle.classify) = _
  exact ((⟨Russell.decoded, Russell.decodedKan⟩ : Fibrant.{1,0} russellUniverse.{0}).reindex_compose
    circle.classify sourceBinder.forget).symm.trans
    ((congrArg (fun family => family.reindex sourceBinder.forget) (Russell.decodeFibrant_classify circle)).trans
    (FreeChosenCircleFamily.type.reindex_compose terminal sourceBinder.forget))

private theorem fiber_reads_circle :
    certifiedBeta.inputs.motiveJudgement.family = FreeChosenCircleFamily.type.reindex terminal := by
  generalize concrete : certifiedBeta.inputs = accepted
  rcases accepted with ⟨start, pointRead, binder, binderRead, type, motiveRead, method,
    methodRead, ready, bodyExpr, methodExpr, preparedRead⟩
  change some (.code startName) = some start at pointRead
  obtain rfl := Option.some.inj pointRead
  change some sourceBinder = some binder at binderRead
  obtain rfl := Option.some.inj binderRead
  change some (Synthesized.code sourceMotiveName) = some (Synthesized.code type) at motiveRead
  obtain rfl := Synthesized.code.inj (Option.some.inj motiveRead)
  exact (congrArg Russell.decodeFibrant (prepares_code _ _ _ preparedRead)).trans decodedSource

private noncomputable def projectCircle {B : Context.{0}} {family : Fibrant.{1,0} B}
    (formed : family = FreeChosenCircleFamily.type.reindex terminal) :
    Map family.family.total FreeChosenCircle.space :=
  cast (congrArg (fun type : Fibrant.{1,0} B => Map type.family.total FreeChosenCircle.space) formed.symm)
    ((FreeChosenCircleFamily.type.family.reindexFamilyMap terminal).value.thenMap FreeChosenCircleFamily.unpack)

private noncomputable def projectBeta := projectCircle fiber_reads_circle


private theorem sharedInputs : certifiedBeta.inputs = certifiedJ.inputs :=
  Inputs.unique _ _ _ _ _ _ certifiedBeta.inputs certifiedJ.inputs

private theorem fiber_reads_circle_j :
    certifiedJ.inputs.motiveJudgement.family = FreeChosenCircleFamily.type.reindex terminal := by
  exact sharedInputs ▸ fiber_reads_circle

private noncomputable def projectJ := projectCircle fiber_reads_circle_j

private theorem project_heq {A B : Context.{0}} {first : Fibrant.{1,0} A} {next : Fibrant.{1,0} B}
    (contexts : A = B) (same : HEq first next) (here : first = FreeChosenCircleFamily.type.reindex terminal)
    (there : next = FreeChosenCircleFamily.type.reindex terminal) :
    HEq (projectCircle here) (projectCircle there) := by
  subst B
  cases eq_of_heq same
  rfl

private theorem observed_at_same {A B : Context.{0}} {first : Map fixtureContext A} {next : Map fixtureContext B}
    {readFirst : Map A FreeChosenCircle.space} {readNext : Map B FreeChosenCircle.space}
    (spaces : A = B) (maps : HEq first next) (readers : HEq readFirst readNext) :
    first.thenMap readFirst = next.thenMap readNext := by
  subst B
  cases eq_of_heq maps
  cases eq_of_heq readers
  rfl

private theorem projections_agree : HEq projectBeta projectJ := by
  have family := congrArg
    (fun inputs => (⟨inputs.binder.scope, inputs.motiveJudgement.family⟩ : (Γ : Context.{0}) × Fibrant.{1,0} Γ))
    sharedInputs
  exact project_heq (congrArg Sigma.fst family) (Sigma.mk.inj family).2 fiber_reads_circle fiber_reads_circle_j

private noncomputable def betaObserved := certifiedBeta.line.map projectBeta
private noncomputable def jObserved := certifiedJ.kernel.expression.compile.code.execute.thenMap projectJ

private theorem observed_incidence : betaObserved.endpoint false = jObserved :=
  observed_at_same (congrArg (fun inputs => inputs.motiveJudgement.family.family.total) sharedInputs)
    raw_incidence.1 projections_agree

theorem lexical_face :
    FreeChosenCircle.space.restrict (betaObserved.value siteParameter) (CubeSub.close false) = jObserved.apply siteParameter :=
  (betaObserved.end_at siteParameter false).trans
    (congrArg (fun name : Map fixtureContext FreeChosenCircle.space => name.apply siteParameter) observed_incidence)


open LedgerIteration

private def targetDiagram : Diagram sorts where
  carrier _ := FreeChosenCircle.space
  arrow _ := Map.identityMap FreeChosenCircle.space
  identity _ := rfl
  compose _ _ _ := rfl

private def literalRuntime {signature : InterleavedSignature sorts}
    {registry : HeadResolution.Registry signature}
    {C : DiagramChain.{0,0,0,0} .natural sorts}
    {domains : Signature.Domains signature.lower} {Y : Diagram sorts}
    {records : DemandInterpretation (signature.lower.profile C) Y}
    {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{0,0} domains records}
    {external : SignatureExternalProducts.Host.{0}} {full : FullTarget records (domains.templates C)}
    {supplier : SignatureCompleteTerms.Supplier registry environment Value}
    {adapter : SignatureCompleteTerms.Adapter Value} {Γ : Context.{0}}
    {locals : List (Value Γ)}
    {point motive method : SignatureCompleteTerms.Raw registry} {result : Value Γ}
    (_ : CheckedBeta registry environment external full supplier adapter locals point motive method result)
    (sources : Position 2 → Site (VarLabel := Unit) sortNames registry)
    (context : ∀ position, Γ = (sources position).context)
    (inputs : ∀ position, (sources position).parameters.inputs.scope.Env targetDiagram)
    (interpretation : ∀ position
      (reading : Reading environment external full supplier adapter (context position ▸ locals) (sources position).source),
        Map reading.target (targetDiagram.carrier (sources position).resultSort)) :
        Runtime sources environment external full supplier adapter targetDiagram where
  locals position := context position ▸ locals
  Parameter _ := Unit
  point position _ := (sources position).parameter.2
  inputs position _ := inputs position
  interpretation := interpretation

private theorem position_cases (position : Position 2) : position = jPos ∨ position = betaPos := by
  rcases position with ⟨⟨value, bound⟩⟩
  have cases : value = 0 ∨ value = 1 := by omega
  rcases cases with rfl | rfl
  · exact .inl rfl
  · exact .inr rfl

noncomputable def runtime :=
  literalRuntime certifiedBeta sites (fun _ => rfl)
    (fun _ slot => slot.elim) fun position reading => by
      by_cases isJ : position = jPos
      · subst position
        change Reading _ _ _ _ _ _ (.j (.localVar 0) (.localVar 2) (.localVar 1) (.localVar 0) (.refl (.localVar 0)))
          at reading
        cases reading with
        | elimination checked =>
          change Map checked.inputs.motiveJudgement.family.family.total FreeChosenCircle.space
          exact (Inputs.unique _ _ _ _ _ _ certifiedJ.inputs checked.inputs) ▸ projectJ
      · have isBeta := (position_cases position).resolve_left isJ
        subst position
        change Reading _ _ _ _ _ _ (.jBeta (.localVar 0) (.localVar 2) (.localVar 1)) at reading
        cases reading with
        | computation checked =>
          change Map checked.inputs.motiveJudgement.family.family.total FreeChosenCircle.space
          exact (Inputs.unique _ _ _ _ _ _ certifiedBeta.inputs checked.inputs) ▸ projectBeta

private theorem checks : runtime.check.isSome := by
  apply runtime.check_iff.mpr
  intro position
  rcases position_cases position with rfl | rfl
  · exact Option.isSome_of_eq_some readsJ
  · exact Option.isSome_of_eq_some readsBeta

private noncomputable def selected := runtime.check.get checks

private theorem checked_selected : runtime.check = some selected := (Option.some_get checks).symm

private noncomputable def placement : Placement sites approved.headers :=
  .standalone sites approved.headers (standalone_header approved)

noncomputable def batch := runtime.toBatch approved placement selected

/-- The compiler actually checks the generated header and its indexed
    law, then takes both values directly from the lexical source. -/
theorem compiles : runtime.compile rawBody sortEq = some ⟨approved, batch⟩ := by
  unfold Runtime.compile
  change (check rawBody chain sortNames sortEq).bind _ = _
  rw [adaptive_replays]
  change (runtime.install approved placement).bind _ = _
  rw [Runtime.install, checked_selected]
  rfl

private theorem j_selected : selected jPos = Reading.elimination certifiedJ := by
  have found := runtime.check_reads checked_selected jPos
  change SignatureGeneratedComputations.read _ _ _ _ _ _ (.j (.localVar 0) (.localVar 2) (.localVar 1) (.localVar 0) (.refl (.localVar 0))) =
    some (selected jPos) at found
  dsimp only [SignatureGeneratedComputations.read] at found
  rw (config := { transparency := .default }) [Option.attach_eq_some _ ⟨_, readsJ⟩] at found
  exact (Option.some.inj found).symm

private theorem beta_selected : selected betaPos = Reading.computation certifiedBeta := by
  have found := runtime.check_reads checked_selected betaPos
  change SignatureGeneratedComputations.read _ _ _ _ _ _ (.jBeta (.localVar 0) (.localVar 2) (.localVar 1)) = some (selected betaPos) at found
  dsimp only [SignatureGeneratedComputations.read] at found
  rw (config := { transparency := .default }) [Option.attach_eq_some _ ⟨_, readsBeta⟩] at found
  exact (Option.some.inj found).symm


private def bareSeed : approved.Rows targetDiagram where
  Row _ := PEmpty
  input row _ := row.elim
  output row := row.elim

noncomputable def seeded := batch.adjoin bareSeed

noncomputable def jRow := batch.generatedRow bareSeed jPos ()
noncomputable def betaRow := batch.generatedRow bareSeed betaPos ()

private theorem j_value :
    batch.value jPos () = jObserved.apply siteParameter := by
  dsimp only [batch, Runtime.toBatch]
  rw [j_selected]
  rfl

private theorem beta_value :
    batch.value betaPos () = betaObserved.value siteParameter := by
  dsimp only [batch, Runtime.toBatch]
  rw [beta_selected]
  rfl

theorem guarded_model : approved.Models (approved.freeRows seeded) :=
  approved.free_is_source_model seeded

/-- Both roots are produced by actual generated compilation. Their
    canonical outputs have the checked J/Jβ lower-face incidence. -/
theorem canonical_incidence :
    (((approved.Free seeded).carrier ()).restrict ((approved.freeRows seeded).output betaRow)
      (CubeSub.close false)) = (approved.freeRows seeded).output jRow := by
  have j := (batch.generated_exact bareSeed jPos ()).2
  have beta := (batch.generated_exact bareSeed betaPos ()).2
  change (approved.freeRows seeded).output jRow = _ at j
  change (approved.freeRows seeded).output betaRow = _ at beta
  rw [j, beta, j_value, beta_value]
  let unit := (approved.unit seeded).component ()
  exact (unit.natural _ _).trans (congrArg unit.apply lexical_face)


private def lowerLaw : approved.written.Law () 0 := .index ⟨rfl⟩

private theorem lower_code :
    (approved.written.equation lowerLaw).result =
      .apply (batch.operation jPos) (fun slot => slot.elim) := by
  change Signature.Code.apply (batch.operation jPos) _ = _
  congr
  funext slot
  exact slot.elim

/-- The indexed law produced from the original call computes the J
    row in the canonical model, independently of how it was assigned. -/
theorem guarded_incidence (j : (approved.freeRows seeded).Row (batch.operation jPos))
    (beta : (approved.freeRows seeded).Row (batch.operation betaPos)) :
    ((approved.Free seeded).carrier ()).restrict ((approved.freeRows seeded).output beta) (CubeSub.close false) =
      (approved.freeRows seeded).output j := by
  have fromLaw := (approved.free_original_law seeded lowerLaw beta).2
  rw [lower_code] at fromLaw
  have same := TargetEvaluation.unique (approved.freeRows seeded) _ (approved.free_full seeded).functional _
    fromLaw (DemandTerm.Eval.call (records := approved.freeRows seeded) (op := batch.operation jPos) _ j
      (fun slot => slot.elim))
  exact ((approved.Free seeded).identity _).symm.trans same

/-- No dimension of the actual lexical computation cube is discarded
    when it is inserted at the automatically selected operation. -/
theorem canonical_mixed {e : Nat} (sub : CubeSub 0 e) :
    ((approved.Free seeded).carrier ()).restrict ((approved.freeRows seeded).output betaRow) sub.lift =
      ((approved.unit seeded).component ()).apply (betaObserved.value (fixtureContext.restrict siteParameter sub)) := by
  have assigned := (batch.generated_exact bareSeed betaPos ()).2
  change (approved.freeRows seeded).output betaRow = _ at assigned
  rw [assigned, beta_value]
  let unit := (approved.unit seeded).component ()
  exact (unit.natural _ _).trans (congrArg unit.apply (betaObserved.natural siteParameter sub))


private theorem observed_from_original (motive : MotiveJudgement sourceBinder)
    (fromBody : motive.code = sourceMotiveName.name)
    (expression : Expr motive.computation) (point : FreeChosenCircle.space.At 0) :
    (projectCircle ((congrArg Russell.decodeFibrant fromBody).trans decodedSource)).apply
      (motive.decoded.motive.beta siteParameter) ≠
      FreeChosenCircle.space.restrict point CubeSub.weaken := by
  intro same
  let seed := SignatureBasedJExample.installed motive fromBody expression
  let oldUnit := (SignatureBasedJExample.rawAccepted.unit seed).component ()
  have assigned := SignatureBasedJExample.installed_line_exact motive fromBody expression
  have collapsed := assigned.trans ((congrArg oldUnit.apply same).trans (oldUnit.natural point CubeSub.weaken).symm)
  exact SignatureBasedJExample.installed_nondegenerate motive fromBody expression (oldUnit.apply point) collapsed

/-- The generated row is sourced from the same nondegenerate lexical
    computation as the earlier chosen-Circle example. -/
theorem source_nondegenerate (point : FreeChosenCircle.space.At 0) :
    betaObserved.value siteParameter ≠ FreeChosenCircle.space.restrict point CubeSub.weaken := by
  let accepted := certifiedBeta.inputs
  change SignatureComputedBasedRows.computation _ projectBeta
    (.computation accepted.motiveJudgement accepted.bodyExpr accepted.methodExpr) siteParameter ≠ _
  rw (config := { transparency := .default }) [SignatureComputedBasedRows.computation_exact]
  have verified (inputs : _) (_same : certifiedBeta.inputs = inputs)
      (formed : inputs.motiveJudgement.family = FreeChosenCircleFamily.type.reindex terminal) :
      (projectCircle formed).apply (inputs.motiveJudgement.decoded.motive.beta siteParameter) ≠
        FreeChosenCircle.space.restrict point CubeSub.weaken := by
    rcases inputs with ⟨start, pointRead, binder, binderRead, type, motiveRead, method,
      methodRead, ready, bodyExpr, methodExpr, preparedRead⟩
    change some (.code startName) = some start at pointRead
    obtain rfl := Option.some.inj pointRead
    change some sourceBinder = some binder at binderRead
    obtain rfl := Option.some.inj binderRead
    change some (Synthesized.code sourceMotiveName) = some (Synthesized.code type) at motiveRead
    obtain rfl := Synthesized.code.inj (Option.some.inj motiveRead)
    exact observed_from_original ready (prepares_code _ _ _ preparedRead) (.computation ready bodyExpr methodExpr) point
  exact verified certifiedBeta.inputs rfl fiber_reads_circle

open ScheduledTarget

private theorem operation_position (position : Position 2) : (batch.operation position).1 = position := by
  rcases position_cases position with rfl | rfl <;> rfl

private theorem assigned_unique (operation : approved.headers.signature.Operation) :
    Subsingleton (seeded.Row operation) := by
  constructor
  intro first next
  rcases first with impossible | ⟨old, ⟨⟨⟩, atOld⟩⟩
  · exact impossible.elim
  rcases next with impossible | ⟨new, ⟨⟨⟩, atNew⟩⟩
  · exact impossible.elim
  have same : old = new := (operation_position old).symm.trans
    ((congrArg Sigma.fst (atOld.symm.trans atNew)).trans (operation_position new))
  subst new
  rfl

private theorem assigned_is_model : approved.Models seeded := by
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · intro operation first next _
      exact congrArg (seeded.output (op := operation)) ((assigned_unique operation).allEq first next)
    · intro operation _ _
      rcases operation with ⟨root, branch⟩
      rcases position_cases root with rfl | rfl <;> cases branch
      · exact ⟨batch.assigned bareSeed jPos (), fun slot => slot.elim⟩
      · exact ⟨batch.assigned bareSeed betaPos (), fun slot => slot.elim⟩
    · intro operation _ condition
      rcases operation with ⟨root, branch⟩
      rcases position_cases root with rfl | rfl <;> cases branch <;> exact condition.elim
  · intro sort dimension law
    cases law with
    | endpoint address _ => exact address.elim
    | index address =>
      cases sort
      rcases address with ⟨rfl⟩
      dsimp only
      intro actual
      have named : actual = batch.assigned bareSeed betaPos () :=
        (assigned_unique (batch.operation betaPos)).allEq actual (batch.assigned bareSeed betaPos ())
      subst actual
      change DemandTerm.Eval seeded _ (((approved.written.equation lowerLaw).result).lower chain)
        (FreeChosenCircle.space.restrict (batch.value betaPos ()) (CubeSub.close false))
      rw (config := { transparency := .default }) [lower_code, beta_value, lexical_face, ← j_value]
      exact DemandTerm.Eval.call (records := seeded) (op := batch.operation jPos) _
        (batch.assigned bareSeed jPos ()) (fun slot => slot.elim)

private theorem assigned_separated : RowImage.Separated seeded := by
  intro operation first next _
  exact (assigned_unique operation).allEq first next

/-- The actual canonical computation row is nondegenerate. The assigned
    algebra satisfies the indexed J-face guard and detects degeneracy
    by the strict map from the relative free model. -/
theorem canonical_nondegenerate (point : ((approved.Free seeded).carrier ()).At 0) :
    (approved.freeRows seeded).output betaRow ≠ ((approved.Free seeded).carrier ()).restrict point CubeSub.weaken := by
  let identity : RowImage.Strict seeded seeded :=
    ⟨RowImage.identity targetDiagram, ⟨id, fun _ _ => rfl, fun _ => rfl⟩⟩
  obtain ⟨retract, factors, _⟩ := approved.free_strict_initial seeded seeded
    assigned_is_model assigned_separated identity
  let unit := (approved.unit seeded).component ()
  let back := retract.1.component ()
  have roundtrip (cube : FreeChosenCircle.space.At 1) : back.apply (unit.apply cube) = cube :=
    congrArg (fun strict : RowImage.Strict seeded seeded => (strict.1.component ()).apply cube) factors
  intro same
  have output := (batch.generated_exact bareSeed betaPos ()).2
  change (approved.freeRows seeded).output betaRow = _ at output
  rw [beta_value] at output
  have compared := congrArg back.apply (output.symm.trans same)
  change back.apply (unit.apply (betaObserved.value siteParameter)) =
    back.apply (((approved.Free seeded).carrier ()).restrict point CubeSub.weaken) at compared
  rw [roundtrip, ← back.natural] at compared
  exact source_nondegenerate (back.apply point) compared

end NatCubical.Glue.Sections.SignatureGeneratedComputationExample
