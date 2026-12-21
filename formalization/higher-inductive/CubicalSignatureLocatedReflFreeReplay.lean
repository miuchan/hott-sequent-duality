import CubicalSignatureLocatedOperandReplay

namespace NatCubical.Glue.Sections.SignatureLocatedReflFreeReplay

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open LedgerIteration
open DeclarativeRaw.Named (Names)
open SignatureGeneratedComputations
open SignatureComputationScopes (State followWithOutput stepWithOutput)
open SignatureOutputDeclarationAppend (Location)
open SignatureOutputDeclarationAppend.Exact (Located Profiles sites)
open SignatureOutputInferredSites (Request)
open SignatureOutputInheritedMethodReader (Printing)
open SignatureInferredComputationAssembly (BetaSites generatedPair)
open SignatureGeneratedComputationGuards (NamesAtBeta)
open SignatureAppendedComputationGuards (variables)
open SignatureLocatedMethodReader (CallAt)
open SignatureIntrinsicBoundaries (Realizes Symbolic)
open SignatureLexicalBoundaryLowering (Denotes)
open SignatureSymbolicClosures (Closure Bindings)
open SignatureLexicalTypeClosure (Value)
open SignatureSurface
open BoundSides (CubeSub)

universe m u

noncomputable section

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Index : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  (current : SignatureDynamicComputationSource.State C sorts sortEq VarLabel Token)
  (printing : Printing current.stage)

set_option hygiene false in
local notation "Before" => current.stage.compiled.headers

set_option hygiene false in
local notation "Registry" => printing.registry current.stage

variable {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} current.stage.written.domains current.rows}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget current.rows (current.stage.written.domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier Registry environment Value}
  {output : SignatureCompleteTerms.OutputReader environment Value}
  {written : List (SignatureLargeFormations.Raw (SignatureCompleteTerms.Raw Registry))}
  (initial : State.{u} Value) (locations : Index → Location current (registry := Registry) written)

set_option hygiene false in
local notation "Reached" => Located (environment := environment) (external := external)
  (full := full) (supplier := supplier) (output := output) current initial locations

variable (requests : ∀ position (located : Reached position), Request sorts current.carrier VarLabel located.val.1 located.val.2)
  (profiles : Profiles current initial locations requests)
  (providesAll : ∀ index (located : Reached index), (requests index located).ProvidesInputs)

set_option hygiene false in
local notation "Sites" => sites current initial locations requests profiles

set_option hygiene false in
local notation "Expanded" => withCompanions (Sites)

set_option hygiene false in
local notation "Joined" => Allocated.appendedHeader (Token := Token) Expanded (Before)

set_option hygiene false in
local notation "Runtime" => SignatureOutputGeneratedGuardDriver.expandedRuntime current initial locations requests profiles providesAll

variable {additions : Additions (J := J) current.stage.table (Allocated.table (Token := Token) Expanded)}
  (installed : SignatureOutputComputationAppend.Installed (Runtime) additions)

set_option hygiene false in
local notation "Free" => installed.freeRows current.rows

set_option hygiene false in
local notation "Carrier" => installed.step.next.compiled.Free (installed.seed current.rows)

set_option hygiene false in
local notation "Unit" => installed.unit current.rows

variable (child : Index)

set_option hygiene false in
local notation "Ref" => Allocated.appended_reference (Token := Token) Expanded (Before) (.inl child)

set_option hygiene false in
local notation "ChildHead" => (Joined).signature.head (Ref).val

set_option hygiene false in
local notation "ResultCarrier" => (Carrier).carrier (ChildHead).sort

/-- The point of the reflected line is determined by the installed
    child assignment, using the actual free inclusion. -/
def pointCube : (ResultCarrier).At (ChildHead).cube :=
  ((Unit).component (ChildHead).sort).apply (installed.batch.value (.inl child) PUnit.unit)

set_option hygiene false in
local notation "PointCube" => pointCube current printing initial locations requests profiles providesAll installed child

theorem installed_point_exact :
    (Free).output (installed.generatedRow current.rows (.inl child) PUnit.unit) = PointCube :=
  (installed.generated_exact current.rows (.inl child) PUnit.unit).2

def reflectionCube : (ResultCarrier).At ((ChildHead).cube + 1) :=
  (ResultCarrier).restrict (PointCube) CubeSub.weaken

set_option hygiene false in
local notation "Reflected" => reflectionCube current printing initial locations requests profiles providesAll installed child

section LocatedReflection

variable (parent : BetaSites (Sites))

set_option hygiene false in
local notation "Pair" => generatedPair (Sites) parent

set_option hygiene false in
local notation "Method" => (Pair).method

variable (spelling : NamesAtBeta (Token := Token) Expanded Pair)

set_option hygiene false in
local notation "Variables" => variables current.stage Expanded Pair spelling

variable (entries : List (Option (Closure (Joined) (Variables)))) (occurrence : Occurrence Registry)
  (position : Position Method (.refl occurrence.raw))
  (chosen : CallAt current printing initial locations requests profiles parent spelling entries child occurrence
    (.descend position .reflPoint))

set_option hygiene false in
local notation "ChildScope" => (profiles child).1.val.1

set_option hygiene false in
local notation "Adapter" => SignatureCompleteSignature.termAdapter environment.localCompiler.identity external

set_option hygiene false in
local notation "Follow" => followWithOutput Registry environment external full supplier Adapter output (profiles parent.val).1.val.1

include chosen in
/-- The reflection and its selected child are read in the exact same
    lexical state at their original relative positions. -/
theorem refl_scope_exact : Follow position = some (ChildScope) := by
  have entered := CallAt.scope_exact current printing initial locations requests profiles parent spelling entries child occurrence
    (.descend position .reflPoint) chosen
  rw [followWithOutput] at entered
  cases found : Follow position with
  | none => rw [found] at entered; cases entered
  | some lexical =>
    have same : some lexical = some (ChildScope) := by simpa only [found, Option.bind_some, stepWithOutput] using entered
    exact same

variable {freeDomains : Signature.Domains (Joined).signature}
  (freeEnvironment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} freeDomains (Free))
  (valuation : ((Joined).signature.head (Allocated.appendedOp Expanded (Before) (Pair).beta)).inputs.scope.Env (Carrier))
  (bindings : Bindings (Joined) (Variables) freeEnvironment external (ChildScope).context valuation entries (ChildScope).locals)
  (observes : ∀ {i d} (core : Synthesized (ChildScope).context) {cube : (current.carrier.carrier i).At d},
    (environment.host (ChildScope).context).operand core cube →
      (freeEnvironment.host (ChildScope).context).operand core (((Unit).component i).apply cube))

set_option hygiene false in
local notation "Body" => chosen.symbolic current printing initial locations requests profiles parent spelling entries child occurrence
  (.descend position .reflPoint)

set_option hygiene false in
local notation "Native" => SignatureCompleteTerms.elaborateWithOutput Registry environment external full supplier Adapter output
  (ChildScope).context (ChildScope).locals

include bindings observes in
theorem reflection_evaluates : DemandTerm.Eval (Free) valuation ((Body).refl.code.lower C) Reflected :=
  Symbolic.refl_evaluates (Free) valuation Body
    (CallAt.evaluates_in_free current printing initial locations requests profiles parent spelling entries child occurrence
      (.descend position .reflPoint) chosen providesAll installed freeEnvironment valuation bindings observes)

variable (reflexivity : ∀ {i d} (core proof : Synthesized (ChildScope).context) (cube : ((Carrier).carrier i).At d),
    (freeEnvironment.host (ChildScope).context).operand core cube → Binding.reflectReflexivity core = some proof →
      (freeEnvironment.host (ChildScope).context).operand proof (((Carrier).carrier i).restrict cube CubeSub.weaken))

include chosen reflexivity in
theorem reflection_denotes {result : Value (ChildScope).context}
    (checked : Native (.refl occurrence.raw) = some result)
    (chart : Denotes (Joined) freeEnvironment (profiles child).1.val.2.lexicalValue PointCube) :
    Denotes (Joined) freeEnvironment result Reflected := by
  obtain ⟨core, erased, observed⟩ := chart
  have source := CallAt.native_exact current printing initial locations requests profiles parent spelling entries child occurrence
    (.descend position .reflPoint) chosen
  rw [SignatureCompleteTerms.elaborateWithOutput, source, Option.bind_some] at checked
  change (Value.eraseCore (profiles child).1.val.2.lexicalValue).bind
    (fun core => (Binding.reflectReflexivity core).map Value.core) = some result at checked
  rw [erased, Option.bind_some] at checked
  obtain ⟨proof, reflected, exactResult⟩ := Option.map_eq_some_iff.mp checked
  exact ⟨proof, exactResult ▸ rfl, reflexivity core proof PointCube observed reflected⟩

include bindings observes reflexivity in
/-- The original native reflection denotes the weakened full cube of
    the installed child, and the symbolic refl computes that same cube. -/
theorem reflects_in_free {result : Value (ChildScope).context}
    (checked : Native (.refl occurrence.raw) = some result)
    (chart : Denotes (Joined) freeEnvironment (profiles child).1.val.2.lexicalValue PointCube) :
    Realizes (Joined) (Variables) freeEnvironment (ChildScope).context valuation (Body).refl result := by
  exact ⟨Reflected, reflection_evaluates current printing initial locations requests profiles providesAll installed child
    parent spelling entries occurrence position chosen freeEnvironment valuation bindings observes,
    reflection_denotes current printing initial locations requests profiles providesAll installed child
      parent spelling entries occurrence position chosen freeEnvironment reflexivity checked chart⟩

include bindings observes in
/-- Both signed faces read the original installed child cube. -/
theorem reflection_signed (side : Bool) :
    (ResultCarrier).restrict Reflected (CubeSub.close side) = PointCube ∧
    DemandTerm.Eval (Free) valuation (((Body).refl.restrict (CubeSub.close side)).code.lower C) PointCube := by
  have equation := restrict_weaken_close (ResultCarrier) (PointCube) side
  have evaluated := reflection_evaluates current printing initial locations requests profiles providesAll installed child
    parent spelling entries occurrence position chosen freeEnvironment valuation bindings observes
  exact ⟨equation, equation ▸ DemandTerm.Eval.restrict (CubeSub.close side) evaluated⟩

include bindings observes in
/-- A mixed substitution lifts past the new reflexivity dimension and
    acts on the same installed point. -/
theorem reflection_mixed {e : Nat} (sub : CubeSub (ChildHead).cube e) :
    (ResultCarrier).restrict Reflected sub.lift = (ResultCarrier).restrict ((ResultCarrier).restrict PointCube sub) CubeSub.weaken ∧
    DemandTerm.Eval (Free) valuation (((Body).refl.restrict sub.lift).code.lower C)
      ((ResultCarrier).restrict ((ResultCarrier).restrict PointCube sub) CubeSub.weaken) := by
  have equation := restrict_weaken_lift (ResultCarrier) (PointCube) sub
  have evaluated := reflection_evaluates current printing initial locations requests profiles providesAll installed child
    parent spelling entries occurrence position chosen freeEnvironment valuation bindings observes
  exact ⟨equation, equation ▸ DemandTerm.Eval.restrict sub.lift evaluated⟩

end LocatedReflection

section SourceCube

set_option hygiene false in
local notation "SiteAt" => (Sites) child

set_option hygiene false in
local notation "DeclaredCarrier" => (Carrier).carrier (SiteAt).resultSort

set_option hygiene false in
local notation "Observed" => installed.observedOutput current.rows (.inl child) PUnit.unit

/-- Restrict the actual child's full observed row and then add the
    reflexivity dimension. A beta child already lifts once itself. -/
theorem observed_reflection_mixed {e : Nat} (sub : CubeSub (SiteAt).parameter.1 e) :
    (DeclaredCarrier).restrict ((DeclaredCarrier).restrict (Observed) CubeSub.weaken)
      (ReadingWithOutput.occurrenceSub (SiteAt).source sub).lift =
    (DeclaredCarrier).restrict (((Unit).component (SiteAt).resultSort).apply
      ((installed.selected (.inl child)).evaluate ((Runtime).interpretation (.inl child) (installed.selected (.inl child)))
        ((SiteAt).context.restrict ((Runtime).point (.inl child) PUnit.unit) sub))) CubeSub.weaken := by
  exact (restrict_weaken_lift (DeclaredCarrier) (Observed) (ReadingWithOutput.occurrenceSub (SiteAt).source sub)).trans
    (congrArg (fun value => (DeclaredCarrier).restrict value CubeSub.weaken)
      (installed.observedOutput_restrict current.rows (.inl child) PUnit.unit sub))

/-- Closing the added reflexivity dimension recovers the entire child
    cube, including both faces when the child itself is beta. -/
theorem observed_reflection_signed (side : Bool) :
    (DeclaredCarrier).restrict ((DeclaredCarrier).restrict (Observed) CubeSub.weaken) (CubeSub.close side) = Observed :=
  restrict_weaken_close (DeclaredCarrier) (Observed) side

end SourceCube

end

end NatCubical.Glue.Sections.SignatureLocatedReflFreeReplay
