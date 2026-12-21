import CubicalNativeScopedOrdinaryNormalization

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.ScopedPathApplication

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)
open GeneratedFormation (Names Resolver Certificate certify certify_complete)
open DependentPaths (Ambient Endpoints BoundaryMatches Interval line computedEndpoints siteMap endpointSite endpointPosition)
open NativeCutProof (ComputedPathBeta DeclaredPathRoot computedPathRedex computedPathCut declaredPathRedex)
open NativeCutProof.NatNormalization
open FiniteOrdinaryNormalization (Execution)
open SimpleFunctions (ReductionPath)
open BoundSides (Dimension)
open ExtendedHeadDecision (GuardBasis)

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {A : Small c} {a : Section A}
variable {names : Names} (forms : Resolver names)

private def pathFields : GeneratedFormation.Packed → Option (GeneratedFormation.Packed × GeneratedFormation.Payload)
  | ⟨_, ⟨_, .path family namedLine⟩⟩ =>
    some (GeneratedFormation.pack family, .path namedLine)
  | _ => none

/-- The original introduction, including every declared endpoint proof
    at its own written fibre. -/
inductive Introduction (scope : Telescope c n) where
  | computed {ambient : Ambient c} {value : Section ambient}
      (body : NativeJudgement false scope.dimension value)
  | declared {ambient : Ambient c} {value : Section ambient} {ends : Endpoints ambient}
      (boundary : ∀ side, NativeJudgement false scope (ends side))
      (body : NativeJudgement false scope.dimension value) (checked : BoundaryMatches value ends)

abbrev Introduction.operand : Introduction scope → NativeCutProof scope
  | .computed body => pack (.path body.allowCuts)
  | .declared boundary body checked => pack (.pathAt (fun side => (boundary side).allowCuts) body.allowCuts checked)

/-- Retain only cut-free introduction premises, using the existing
    syntactic cut-count test on the actual operand and endpoints. -/
def readIntroduction : {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} →
    {A : Small c} → {a : Section A} → (proof : NativeJudgement true scope a) →
    Option {read : Introduction scope // read.operand = pack proof}
  | _, _, _, _, _, .path body => do
    let clean ← AutomaticOrdinary.cutFree body
    return ⟨.computed clean.val, congrArg (fun p => pack (.path p)) clean.property⟩
  | _, _, scope, _, _, .pathAt (ends := declaredEnds) boundary body checked => do
    let clean ← AutomaticOrdinary.cutFree body
    let lower ← AutomaticOrdinary.cutFree (boundary false)
    let upper ← AutomaticOrdinary.cutFree (boundary true)
    let ends : ∀ side, NativeJudgement false scope (declaredEnds side) := fun side => match side with
      | false => lower.val
      | true => upper.val
    have same : (fun side => (ends side).allowCuts) = boundary := by
      funext side
      cases side
      · exact lower.property
      · exact upper.property
    return ⟨.declared ends clean.val checked, by
      change pack (.pathAt (fun side => (ends side).allowCuts) clean.val.allowCuts checked) =
        pack (.pathAt boundary body checked)
      rw [same, clean.property]⟩
  | _, _, _, _, _, _ => none

private theorem read_computed {ambient : Ambient c} {value : Section ambient}
    (body : NativeJudgement false scope.dimension value) :
    readIntroduction (.path body.allowCuts) = some ⟨.computed body, rfl⟩ := by
  simp only [readIntroduction, AutomaticOrdinary.cutFree_replays, Option.bind_eq_bind, Option.bind_some]
  rfl

private theorem read_declared {ambient : Ambient c} {value : Section ambient} {ends : Endpoints ambient}
    (boundary : ∀ side, NativeJudgement false scope (ends side))
    (body : NativeJudgement false scope.dimension value) (checked : BoundaryMatches value ends) :
    readIntroduction (.pathAt (fun side => (boundary side).allowCuts) body.allowCuts checked) =
      some ⟨.declared boundary body checked, rfl⟩ := by
  simp only [readIntroduction, AutomaticOrdinary.cutFree_replays, Option.bind_eq_bind, Option.bind_some]
  apply congrArg some
  apply Subtype.ext
  congr
  funext side
  cases side <;> rfl

private theorem allowCuts_form (proof : NativeJudgement false scope a) :
    proof.allowCuts.formation = proof.formation := by
  rw [← proof.allowCuts.eliminate_formation, NativeJudgement.allowCuts_eliminate]

/-- An exact native redex recognized on the original applied line and
    the original coordinate. -/
inductive Head : NativeCutProof scope → Type 1 where
  | computed {ambient : Ambient c} {value : Section ambient}
      (body : NativeJudgement false scope.dimension value) (position : Map c Interval) :
      Head (computedPathRedex body position)
  | declared {ambient : Ambient c} {value : Section ambient} {ends : Endpoints ambient}
      (boundary : ∀ side, NativeJudgement false scope (ends side))
      (body : NativeJudgement false scope.dimension value) (checked : BoundaryMatches value ends)
      (position : Map c Interval) :
      Head (declaredPathRedex boundary body checked position)

private def applyOperand {old : Presheaf.{0}} {family : Small old} (form : Derivation old family)
    (chosen : PathLine c family.family.projection) {path : Section (chosen.fibrant family.kan)}
    (operand : NativeJudgement true scope path) (position : Map c Interval)
    {intro : Introduction scope} (sameOperand : intro.operand = pack operand)
    (sameFormation : GeneratedFormation.pack (.path form chosen) =
      GeneratedFormation.pack intro.operand.proof.formation) :
    Head (pack (.pathApply form chosen operand position)) := by
  cases intro with
  | computed body =>
    rename_i ambient value
    have keys := congrArg pathFields sameFormation
    change some (GeneratedFormation.pack form, GeneratedFormation.Payload.path chosen) =
      some (GeneratedFormation.pack body.allowCuts.formation, GeneratedFormation.Payload.path (line (computedEndpoints value))) at keys
    have fields := Option.some.inj keys
    obtain ⟨baseEq, _, familyEq, lineEq⟩ := GeneratedFormation.Payload.path.inj (congrArg Prod.snd fields)
    subst old
    have sameFamily : family = ambient := eq_of_heq familyEq
    subst family
    have sameLine : chosen = line (computedEndpoints value) := eq_of_heq lineEq
    subst chosen
    have sameForm : form = body.formation := by
      have expected := eq_of_heq (Sigma.mk.inj (congrArg Prod.fst fields)).2
      exact (eq_of_heq (ExpectedType.mk.inj expected).2).trans (allowCuts_form body)
    subst form
    have data := NativeCutProof.mk.inj sameOperand
    have samePath : DependentPaths.abstract value = path := eq_of_heq data.2.1
    subst path
    have sameProof : NativeJudgement.path body.allowCuts = operand := eq_of_heq data.2.2
    subst operand
    exact .computed body position
  | declared boundary body checked =>
    rename_i ambient value ends
    have keys := congrArg pathFields sameFormation
    change some (GeneratedFormation.pack form, GeneratedFormation.Payload.path chosen) =
      some (GeneratedFormation.pack body.allowCuts.formation, GeneratedFormation.Payload.path (line ends)) at keys
    have fields := Option.some.inj keys
    obtain ⟨baseEq, _, familyEq, lineEq⟩ := GeneratedFormation.Payload.path.inj (congrArg Prod.snd fields)
    subst old
    have sameFamily : family = ambient := eq_of_heq familyEq
    subst family
    have sameLine : chosen = line ends := eq_of_heq lineEq
    subst chosen
    have sameForm : form = body.formation := by
      have expected := eq_of_heq (Sigma.mk.inj (congrArg Prod.fst fields)).2
      exact (eq_of_heq (ExpectedType.mk.inj expected).2).trans (allowCuts_form body)
    subst form
    have data := NativeCutProof.mk.inj sameOperand
    have samePath : DependentPaths.abstractAt value ends checked = path := eq_of_heq data.2.1
    subst path
    have sameProof : NativeJudgement.pathAt (fun side => (boundary side).allowCuts) body.allowCuts checked = operand :=
      eq_of_heq data.2.2
    subst operand
    exact .declared boundary body checked position

/-- Compare the actual checked dependent Path formations using their
    named structural descriptors. In particular, the original line is
    compared before the cut is allowed. -/
def expose : {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} →
    {A : Small c} → {a : Section A} → (proof : NativeJudgement true scope a) → Option (Head (pack proof))
  | _, _, _, _, _, .pathApply form chosen operand position => do
    let intro ← readIntroduction operand
    let applying ← certify forms (.path form chosen)
    let introduced ← certify forms intro.val.operand.proof.formation
    if agrees : applying.compare introduced = true then
      some (applyOperand form chosen operand position intro.property ((applying.compare_iff introduced).mp agrees))
    else none
  | _, _, _, _, _, _ => none

set_option allowUnsafeReducibility true in
attribute [local reducible] pack

/-- Every registered canonical computed introduction is recognized at
    its exact application proof. -/
theorem expose_computed {ambient : Ambient c} {value : Section ambient}
    (body : NativeJudgement false scope.dimension value) (position : Map c Interval)
    (complete : forms.Complete) (named : Certificate names (.path body.formation (line (computedEndpoints value)))) :
    (expose forms (computedPathRedex body position).proof).isSome = true := by
  obtain ⟨key, found⟩ := Option.isSome_iff_exists.mp (certify_complete forms complete named)
  simp only [computedPathRedex, expose, read_computed, Option.bind_eq_bind, Option.bind_some]
  have sameForm : (Introduction.computed body).operand.proof.formation =
      .path body.formation (line (computedEndpoints value)) := by
    change Derivation.path body.allowCuts.formation (line (computedEndpoints value)) =
      .path body.formation (line (computedEndpoints value))
    rw [allowCuts_form]
  obtain ⟨introduced, ready⟩ := Option.isSome_iff_exists.mp (certify_complete forms complete (sameForm.symm ▸ named))
  rw [found, ready]
  simp only [Option.bind_some]
  split
  · rfl
  · rename_i refused
    exact (refused ((key.compare_iff introduced).mpr (congrArg GeneratedFormation.pack sameForm.symm))).elim

/-- A registered declared introduction is recognized at an arbitrary
    original position, before testing whether it is an endpoint. -/
theorem expose_declared {ambient : Ambient c} {value : Section ambient} {ends : Endpoints ambient}
    (boundary : ∀ side, NativeJudgement false scope (ends side))
    (body : NativeJudgement false scope.dimension value) (checked : BoundaryMatches value ends) (position : Map c Interval)
    (complete : forms.Complete) (named : Certificate names (.path body.formation (line ends))) :
    (expose forms (declaredPathRedex boundary body checked position).proof).isSome = true := by
  obtain ⟨key, found⟩ := Option.isSome_iff_exists.mp (certify_complete forms complete named)
  simp only [declaredPathRedex, expose, read_declared, Option.bind_eq_bind, Option.bind_some]
  have sameForm : (Introduction.declared boundary body checked).operand.proof.formation =
      .path body.formation (line ends) := by
    change Derivation.path body.allowCuts.formation (line ends) = .path body.formation (line ends)
    rw [allowCuts_form]
  obtain ⟨introduced, ready⟩ := Option.isSome_iff_exists.mp (certify_complete forms complete (sameForm.symm ▸ named))
  rw [found, ready]
  simp only [Option.bind_some]
  split
  · rfl
  · rename_i refused
    exact (refused ((key.compare_iff introduced).mpr (congrArg GeneratedFormation.pack sameForm.symm))).elim

private theorem included {first next : NativeCutProof scope} (step : NativeCutProof.ContextualBoundaryComputation first next) :
    Integrated.Exact first next :=
  .inl (.inl (step.imp id (fun step => step.weakenRoots (larger := Rebuilt.exactRoots) (fun edge => .inl (.inl edge)))))

theorem computed_exact {first next : NativeCutProof scope} (move : ComputedPathBeta first next) :
    Integrated.Exact first next :=
  included (NativeCutProof.boundaryComputation_of_principal
    (NativeCutProof.OrdinaryPathComputation.contextual (.inl (.inr move))).principal)

theorem declared_exact {first next : NativeCutProof scope} (move : DeclaredPathRoot first next) :
    Integrated.Exact first next :=
  included (NativeCutProof.boundaryComputation_of_principal move.contextual)

def Head.betaTarget {source : NativeCutProof scope} : Head source → NativeCutProof scope
  | .computed body position => computedPathCut body (MixedSubstitution.Code.factor _ (siteMap position))
  | .declared _ body _ position => computedPathCut body (MixedSubstitution.Code.factor _ (siteMap position))

theorem Head.betaStep {source : NativeCutProof scope} (head : Head source) :
    Integrated.Exact source head.betaTarget := by
  cases head with
  | computed body position => exact computed_exact (.contract body position (MixedSubstitution.Code.factor _ (siteMap position)))
  | declared boundary body checked position =>
    exact declared_exact (.beta boundary body checked position (MixedSubstitution.Code.factor _ (siteMap position)))

def Head.beta {source : NativeCutProof scope} (head : Head source) : Execution source.proof :=
  (Execution.ofPath (.single head.betaStep)).val

theorem Head.beta_reads {source : NativeCutProof scope} (head : Head source) :
    pack head.beta.reduct = head.betaTarget :=
  (Execution.ofPath (.single head.betaStep)).property

/-- Automatic Path beta at either literal introduction, with the actual
    dependent coordinate substitution recorded in the exact trace. -/
def selectBeta (source : NativeCutProof scope) : Option (Execution source.proof) :=
  (expose forms source.proof).map Head.beta

private theorem different {source target : NativeCutProof scope} (step : Integrated.Exact source target) :
    source ≠ target := by
  intro same
  subst target
  have terminating := Integrated.exact_stronglyNormalizing.apply source
  induction terminating with
  | intro current _ descend => exact descend current step step

/-- Read direct Path beta at the actual residual premise, allowing the
    existing scheduler to locate and lift it under native proof frames. -/
def hints : ResidualReceiptDiscovery.Hints := fun proof =>
  (expose forms proof).map fun head =>
    CertifiedResidualReplay.PrefixReceipt.ofPacked (.single head.betaStep) (different head.betaStep)

theorem hints_ready_iff (proof : NativeJudgement true scope a) :
    ResidualReceiptDiscovery.ready (hints forms) proof ↔ (expose forms proof).isSome = true := by
  unfold ResidualReceiptDiscovery.ready hints
  rw [Option.isSome_map]

/-- Evidence that the original scoped dimension expression denotes
    the actual coordinate of the native application. -/
structure Coordinate (scope : Telescope c n) (position : Map c Interval) where
  basis : GuardBasis scope
  expression : Dimension scope.dimensionCount
  reads : DependentPaths.scopedPosition scope expression = position

def Head.position {source : NativeCutProof scope} : Head source → Map c Interval
  | .computed _ position => position
  | .declared _ _ _ position => position

/-- A selected head move before any scoped continuation. -/
structure Selected (source : NativeCutProof scope) where
  target : NativeCutProof scope
  step : Integrated.Exact source target

def Selected.execution {source : NativeCutProof scope} (move : Selected source) : Execution source.proof :=
  (Execution.ofPath (.single move.step)).val

theorem Selected.execution_reads {source : NativeCutProof scope} (move : Selected source) :
    pack move.execution.reduct = move.target :=
  (Execution.ofPath (.single move.step)).property

variable {ambient : Ambient c} {value : Section ambient} {ends : Endpoints ambient}

private def endpointMove (boundary : ∀ side, NativeJudgement false scope (ends side))
    (body : NativeJudgement false scope.dimension value) (checked : BoundaryMatches value ends)
    (side : Bool) {position : Map c Interval}
    (atEndpoint : position = endpointPosition c side)
    (selected : (boundary side).formation = .pull body.formation (endpointSite c side)) :
    Selected (declaredPathRedex boundary body checked position) where
  target := pack (boundary side).allowCuts
  step := by
    rw [atEndpoint]
    exact declared_exact (.endpoint boundary body checked side selected)

/-- Test the specified side at the actual original coordinate and
    compare the original retained endpoint formation against the
    dependent pull of the body formation. -/
def selectSide (boundary : ∀ side, NativeJudgement false scope (ends side))
    (body : NativeJudgement false scope.dimension value) (checked : BoundaryMatches value ends)
    {position : Map c Interval} (coordinate : Coordinate scope position) (side : Bool) :
    Option (Selected (declaredPathRedex boundary body checked position)) :=
  if signed : MixedPathEndpoint.endpointTest coordinate.basis coordinate.expression side = true then do
    let actual ← certify forms (boundary side).formation
    let required ← certify forms (.pull body.formation (endpointSite c side))
    match actual.decideFormation required with
    | isFalse _ => none
    | isTrue agrees =>
      let endpoint := (MixedPathEndpoint.endpointTest_exact coordinate.basis coordinate.expression side).mp signed
      some (endpointMove boundary body checked side (coordinate.reads.symm.trans endpoint) agrees)
  else none

theorem selectSide_complete (boundary : ∀ side, NativeJudgement false scope (ends side))
    (body : NativeJudgement false scope.dimension value) (checked : BoundaryMatches value ends)
    {position : Map c Interval} (coordinate : Coordinate scope position) (side : Bool)
    (complete : forms.Complete) (atEndpoint : position = endpointPosition c side)
    (named : Certificate names ((boundary side).formation))
    (agrees : (boundary side).formation = .pull body.formation (endpointSite c side)) :
    ∃ move, selectSide forms boundary body checked coordinate side = some move ∧
      move.target = pack (boundary side).allowCuts := by
  have tested := (MixedPathEndpoint.endpointTest_exact coordinate.basis coordinate.expression side).mpr
    (coordinate.reads.trans atEndpoint)
  obtain ⟨actual, retained⟩ := Option.isSome_iff_exists.mp (certify_complete forms complete named)
  obtain ⟨required, declared⟩ :=
    Option.isSome_iff_exists.mp (certify_complete forms complete (agrees ▸ named))
  unfold selectSide
  rw [dite_eq_left tested, retained]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [declared]
  simp only [Option.bind_some]
  split
  · rename_i refused _
    exact (refused agrees).elim
  · exact ⟨_, rfl, rfl⟩

def Head.select {source : NativeCutProof scope} : (head : Head source) →
    Option (Coordinate scope head.position) → Selected source
  | .computed body position, _ =>
    ⟨(Head.computed body position).betaTarget, (Head.computed body position).betaStep⟩
  | .declared boundary body checked position, coordinate =>
    let beta : Selected (declaredPathRedex boundary body checked position) :=
      ⟨(Head.declared boundary body checked position).betaTarget, (Head.declared boundary body checked position).betaStep⟩
    match coordinate with
    | none => beta
    | some coordinate =>
      ((selectSide forms boundary body checked coordinate false).orElse fun _ =>
        selectSide forms boundary body checked coordinate true).getD beta

/-- Positions may retain source coordinates for the signed endpoint
    test. Direct beta is still available on an arbitrary original map. -/
abbrev PositionLookup (scope : Telescope c n) :=
  (position : Map c Interval) → Option (Coordinate scope position)

def find (coordinate : PositionLookup scope) (source : NativeCutProof scope) : Option (Selected source) :=
  (expose forms source.proof).map fun head => head.select forms (coordinate head.position)

/-- Continue a checked principal choice with the ordinary scoped
    evaluator at its actual dependent reduct. -/
def follow {source : NativeCutProof scope} (selected : Selected source) : Option (Execution source.proof) := do
  let step := selected.execution
  let after ← ScopedOrdinaryNormalization.execute forms (pack step.reduct)
  return step.thenDo after

/-- Normalize the selected actual reduct using the scoped evaluator.
    Recognition itself is executable and adds no fuel parameter. -/
def execute (coordinate : PositionLookup scope) (source : NativeCutProof scope) : Option (Execution source.proof) :=
  (find forms coordinate source).bind (follow forms)

private theorem transfer {first next target : NativeCutProof scope} (same : first = next)
    (after : ∃ run, ScopedOrdinaryNormalization.execute forms next = some run ∧ pack run.reduct = target) :
    ∃ run, ScopedOrdinaryNormalization.execute forms first = some run ∧ pack run.reduct = target := by
  cases same
  exact after

theorem follow_complete (complete : forms.Complete) {source target : NativeCutProof scope}
    (selected : Selected source) (plan : ScopedOrdinaryNormalization.Plan names selected.target.proof target) :
    ∃ result, follow forms selected = some result ∧ pack result.reduct = target := by
  have after : ∃ run, ScopedOrdinaryNormalization.execute forms selected.target = some run ∧
      pack run.reduct = target := by
    have accepts := ScopedOrdinaryNormalization.execute_complete forms complete plan
    have eta : pack selected.target.proof = selected.target := by cases selected.target; rfl
    rw [eta] at accepts
    exact accepts
  obtain ⟨run, found, same⟩ := transfer forms selected.execution_reads after
  unfold follow
  dsimp only
  rw [found]
  exact ⟨_, rfl, same⟩

theorem execute_complete (coordinate : PositionLookup scope) (complete : forms.Complete)
    {source target : NativeCutProof scope} {selected : Selected source}
    (choice : find forms coordinate source = some selected)
    (plan : ScopedOrdinaryNormalization.Plan names selected.target.proof target) :
    ∃ result, execute forms coordinate source = some result ∧ pack result.reduct = target := by
  obtain ⟨result, found, same⟩ := follow_complete forms complete selected plan
  exact ⟨result, by simp only [execute, choice, Option.bind_some, found], same⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.ScopedPathApplication
