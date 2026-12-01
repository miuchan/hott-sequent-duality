import CubicalLexicalDirectCertifiedScriptAnnotations

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open SimpleFunctions (ReductionPath)

variable {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}
variable {host : Host}

/-- Local preservation need only be established at a written
annotation occurrence that actually has a checking derivation. -/
def AnnotationPreservesAcceptedReading (host : Host) : Prop :=
  ∀ {localContext : Presheaf.{0}} {n : Nat} {localScope : Telescope localContext n}
    {localDecls : VariableDeclarations localScope} {first next : CutSource localScope localDecls} {reading},
    Derives host first reading → AnnotationRoot first next → observe host first = observe host next

theorem ContextStep.certifyAnnotationOccurrences {first next : CutSource scope decls} {reading : SurfaceReading scope}
    (preserves : AnnotationPreservesAcceptedReading host) (accepted : Derives host first reading)
    (step : ContextStep (scriptComputationWithEndpointAndFrameRepairs host) first next) :
    ContextStep (checkedScriptComputations host) first next := by
  apply step.weakenRootsOnChecked _ accepted
  rintro _ _ _ _ _ _ _ actual (ordinary | raw)
  · exact .inl ordinary
  · exact .inr ((certifiedAnnotation_iff_observe actual).mpr ⟨raw, preserves actual raw⟩)

def ScriptClassAccepted (host : Host) (state : ScriptClass scope decls) : Prop :=
  ∃ written reading, scriptClass written = state ∧ Derives host written reading

theorem ScriptClassAccepted.representative {state : ScriptClass scope decls}
    (accepted : ScriptClassAccepted host state) {term : CutSource scope decls} (same : scriptClass term = state) :
    ∃ reading, Derives host term reading := by
  obtain ⟨written, reading, starts, checked⟩ := accepted
  have scripts := Quotient.exact (s := scriptSetoid scope decls) (starts.trans same.symm)
  exact ⟨reading, scripts.recheck checked⟩

theorem QuotientScriptStep.certifyAnnotationOccurrences {first next : ScriptClass scope decls}
    (preserves : AnnotationPreservesAcceptedReading host) (accepted : ScriptClassAccepted host first)
    (step : QuotientScriptStep (scriptComputationWithEndpointAndFrameRepairs host) first next) :
    QuotientScriptStep (checkedScriptComputations host) first next := by
  obtain ⟨written, target, moved, starts, ends⟩ := step
  obtain ⟨_, checked⟩ := accepted.representative starts
  exact ⟨written, target, moved.certifyAnnotationOccurrences preserves checked, starts, ends⟩

theorem QuotientScriptStep.checkedAnnotations_preserve_acceptance {first next : ScriptClass scope decls}
    (step : QuotientScriptStep (checkedScriptComputations host) first next)
    (accepted : ScriptClassAccepted host first) : ScriptClassAccepted host next := by
  obtain ⟨written, target, moved, starts, ends⟩ := step
  obtain ⟨_, checked⟩ := accepted.representative starts
  obtain ⟨_, transported, _⟩ := (moved.toEquality (checkedScriptComputations_sound host)).transport checked
  exact ⟨target, _, ends, transported⟩

/-- If the host validates raw annotation at accepted occurrences,
certifying it leaves every directed path from a checked input intact. -/
theorem checkedScript_path_iff_from_accepted (preserves : AnnotationPreservesAcceptedReading host)
    {first next : ScriptClass scope decls} (accepted : ScriptClassAccepted host first) :
    ReductionPath (QuotientScriptStep (scriptComputationWithEndpointAndFrameRepairs host)) first next ↔
    ReductionPath (QuotientScriptStep (checkedScriptComputations host)) first next := by
  constructor
  · intro path
    induction path with
    | refl => exact .refl _
    | more edge _ ih =>
      have checked := edge.certifyAnnotationOccurrences preserves accepted
      exact .more checked (ih (checked.checkedAnnotations_preserve_acceptance accepted))
  · intro path
    exact path.lift id (fun step => .single (QuotientScriptStep.weakenRoots checkedScriptComputations_into_repaired step))

abbrev AcceptedScriptClass (host : Host) (scope : Telescope context count) (decls : VariableDeclarations scope) :=
  { value : ScriptClass scope decls // ScriptClassAccepted host value }

def AcceptedScriptClassConversion (host : Host) (rule : RootRelation)
    (first next : AcceptedScriptClass host scope decls) : Prop :=
  ReductionPath (fun a b : AcceptedScriptClass host scope decls =>
    QuotientScriptStep rule a.val b.val ∨ QuotientScriptStep rule b.val a.val) first next

/-- The same reflection covers both directions of every zigzag of
accepted classes. In the backward case the actual source is the
next vertex of the zigzag. -/
theorem checkedScript_conversion_iff_between_accepted (preserves : AnnotationPreservesAcceptedReading host)
    (first next : AcceptedScriptClass host scope decls) :
    AcceptedScriptClassConversion host (scriptComputationWithEndpointAndFrameRepairs host) first next ↔
    AcceptedScriptClassConversion host (checkedScriptComputations host) first next := by
  constructor
  · intro path
    apply path.lift id
    intro a b move
    exact .single (move.imp (fun step => step.certifyAnnotationOccurrences preserves a.property)
      (fun step => step.certifyAnnotationOccurrences preserves b.property))
  · intro path
    apply path.lift id
    intro a b move
    exact .single (move.imp (fun step => QuotientScriptStep.weakenRoots checkedScriptComputations_into_repaired step)
      (fun step => QuotientScriptStep.weakenRoots checkedScriptComputations_into_repaired step))

/-- Reach a terminal script class by a checked source reduction.
The representative still checks at the same complete reading.
Existence uses well-foundedness, independently of confluence. -/
theorem soundScript_reaches_normal_preserving {rule : RootRelation}
    (sound : RootSound rule host) (replay : RootScriptReplay rule)
    (terminates : WellFounded (fun next first : ScriptClass scope decls => QuotientScriptStep rule first next))
    {first : CutSource scope decls} {reading : SurfaceReading scope}
    (accepted : Derives host first reading) :
    ∃ terminal after, ContextSteps rule first terminal ∧
      Derives host terminal after ∧ reading.inferredMember = after.inferredMember ∧
      ∀ candidate, ¬ QuotientScriptStep rule (scriptClass terminal) candidate := by
  classical
  have finishes (start : ScriptClass scope decls) :
      ∃ final, ReductionPath (QuotientScriptStep rule) start final ∧
        ∀ next, ¬ QuotientScriptStep rule final next := by
    apply terminates.induction start
    intro current smaller
    by_cases continues : ∃ next, QuotientScriptStep rule current next
    · obtain ⟨next, edge⟩ := continues
      obtain ⟨last, path, stable⟩ := smaller next edge
      exact ⟨last, .more edge path, stable⟩
    · exact ⟨current, .refl _, fun next edge => continues ⟨next, edge⟩⟩
  obtain ⟨last, path, stable⟩ := finishes (scriptClass first)
  obtain ⟨term, reduced, exactClass⟩ :=
    QuotientScriptStep.pathAtRepresentative replay path rfl
  obtain ⟨after, acceptedAfter, readEq⟩ := (reduced.toEquality sound).transport accepted
  exact ⟨term, after, reduced, acceptedAfter, readEq, fun candidate move => stable candidate (exactClass ▸ move)⟩

theorem checkedScript_reaches_normal_preserving {first : CutSource scope decls} {reading : SurfaceReading scope}
    (accepted : Derives host first reading) :
    ∃ terminal after, ContextSteps (checkedScriptComputations host) first terminal ∧
      Derives host terminal after ∧ reading.inferredMember = after.inferredMember ∧
      ∀ candidate, ¬ QuotientScriptStep (checkedScriptComputations host) (scriptClass terminal) candidate :=
  soundScript_reaches_normal_preserving (checkedScriptComputations_sound host) (checkedScriptComputations_replay host)
    (checkedScriptComputations_stronglyNormalizing host) accepted

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
