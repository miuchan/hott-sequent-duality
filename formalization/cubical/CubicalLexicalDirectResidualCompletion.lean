import CubicalLexicalDirectPrincipalSelectionConservativity
import CubicalLexicalDirectSelectedEndpointRepairObstruction
import CubicalLexicalDirectCanonicalEqualityTransport
import CubicalCertifiedPeakCompletion

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open SimpleFunctions (ReductionJoin ReductionPath)

open CertifiedPeakCompletion (Trace)

variable {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}
variable {host : Host}

theorem ScriptClassConversion.observe_eq {rule : RootRelation} {first next : ScriptClass scope decls}
    (conversion : ScriptClassConversion rule first next) (sound : RootSound rule host) :
    observeScriptClass host first = observeScriptClass host next := by
  have step {a b : ScriptClass scope decls} (move : QuotientScriptStep rule a b) :
      observeScriptClass host a = observeScriptClass host b := by
    obtain ⟨_, _, written, rfl, rfl⟩ := move
    simpa only [observeScriptClass_written] using (written.toEquality sound).observe_eq
  induction conversion with
  | refl => rfl
  | more move _ rest => exact (move.elim step (fun reversed => (step reversed).symm)).trans rest

namespace PrincipalSelectionProfile

variable (profile : PrincipalSelectionProfile host) (extra : RootRelation)

/-- Residuals inherit an actual shared checked source. In particular
they can use different literal formations or inhabitants of a wall. -/
def selectedResidual {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {ds : VariableDeclarations s}
    (chosen alternative : CutSource s ds) : Prop :=
  ∃ actual, profile.selectedMoves actual chosen ∧ profile.root.moves actual alternative

def withPrincipalResiduals : RootRelation :=
  ⟨fun first next => (profile.selectedWith extra).moves first next ∨ profile.selectedResidual first next⟩

private theorem selected_is_admitted {first next : CutSource scope decls} (selected : profile.selectedMoves first next) :
    profile.root.moves first next := by
  obtain ⟨chosen, _, rfl⟩ := Option.map_eq_some_iff.mp selected
  exact chosen.property

theorem principalResiduals_sound (sound : RootSound extra host) : RootSound (profile.withPrincipalResiduals extra) host := by
  intro _ _ _ _ _ _ step
  rcases step with (chosen | retained) | ⟨_, chosen, other⟩
  · exact profile.selected_sound chosen
  · exact sound retained
  · exact (profile.selected_sound chosen).symm.trans other.1.toEquality

/-- Compiles a witnessed admitted root to the computed selected root
and the actual residual fork. This returns the written vertices. -/
def traceAdmittedRoot {first next : CutSource scope decls} (admitted : profile.root.moves first next) :
    Trace (QuotientScriptStep (profile.withPrincipalResiduals extra)) (scriptClass first) (scriptClass next) :=
  match found : profile.next first with
  | none => False.elim (profile.next_exhausted first found next admitted)
  | some chosen =>
    have selected : profile.selectedMoves first chosen.val := congrArg (Option.map Subtype.val) found
    .next (.inl ⟨_, _, .root (.inl (.inl selected)), rfl, rfl⟩)
      (.next (.inl ⟨_, _, .root (.inr ⟨first, selected, admitted⟩), rfl, rfl⟩) (.refl _))

theorem traceAdmittedRoot_strictly_decreases {first next : CutSource scope decls}
    (admitted : profile.root.moves first next) :
    scriptClassWeight (((profile.traceAdmittedRoot extra admitted).compile scriptClassWeight).center) <
      first.reductionWeight := by
  let trace := profile.traceAdmittedRoot extra admitted
  exact Nat.lt_of_le_of_lt ((trace.compile scriptClassWeight).minimum _ trace.target_mem)
    (principalRules_decrease host admitted.1)

private theorem admissible_to_residuals {first next : CutSource scope decls}
    (edge : (profile.admittedWith extra).moves first next) :
    SourceConversion (withScriptChanges (profile.withPrincipalResiduals extra)) first next := by
  rcases edge with admitted | retained
  · obtain ⟨chosen, found⟩ := Option.isSome_iff_exists.mp (profile.next_present admitted)
    have selected : profile.selectedMoves first chosen.val := congrArg (Option.map Subtype.val) found
    have toSelected : SourceConversion (withScriptChanges (profile.withPrincipalResiduals extra)) first chosen.val :=
      expand_by_root (.inl (.inl selected))
    exact toSelected.trans (expand_by_root (.inr ⟨first, selected, admitted⟩))
  · exact expand_by_root (.inl (.inr retained))

private theorem residuals_to_admissible {first next : CutSource scope decls}
    (edge : (profile.withPrincipalResiduals extra).moves first next) :
    SourceConversion (withScriptChanges (profile.admittedWith extra)) first next := by
  rcases edge with (chosen | retained) | ⟨parent, chosen, other⟩
  · exact expand_by_root (.inl (profile.selected_is_admitted chosen))
  · exact expand_by_root (.inr retained)
  · have left : SourceConversion (withScriptChanges (profile.admittedWith extra)) parent first :=
      expand_by_root (.inl (profile.selected_is_admitted chosen))
    exact left.reverse.trans (expand_by_root (.inl other))

theorem principalResiduals_conversion_iff (first next : ScriptClass scope decls) :
    ScriptClassConversion (profile.withPrincipalResiduals extra) first next ↔
      ScriptClassConversion (profile.admittedWith extra) first next :=
  ⟨fun path => path.of_root_expansions (profile.residuals_to_admissible extra),
    fun path => path.of_root_expansions (profile.admissible_to_residuals extra)⟩

abbrev CompletedLevel (scope : Telescope context count) (decls : VariableDeclarations scope) :=
  CertifiedPeakCompletion.Level (scriptClassWeight (scope := scope) (decls := decls))
    (QuotientScriptStep (profile.withPrincipalResiduals extra))

def completedLevel (point : ScriptClass scope decls) : profile.CompletedLevel extra scope decls :=
  CertifiedPeakCompletion.atLevel scriptClassWeight (QuotientScriptStep (profile.withPrincipalResiduals extra)) point

abbrev CompletedStep :=
  CertifiedPeakCompletion.Step (scriptClassWeight (scope := scope) (decls := decls))
    (QuotientScriptStep (profile.withPrincipalResiduals extra))

theorem completed_stronglyNormalizing :
    WellFounded (fun next first : profile.CompletedLevel extra scope decls => profile.CompletedStep extra first next) :=
  CertifiedPeakCompletion.stronglyNormalizing _ _

theorem completed_confluent {first left right : profile.CompletedLevel extra scope decls}
    (fromLeft : ReductionPath (profile.CompletedStep extra) first left)
    (fromRight : ReductionPath (profile.CompletedStep extra) first right) :
    ReductionJoin (profile.CompletedStep extra) left right :=
  CertifiedPeakCompletion.confluent _ _ fromLeft fromRight

theorem completed_join_iff_admitted_conversion (first next : ScriptClass scope decls) :
    ReductionJoin (profile.CompletedStep extra) (profile.completedLevel extra first) (profile.completedLevel extra next) ↔
      ScriptClassConversion (profile.admittedWith extra) first next :=
  (CertifiedPeakCompletion.join_iff_conversion _ _ first next).trans (profile.principalResiduals_conversion_iff extra first next)

theorem completed_normal_minimal {source normal alternative : ScriptClass scope decls}
    (reached : ReductionPath (profile.CompletedStep extra) (profile.completedLevel extra source)
      (profile.completedLevel extra normal))
    (terminal : ∀ next, ¬ profile.CompletedStep extra (profile.completedLevel extra normal) next)
    (converted : ScriptClassConversion (profile.admittedWith extra) source alternative) :
    scriptClassWeight normal ≤ scriptClassWeight alternative :=
  CertifiedPeakCompletion.normal_minimal _ _ reached terminal
    ((profile.principalResiduals_conversion_iff extra _ _).mpr converted)

/-- Every checked input has a minimum-rank terminal class. Rechecking
a representative and compiling it gives an actual cut-free surface
with the same complete reading in every receiving registry. -/
theorem reaches_completed_cutFree (retained : RootSound extra host)
    {source : CutSource scope decls} {read : SurfaceReading scope} (accepted : Derives host source read) :
    ∃ (normal : CutSource scope decls) (output : ParameterSurface scope),
      ReductionPath (profile.CompletedStep extra)
        (profile.completedLevel extra (scriptClass source)) (profile.completedLevel extra (scriptClass normal)) ∧
      (∀ next, ¬ profile.CompletedStep extra (profile.completedLevel extra (scriptClass normal)) next) ∧
      compile host normal = some output ∧ output.CutFreeSyntax ∧
      ∀ receiver, output.infer receiver = some read.inferredMember := by
  obtain ⟨last, path, terminal⟩ := CertifiedPeakCompletion.reaches_normal _ _ (profile.completedLevel extra (scriptClass source))
  obtain ⟨representative, rfl⟩ := Quotient.exists_rep last
  obtain ⟨normal, rfl⟩ := Quotient.exists_rep representative
  have joins : ReductionJoin (profile.CompletedStep extra)
      (profile.completedLevel extra (scriptClass source)) (profile.completedLevel extra (scriptClass normal)) :=
    ⟨_, path, .refl _⟩
  have conversion := (CertifiedPeakCompletion.join_iff_conversion _ _ _ _).mp joins
  have same := ScriptClassConversion.observe_eq conversion (profile.principalResiduals_sound extra retained)
  rw [observeScriptClass_written, observeScriptClass_written, ← observe_exact, ← observe_exact, accepted.accepts] at same
  obtain ⟨result, rechecked, exactRead⟩ := Option.map_eq_some_iff.mp same.symm
  obtain ⟨out, compiled, cutFree, reads, _⟩ := compile_exact (eliminate_reflects host normal result rechecked)
  exact ⟨normal, out, path, terminal, compiled, cutFree, fun receiver =>
    (reads receiver).trans (congrArg some exactRead)⟩

/-- The specialization includes the actual checked outer endpoint
repairs and all admitted Kan and ordinary principal alternatives. -/
theorem outerRepairCompleted_join_iff (first next : ScriptClass scope decls) :
    ReductionJoin (profile.CompletedStep profile.withOuterEndpointRepairs)
      (profile.completedLevel profile.withOuterEndpointRepairs first)
      (profile.completedLevel profile.withOuterEndpointRepairs next) ↔
      ScriptClassConversion (profile.admittedWith profile.withOuterEndpointRepairs) first next :=
  profile.completed_join_iff_admitted_conversion profile.withOuterEndpointRepairs first next

end PrincipalSelectionProfile

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
