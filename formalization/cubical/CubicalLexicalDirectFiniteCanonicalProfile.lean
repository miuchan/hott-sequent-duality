import CubicalLexicalDirectCanonicalLambdaEnumeration
import CubicalLexicalDirectFinitePrincipalRoots

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

variable {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}
variable {host : Host}

/-- The finite catalogue for the other principal rules can be combined
with the independently checked canonical lambda rule. -/
def finiteCanonicalPrincipal (profile : NonLambdaProfile host) : RootRelation :=
  ⟨fun first next => FixedLambdaRoot host first next ∨ NonLambdaRoot profile first next⟩

def originalProfiledPrincipal (profile : NonLambdaProfile host) : RootRelation :=
  ⟨fun first next => (first.IsOrdinaryBetaHead ∧ PrincipalRoot host first next) ∨ NonLambdaRoot profile first next⟩

def finiteCanonicalRoots (profile : NonLambdaProfile host) : FiniteRootEnumerator (finiteCanonicalPrincipal profile) where
  roots source :=
    ((finiteLambdaEnumerator host).roots source).map (fun step => ⟨step.val, .inl step.property⟩) ++
    (profile.enumerator.roots source).map (fun step => ⟨step.val, .inr step.property⟩)
  complete := by
    intro _ _ _ _ _ _ move
    rcases move with beta | other
    · obtain ⟨found, listed, rfl⟩ := (finiteLambdaEnumerator host).complete beta
      exact ⟨⟨found.val, .inl found.property⟩, List.mem_append_left _ (List.mem_map.mpr ⟨found, listed, rfl⟩), rfl⟩
    · obtain ⟨found, listed, rfl⟩ := profile.enumerator.complete other
      exact ⟨⟨found.val, .inr found.property⟩, List.mem_append_right _ (List.mem_map.mpr ⟨found, listed, rfl⟩), rfl⟩

theorem finiteCanonicalPrincipal_sound (profile : NonLambdaProfile host) :
    RootSound (finiteCanonicalPrincipal profile) host :=
  fun move => move.elim (fixedLambdaRules_sound host) profile.sound

theorem finiteCanonicalPrincipal_decrease (profile : NonLambdaProfile host) :
    RootDecreasing (finiteCanonicalPrincipal profile) :=
  fun move => move.elim (fixedLambdaRules_decrease host) profile.decreases

/-- The profile enumerates all actual descendants of its joint
finite rule grammar, not just the descendants of a fixed scheduler. -/
def finiteCanonicalMixedDescendants (profile : NonLambdaProfile host) (term : CutSource scope decls) :
    List {next // ContextSteps (mixedSourceRules (finiteCanonicalPrincipal profile)) term next} :=
  (finiteCanonicalRoots profile).withAnnotations.descendants mixedSourceRank
    (fun move => move.mixedSource_decreases (fun root => .inl (finiteCanonicalPrincipal_decrease profile root))) term

theorem finiteCanonicalMixedDescendants_exact (profile : NonLambdaProfile host) (first next : CutSource scope decls) :
    (∃ found ∈ finiteCanonicalMixedDescendants profile first, found.val = next) ↔
      ContextSteps (mixedSourceRules (finiteCanonicalPrincipal profile)) first next := by
  unfold finiteCanonicalMixedDescendants
  exact (finiteCanonicalRoots profile).withAnnotations.descendants_exact mixedSourceRank
    (fun move => move.mixedSource_decreases (fun root => .inl (finiteCanonicalPrincipal_decrease profile root))) first next

private theorem fixedLambda_isOrdinary {first next : CutSource scope decls}
    (step : FixedLambdaRoot host first next) : first.IsOrdinaryBetaHead := by
  cases step
  exact True.intro

private theorem profiledBeta_to_fixed (profile : NonLambdaProfile host) {first next : CutSource scope decls}
    (old : PrincipalRoot host first next) (ordinary : first.IsOrdinaryBetaHead) :
    SourceConversion (withCanonicalBetaScripts (mixedSourceRules (finiteCanonicalPrincipal profile)) host)
      first next := by
  cases old with
  | lambda bodyAt argAt chosen script =>
    have fixed := FixedLambdaRoot.beta bodyAt argAt chosen
    classical
    by_cases same : script = .name 0
    · subst script
      exact .single (.inl (.root (.inl (.inl (.inl fixed)))))
    · exact .more (.inl (.root (.inl (.inl (.inl fixed)))))
        (.single (.inr (.root (.inr (.reset _ bodyAt argAt chosen same)))))
  | _ => exact (show False from ordinary).elim

private theorem profiledScript_to_old (profile : NonLambdaProfile host) {first next : CutSource scope decls}
    (step : CanonicalBetaScriptRoot host first next) :
    SourceConversion (mixedSourceRules (originalProfiledPrincipal profile)) first next := by
  cases step with
  | reset head bodyAt argAt chosen _ =>
    have ordinary := fixedLambda_isOrdinary (FixedLambdaRoot.beta bodyAt argAt chosen)
    exact .more (.inr (.root (.inl (.inl ⟨ordinary, .lambda bodyAt argAt chosen _⟩))))
      (.single (.inl (.root (.inl (.inl ⟨ordinary, .lambda bodyAt argAt chosen (.name 0)⟩)))))

/-- Keep the finite checked catalogue and annotation rules fixed.
Replacing all original lambda scripts by the single canonical choice,
with certified script changes, preserves their generated equality. -/
theorem profiledMixedConversion_standard_scripts_iff (profile : NonLambdaProfile host) {first next : CutSource scope decls} :
    SourceConversion (mixedSourceRules (originalProfiledPrincipal profile)) first next ↔
      SourceConversion (withCanonicalBetaScripts (mixedSourceRules (finiteCanonicalPrincipal profile)) host) first next := by
  constructor
  · intro old
    apply SourceConversion.convert_via_roots _ old
    intro _ _ _ _ _ _ move
    rcases move with (⟨ordinary, beta⟩ | other) | annotation
    · exact profiledBeta_to_fixed profile beta ordinary
    · exact .single (.inl (.root (.inl (.inl (.inr other)))))
    · exact .single (.inl (.root (.inl (.inr annotation))))
  · intro standard
    apply SourceConversion.convert_via_roots _ standard
    intro _ _ _ _ _ _ move
    rcases move with ((beta | other) | annotation) | script
    · exact .single (.inl (.root (.inl (.inl ⟨fixedLambda_isOrdinary beta, beta.toPrincipal⟩))))
    · exact .single (.inl (.root (.inl (.inr other))))
    · exact .single (.inl (.root (.inr annotation)))
    · exact profiledScript_to_old profile script

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
