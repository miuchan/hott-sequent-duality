import CubicalNativeLeafIdentityCoherence
import CubicalUnitalConversionReplay

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionJoin ReductionPath)
open NativeCutProof (NativeWithCutSpecialization ofReading)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {decls : VariableDeclarations s} {host : Host}

namespace NativeCutProof

private theorem stagedStructuralSpecialization_ofReading {old middle : Presheaf.{0}}
    {source : Telescope old k} (read : SurfaceReading source) (intermediate : Telescope middle m)
    (target : Telescope c n) (first : Map middle old) (next : Map c middle) :
    (ofReading read).stagedStructuralSpecialization intermediate target first next =
      ofReading ((read.pull intermediate first).pull target next) := by
  unfold stagedStructuralSpecialization
  rw [structuralSpecialization_ofReading, structuralSpecialization_ofReading]

private theorem structuralPath_in_cutSpecialization {first next : NativeCutProof s}
    (path : ReductionPath Step first next) : ReductionPath NativeWithCutSpecialization first next :=
  path.lift id (fun step => .single (.inl (.inl (.inl (.inl (.inl (.inl (.inl step))))))))

/-- A join of literal compiler outputs lifts to the exact native traces
of those same readings, regardless of the explicit initial cuts. -/
theorem cutSpecialization_join_on_exactTraces {before after : SurfaceReading s}
    (joined : ReductionJoin NativeWithCutSpecialization (ofReading before) (ofReading after))
    {leftCuts rightCuts : Nat} (left : ExactNativeTrace before leftCuts) (right : ExactNativeTrace after rightCuts) :
    ReductionJoin NativeWithCutSpecialization left.atProof right.atProof := by
  obtain ⟨common, leftPath, rightPath⟩ := joined
  exact ⟨common, (structuralPath_in_cutSpecialization left.reaches_compiled).trans leftPath,
    (structuralPath_in_cutSpecialization right.reaches_compiled).trans rightPath⟩

private theorem cutSpecialization_path_preserves_unital {first next : NativeCutProof s}
    (path : ReductionPath NativeWithCutSpecialization first next) : first.inferredMember.unital = next.inferredMember.unital := by
  induction path with
  | refl => rfl
  | more step _ ih => exact (nativeWithCutSpecialization_preserves_unital step).trans ih

/-- A fixed checking goal retains its actual selected map over any
native cut-specialization join, under the unital query law. -/
theorem cutSpecialization_join_coerce {first next : SurfaceReading s}
    (joined : ReductionJoin NativeWithCutSpecialization (ofReading first) (ofReading next))
    {registry : Conversions} (stable : registry.RespectsUnital)
    {A : Small c} {form : Derivation c A} (selected : SurfaceAt s form)
    (checked : first.coerce registry form = some selected) :
    ∃ result : SurfaceAt s form, next.coerce registry form = some result ∧ selected.member = result.member ∧
      ReductionJoin NativeWithCutSpecialization (ofReading (.ofDecorated selected.term)) (ofReading (.ofDecorated result.term)) := by
  have same : (ofReading first).inferredMember.unital = (ofReading next).inferredMember.unital := by
    obtain ⟨common, left, right⟩ := joined
    exact (cutSpecialization_path_preserves_unital left).trans (cutSpecialization_path_preserves_unital right).symm
  rw [ofReading_inferred_exact, ofReading_inferred_exact] at same
  cases first with
  | mk leftType leftValue leftTerm =>
    cases next with
    | mk rightType rightValue rightTerm =>
      change InferredMember.mk leftType leftValue leftTerm.read.formation.unital =
        InferredMember.mk rightType rightValue rightTerm.read.formation.unital at same
      obtain ⟨types, values, forms⟩ := InferredMember.mk.inj same
      subst rightType
      have equalValues : leftValue = rightValue := eq_of_heq values
      subst rightValue
      let source : SurfaceReading s := .ofDecorated leftTerm
      let target : SurfaceReading s := .ofDecorated rightTerm
      obtain ⟨iso, offered, rfl⟩ := (source.coerce_exact registry form selected).mp checked
      let result : SurfaceAt s form := ⟨_, .convert form iso rightTerm, rfl⟩
      have replayed := (stable.replay (eq_of_heq forms) rfl).symm.trans offered
      refine ⟨result, (target.coerce_exact registry form result).mpr ⟨iso, replayed, rfl⟩, rfl, ?_⟩
      exact cutSpecialization_join_underPremise joined (NativeJudgement.convert form iso) (fun move => .convert form iso move)

private theorem cutSpecialization_join_decode {read : Reading c} {left right : SurfaceAt s read.formed.expected.form}
    (same : left.member = right.member)
    (joined : ReductionJoin NativeWithCutSpecialization (ofReading (.ofDecorated left.term)) (ofReading (.ofDecorated right.term))) :
    ReductionJoin NativeWithCutSpecialization (ofReading (.ofDecorated (read.atDecodedFormation left).term))
      (ofReading (.ofDecorated (read.atDecodedFormation right).term)) := by
  cases left with
  | mk value first firstForm =>
    cases right with
    | mk nextValue second secondForm =>
      change value = nextValue at same
      subst nextValue
      let iso := cast (congrArg (FibrantIso read.formed.expected.type) read.decodes.symm)
        (FibrantIso.identity read.formed.expected.type)
      exact cutSpecialization_join_underPremise joined (NativeJudgement.convert read.asType.form iso)
        (fun move => .convert read.asType.form iso move)

end NativeCutProof

/-- Every checked bare identity or composite-cut pair has different
literal inferred formations, while the exact native emissions join.
The theorem includes any already checked body and any host. -/
theorem UnitalCutShape.native_emission_gap {first next : CutSource s decls} (shape : UnitalCutShape first next)
    {before : SurfaceReading s} (checked : Derives host first before) :
    ∃ after, Derives host next after ∧ before.inferredMember ≠ after.inferredMember ∧
      before.inferredMember.unital = after.inferredMember.unital ∧
      ReductionJoin NativeWithCutSpecialization (ofReading before) (ofReading after) := by
  cases shape with
  | @identity n c s decls term =>
    have accepted := checked.accepts
    change (eliminate host term).map (fun reading => reading.pull s (Map.identityMap c)) = some before at accepted
    obtain ⟨read, bodyAccepted, rfl⟩ := Option.map_eq_some_iff.mp accepted
    have joined := NativeCutProof.nativeIdentity_structural_join_all read.term.read (identityCutContext decls).geometry.code
    change ReductionJoin NativeWithCutSpecialization (ofReading read)
      ((ofReading read).structuralSpecialization s (Map.identityMap c)) at joined
    rw [NativeCutProof.structuralSpecialization_ofReading] at joined
    exact ⟨read, eliminate_reflects host term read bodyAccepted, identity_cut_literal_reading_ne read,
      identityCut_unital_reading read, joined.symm⟩
  | @fuse _ first _ target decls _ geometry term =>
    have accepted := checked.accepts
    change ((eliminate host term).map (fun reading => reading.pull first.target first.geometry.map)).map
      (fun reading => reading.pull target geometry.map) = some before at accepted
    obtain ⟨stage, acceptedStage, rfl⟩ := Option.map_eq_some_iff.mp accepted
    obtain ⟨read, bodyAccepted, rfl⟩ := Option.map_eq_some_iff.mp acceptedStage
    have joined := NativeCutProof.nativeComposite_structural_join_all (ofReading read) first.target target first.geometry.code geometry.code
    have different := NativeCutProof.stagedStructuralSpecialization_exact_ne (ofReading read) first.target target
      first.geometry.map geometry.map
    rw [NativeCutProof.stagedStructuralSpecialization_ofReading, NativeCutProof.structuralSpecialization_ofReading] at joined different
    rw [NativeCutProof.ofReading_inferred_exact, NativeCutProof.ofReading_inferred_exact] at different
    exact ⟨_, .cut (eliminate_reflects host term read bodyAccepted), different,
      nestedCut_unital_reading read first.target target first.geometry.map geometry.map, joined⟩

/-- Exact written soundness precludes reflection of either bare cut
equation. Every exact trace of the two accepted emissions nevertheless
joins in the full native specialization relation. -/
theorem UnitalCutShape.native_join_not_exact_written {first next : CutSource s decls}
    (shape : UnitalCutShape first next) {before : SurfaceReading s} (checked : Derives host first before) :
    ∃ after, Derives host next after ∧ compile host first ≠ compile host next ∧
      (∀ {rule : RootRelation}, RootSound rule host →
        ¬ ScriptClassConversion rule (scriptClass first) (scriptClass next)) ∧
      (∀ (left : ExactNativeTrace before first.explicitCuts) (right : ExactNativeTrace after next.explicitCuts),
        ReductionJoin NativeWithCutSpecialization left.atProof right.atProof) := by
  obtain ⟨after, accepted, different, _, joined⟩ := shape.native_emission_gap checked
  refine ⟨after, accepted, ?_, ?_, fun left right => NativeCutProof.cutSpecialization_join_on_exactTraces joined left right⟩
  · obtain ⟨a, aOk, _, aReads, _⟩ := compile_exact checked
    obtain ⟨b, bOk, _, bReads, _⟩ := compile_exact accepted
    intro equal
    rw [aOk, bOk] at equal
    have witnessed := congrArg (ParameterSurface.infer host.lexical.conversions) (Option.some.inj equal)
    rw [aReads, bReads] at witnessed
    exact different (Option.some.inj witnessed)
  · intro rule sound equal
    have observed := equal.observe_eq sound
    rw [observeScriptClass_written, observeScriptClass_written, ← observe_exact, ← observe_exact,
      checked.accepts, accepted.accepts] at observed
    exact different (Option.some.inj observed)

/-- A fixed written type or code ascription is enough to recheck the
same cut equations and lift their literal native joins when the actual
registry respects unital formation keys. -/
theorem AscribedUnitalShape.recheck_native_cutSpecialization {first next : CutSource s decls}
    (shape : AscribedUnitalShape first next) (stable : host.lexical.conversions.RespectsUnital)
    {before : SurfaceReading s} (checked : Derives host first before) :
    ∃ after, Derives host next after ∧
      ReductionJoin NativeWithCutSpecialization (ofReading before) (ofReading after) ∧
      ∀ (left : ExactNativeTrace before first.explicitCuts) (right : ExactNativeTrace after next.explicitCuts),
        ReductionJoin NativeWithCutSpecialization left.atProof right.atProof := by
  cases shape with
  | typed type body =>
    cases checked with
    | ascribeBuilt formed accepted selected =>
      obtain ⟨after, rechecked, _, _, joined⟩ := body.native_emission_gap accepted
      obtain ⟨result, picked, _, replay⟩ := NativeCutProof.cutSpecialization_join_coerce joined stable _ selected
      exact ⟨_, .ascribeBuilt formed rechecked picked, replay,
        fun left right => NativeCutProof.cutSpecialization_join_on_exactTraces replay left right⟩
  | coded code body =>
    cases checked with
    | ascribeBuiltCode formed accepted selected =>
      obtain ⟨after, rechecked, _, _, joined⟩ := body.native_emission_gap accepted
      obtain ⟨result, picked, same, replay⟩ := NativeCutProof.cutSpecialization_join_coerce joined stable _ selected
      have decoded := NativeCutProof.cutSpecialization_join_decode same replay
      exact ⟨_, .ascribeBuiltCode formed rechecked picked, decoded,
        fun left right => NativeCutProof.cutSpecialization_join_on_exactTraces decoded left right⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
