import CubicalUnitalWrittenNativeAdequacy
import CubicalLiteralCompiledReplay

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof

open SimpleFunctions (ReductionJoin ReductionPath)
open ScheduledRussellProducts (Small)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n}

/-- A typed replay may use a witnessed mixed conversion with the same
literal formation at both endpoints. -/
def literalMixedComputations : ExactNativeComputations :=
  literalCompatibleComputations cutSpecializationPackedRoots

theorem cutSpecialization_admits_innermostCut :
    NativeJudgement.innermostCutRoots.Subset cutSpecializationPackedRoots :=
  fun cut => .inl (.inl (.inl cut))

/-- Keep the literal inference in addition to the witnessed mixed
join. The former fixes the checking queries made by an enclosing rule. -/
def ExactMixedReadingReplay (first next : SurfaceReading s) : Prop :=
  first.inferredMember = next.inferredMember ∧
    ReductionJoin CompletedMixedStep (completedMixed (ofReading first)) (completedMixed (ofReading next))

theorem ExactMixedReadingReplay.to_compiled {first next : SurfaceReading s}
    (replay : ExactMixedReadingReplay first next) :
    CompiledReadingConversion first next literalMixedComputations := by
  refine LiteralReadingReplay.to_compiled ⟨replay.1, ?_⟩
  exact (completedMixed_join_iff_original.mp replay.2).lift id
    (fun edge => .single (edge.imp nativeWithCutSpecialization_iff_compatible.mp nativeWithCutSpecialization_iff_compatible.mp))

theorem CompiledReadingConversion.exactMixed {first next : SurfaceReading s}
    (replay : CompiledReadingConversion first next literalMixedComputations) :
    ExactMixedReadingReplay first next := by
  obtain ⟨observed, conversion⟩ := replay.to_literal cutSpecialization_admits_innermostCut
  exact ⟨observed, completedMixed_join_iff_original.mpr (conversion.lift id
    (fun edge => .single (edge.imp nativeWithCutSpecialization_iff_compatible.mpr nativeWithCutSpecialization_iff_compatible.mpr)))⟩

theorem exactMixedReadingReplay_iff_compiled {first next : SurfaceReading s} :
    ExactMixedReadingReplay first next ↔ CompiledReadingConversion first next literalMixedComputations :=
  ⟨ExactMixedReadingReplay.to_compiled, CompiledReadingConversion.exactMixed⟩

theorem ExactMixedReadingReplay.presentUnital {first next : SurfaceReading s}
    (replay : ExactMixedReadingReplay first next) :
    ExactMixedReadingReplay (unitalReading first) (unitalReading next) :=
  ⟨(unitalReading_inferred first).trans ((congrArg InferredMember.unital replay.1).trans
      (unitalReading_inferred next).symm),
    unitalReading_preserves_completedMixedJoin replay.2⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)
open DependentPaths (Ambient)
open NativeCutProof (ExactMixedReadingReplay literalMixedComputations)
open CutBoundary (KanOperands)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n}

theorem NativeCutProof.ExactMixedReadingReplay.symm {first next : SurfaceReading s}
    (replay : ExactMixedReadingReplay first next) : ExactMixedReadingReplay next first :=
  NativeCutProof.CompiledReadingConversion.exactMixed replay.to_compiled.reverse

abbrev ReadingOptionReplay {c : Presheaf.{0}} {n : Nat} {s : Telescope c n}
    (before after : Option (SurfaceReading s)) : Prop :=
  Option.Rel ExactMixedReadingReplay before after

theorem ReadingOptionReplay.presentUnital {before after : Option (SurfaceReading s)}
    (replay : ReadingOptionReplay before after) :
    ReadingOptionReplay (before.map unitalReading) (after.map unitalReading) := by
  cases replay with
  | none => exact .none
  | some same => exact .some same.presentUnital

theorem ReadingOptionReplay.toCompiled {first next : Option (SurfaceReading s)}
    (replay : ReadingOptionReplay first next) : CompiledReadingOptions literalMixedComputations first next := by
  cases replay with
  | none => exact .none
  | some moved => exact .some moved.to_compiled

theorem CompiledReadingOptions.exactMixed {first next : Option (SurfaceReading s)}
    (replay : CompiledReadingOptions literalMixedComputations first next) : ReadingOptionReplay first next := by
  cases replay with
  | none => exact .none
  | some moved => exact .some moved.exactMixed

namespace MixedBoundaryReplay

variable {host : LexicalHost}

theorem path_exactMixed {ambient : Ambient c} (form : Derivation _ ambient)
    {lower low upper high : SurfaceReading s} {line body : SurfaceReading s.dimension}
    (left : ExactMixedReadingReplay lower low) (right : ExactMixedReadingReplay upper high)
    (inside : ExactMixedReadingReplay line body) :
    ReadingOptionReplay (CutBoundary.path host form lower upper line) (CutBoundary.path host form low high body) :=
    (CompiledBoundaryReplay.path_compiled form left.to_compiled right.to_compiled inside.to_compiled).exactMixed

theorem glue_exactMixed (formed : DependentGlue.Formation c)
    {base nextBase : SurfaceReading s} {part nextPart : SurfaceReading (.face s formed.input.face)}
    (left : ExactMixedReadingReplay base nextBase) (right : ExactMixedReadingReplay part nextPart) :
    ReadingOptionReplay (CutBoundary.glue host formed base part) (CutBoundary.glue host formed nextBase nextPart) :=
    (CompiledBoundaryReplay.glue_compiled formed left.to_compiled right.to_compiled).exactMixed

theorem compose_cap_exactMixed (ambient : Lexical.TypeReading (Russell.UATransport.intervalProduct c))
    (walls : KanOperands s) {cap nextCap : SurfaceReading s} (replay : ExactMixedReadingReplay cap nextCap) :
    ReadingOptionReplay (CutBoundary.compose host ambient cap walls) (CutBoundary.compose host ambient nextCap walls) :=
    (CompiledBoundaryReplay.compose_cap_compiled ambient walls replay.to_compiled).exactMixed

theorem compose_wall_exactMixed (ambient : Lexical.TypeReading (Russell.UATransport.intervalProduct c))
    (cap : SurfaceReading s) {arity : Nat} (guards : Fin arity → WrittenFace s)
    {before after : ∀ i, SurfaceReading (.dimension (.face s (guards i).interpret.face))} (index : Fin arity)
    (replay : ExactMixedReadingReplay (before index) (after index)) (others : ∀ i, i ≠ index → before i = after i) :
    ReadingOptionReplay (CutBoundary.compose host ambient cap ⟨arity, guards, before⟩)
      (CutBoundary.compose host ambient cap ⟨arity, guards, after⟩) :=
    (CompiledBoundaryReplay.compose_wall_compiled ambient cap guards index replay.to_compiled others).exactMixed

end MixedBoundaryReplay

theorem ReadingOptionReplay.recheck {first next : Option (SurfaceReading s)} {value : SurfaceReading s}
    (replay : ReadingOptionReplay first next) (seen : first = some value) :
    ∃ after, next = some after ∧ ExactMixedReadingReplay value after := by
  obtain ⟨after, accepted, moved⟩ := replay.toCompiled.recheck seen
  exact ⟨after, accepted, moved.exactMixed⟩

theorem ReadingOptionReplay.symm {first next : Option (SurfaceReading s)}
    (replay : ReadingOptionReplay first next) : ReadingOptionReplay next first := by
  exact replay.toCompiled.symm.exactMixed

variable {host : Host} {decls : VariableDeclarations s}

theorem eliminateUnital_pathAt_exactMixed (family : Expr .formation n (s.dimensionCount + 1))
    {lower low upper high : CutSource s decls} {line body : CutSource s.dimension decls.dimensionExtension}
    (left : ReadingOptionReplay (eliminateUnital host lower) (eliminateUnital host low))
    (right : ReadingOptionReplay (eliminateUnital host upper) (eliminateUnital host high))
    (inside : ReadingOptionReplay (eliminateUnital host line) (eliminateUnital host body)) :
    ReadingOptionReplay (eliminateUnital host (.pathAt family lower upper line))
      (eliminateUnital host (.pathAt family low high body)) :=
  (eliminateUnital_pathAt_compiled family left.toCompiled right.toCompiled inside.toCompiled).exactMixed

theorem eliminateUnital_glue_exactMixed (formed : DependentGlue.Formation c)
    {base nextBase : CutSource s decls}
    {part nextPart : CutSource (.face s formed.input.face) (decls.faceExtension formed.input.face)}
    (left : ReadingOptionReplay (eliminateUnital host base) (eliminateUnital host nextBase))
    (right : ReadingOptionReplay (eliminateUnital host part) (eliminateUnital host nextPart)) :
    ReadingOptionReplay (eliminateUnital host (.glue formed base part))
      (eliminateUnital host (.glue formed nextBase nextPart)) :=
  (eliminateUnital_glue_compiled formed left.toCompiled right.toCompiled).exactMixed

theorem eliminateUnital_composeCap_exactMixed {arity : Nat} (family : Expr .formation n (s.dimensionCount + 1))
    (guards : Fin arity → WrittenFace s) (walls : ∀ i, CutSource
      (.dimension (.face s (guards i).interpret.face))
      (decls.faceExtension (guards i).interpret.face).dimensionExtension)
    {cap nextCap : CutSource s decls}
    (replay : ReadingOptionReplay (eliminateUnital host cap) (eliminateUnital host nextCap)) :
    ReadingOptionReplay (eliminateUnital host (.compose family cap guards walls))
      (eliminateUnital host (.compose family nextCap guards walls)) :=
  (eliminateUnital_composeCap_compiled family guards walls replay.toCompiled).exactMixed

theorem eliminateUnital_composeWall_exactMixed {arity : Nat} (family : Expr .formation n (s.dimensionCount + 1))
    (cap : CutSource s decls) (guards : Fin arity → WrittenFace s)
    {before after : ∀ i, WallSource (decls := decls) guards i} (index : Fin arity)
    (replay : ReadingOptionReplay (eliminateUnital host (before index)) (eliminateUnital host (after index)))
    (others : ∀ i, i ≠ index → before i = after i) :
    ReadingOptionReplay (eliminateUnital host (.compose family cap guards before))
      (eliminateUnital host (.compose family cap guards after)) :=
  (eliminateUnital_composeWall_compiled family cap guards index replay.toCompiled others).exactMixed

/-- Every named root supplies the two results of the normalized
checker, with the complete literal inference and native conversion.
The option relation also requires matching failures. -/
def NormalizedRootReplay (host : Host) (rule : RootRelation) : Prop :=
  ∀ {site : Presheaf.{0}} {k : Nat} {scope : Telescope site k} {variables : VariableDeclarations scope}
    {first next : CutSource scope variables}, rule.moves first next →
      ReadingOptionReplay (eliminateUnital host first) (eliminateUnital host next)

/-- Exact mixed replay lifts through all actual normalized
written contexts, using the generic exact compilation theorem. -/
theorem ContextStep.replay_normalized {rule : RootRelation} {first next : CutSource s decls}
    (move : ContextStep rule first next) (roots : NormalizedRootReplay host rule) :
    ReadingOptionReplay (eliminateUnital host first) (eliminateUnital host next) := by
  have compiled : CompiledNormalizedRootReplay literalMixedComputations host rule :=
    fun edge => (roots edge).toCompiled
  exact (move.replay_normalized_compiled compiled).exactMixed

theorem ReadingOptionReplay.observe_eq {first next : Option (SurfaceReading s)}
    (replay : ReadingOptionReplay first next) :
    first.map SurfaceReading.inferredMember = next.map SurfaceReading.inferredMember := by
  cases replay with
  | none => rfl
  | some inferred => exact congrArg some inferred.1

theorem ContextStep.replay_normalized_observe {rule : RootRelation} {first next : CutSource s decls}
    (move : ContextStep rule first next) (roots : NormalizedRootReplay host rule) :
    observeUnital host first = observeUnital host next := by
  rw [← eliminateUnital_exact, ← eliminateUnital_exact]
  exact (move.replay_normalized roots).observe_eq

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
