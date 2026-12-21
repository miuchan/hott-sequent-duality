import CubicalUnitalWrittenNativeAdequacy
import CubicalUnitalWrittenCanonicalCompiler

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open NativeCutProof (CompletedMixedProof CompletedMixedStep NativeWithIntroductionRetag
  completedMixed completedMixed_confluent mixedCompletionRank ofReading)
open CertifiedPeakCompletion (RankOrder)
open SimpleFunctions (ReductionPath ReductionJoin)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {decls : VariableDeclarations s}

namespace OriginCompletion

private abbrev NativeJoin (first next : CompletedMixedProof s) : Prop :=
  ReductionJoin CompletedMixedStep first next

private theorem nativeJoin_trans {first middle next : CompletedMixedProof s}
    (left : NativeJoin first middle) (right : NativeJoin middle next) : NativeJoin first next := by
  obtain ⟨a, firstLeg, middleLeft⟩ := left
  obtain ⟨b, middleRight, nextLeg⟩ := right
  obtain ⟨common, fromA, fromB⟩ := completedMixed_confluent middleLeft middleRight
  exact ⟨common, firstLeg.trans fromA, nextLeg.trans fromB⟩

private abbrev emitted (read : SurfaceReading s) : CompletedMixedProof s := completedMixed (ofReading read)

abbrev Compiler (s : Telescope c n) (decls : VariableDeclarations s) :=
  ScriptClass s decls → Option (SurfaceReading s)

/-- The current native proof must join the proof actually selected
by the compiler on this explicit written origin. -/
def Fits (check : Compiler s decls) (origin : ScriptClass s decls) (proof : CompletedMixedProof s) : Prop :=
  ∃ read, check origin = some read ∧ NativeJoin (emitted read) proof

structure State (check : Compiler s decls) where
  written : ScriptClass s decls
  native : CompletedMixedProof s
  fits : Fits check written native

variable {check : Compiler s decls}

def compileState {origin : ScriptClass s decls} {read : SurfaceReading s}
    (accepted : check origin = some read) : State check :=
  ⟨origin, emitted read, ⟨read, accepted, ReductionJoin.refl _ _⟩⟩

/-- The written move is a genuine directed step on the existing
script quotient and carries a native join. The native move is
an actual mixed reduction at one fixed written origin. -/
inductive BaseStep (check : Compiler s decls) : State check → State check → Prop where
  | written {first next} (move : QuotientScriptStep unitalCutRoots first.written next.written)
      (agrees : NativeJoin first.native next.native) : BaseStep check first next
  | native {first next} (same : first.written = next.written)
      (move : CompletedMixedStep first.native next.native) : BaseStep check first next

abbrev NativeWeight := ((((Nat × Nat) × Nat) × Nat) × Nat) × Nat

private def nativeRank (proof : CompletedMixedProof s) : NativeWeight :=
  CertifiedPeakCompletion.levelRank mixedCompletionRank NativeWithIntroductionRetag proof

def rank (state : State check) : Nat × NativeWeight :=
  (scriptClassWeight state.written, nativeRank state.native)

theorem BaseStep.decreases {first next : State check} (move : BaseStep check first next) :
    RankOrder.lt (rank next) (rank first) := by
  cases move with
  | written step _ =>
    apply Prod.Lex.left
    obtain ⟨source, target, moved, sourceEq, targetEq⟩ := step
    exact targetEq ▸ sourceEq ▸ moved.decreases (fun edge => UnitalCutShape.decreases edge)
  | native same step =>
    apply Prod.lex_def.mpr
    refine .inr ⟨congrArg scriptClassWeight same.symm, ?_⟩
    obtain ⟨before, after, fromEq, toEq, _, smaller⟩ := step
    change RankOrder.lt (nativeRank next.native) (nativeRank first.native)
    rw [← toEq, ← fromEq]
    exact smaller

/-- Rank-preserving equations and strict reductions both require
certified conversions of the supported states. -/
abbrev Completed (check : Compiler s decls) :=
  CertifiedPeakCompletion.Level (rank (check := check)) (BaseStep check)

def complete (state : State check) : Completed check :=
  CertifiedPeakCompletion.atLevel rank (BaseStep check) state

abbrev Step (first next : Completed check) : Prop :=
  CertifiedPeakCompletion.Step (rank (check := check)) (BaseStep check) first next

theorem complete_step {first next : State check} (move : BaseStep check first next) :
    Step (complete first) (complete next) :=
  ⟨first, next, rfl, rfl, .basis (.inl move) (RankOrder.leOfLt move.decreases), move.decreases⟩

theorem stronglyNormalizing :
    WellFounded (fun next first : Completed check => Step first next) :=
  CertifiedPeakCompletion.stronglyNormalizing rank (BaseStep check)

theorem confluent {source first next : Completed check}
    (left : ReductionPath Step source first) (right : ReductionPath Step source next) :
    ReductionJoin Step first next :=
  CertifiedPeakCompletion.confluent rank (BaseStep check) left right

theorem join_iff_certified_conversion {first next : State check} :
    ReductionJoin Step (complete first) (complete next) ↔
      ReductionPath (CertifiedPeakCompletion.Signed (BaseStep check)) first next :=
  CertifiedPeakCompletion.join_iff_conversion rank (BaseStep check) first next

def writtenTag (state : State check) : UnitalScriptClass s decls :=
  Quotient.mk (unitalScriptSetoid s decls) state.written

private theorem BaseStep.preserves_written {first next : State check} (move : BaseStep check first next) :
    writtenTag first = writtenTag next := by
  cases move with
  | written script _ => exact Quotient.sound (s := unitalScriptSetoid s decls) (.single (.inl script))
  | native same _ => exact congrArg (Quotient.mk (unitalScriptSetoid s decls)) same

private theorem BaseStep.preserves_native {first next : State check} (move : BaseStep check first next) :
    NativeJoin first.native next.native := by
  cases move with
  | written _ joined => exact joined
  | native _ step => exact ⟨_, .single step, .refl _⟩

private theorem conversion_preserves_written {first next : State check}
    (path : ReductionPath (CertifiedPeakCompletion.Signed (BaseStep check)) first next) :
    writtenTag first = writtenTag next := by
  induction path with
  | refl => rfl
  | more edge _ rest =>
    exact (edge.elim BaseStep.preserves_written (fun back => back.preserves_written.symm)).trans rest

private theorem conversion_preserves_native {first next : State check}
    (path : ReductionPath (CertifiedPeakCompletion.Signed (BaseStep check)) first next) :
    NativeJoin first.native next.native := by
  induction path with
  | refl term => exact ReductionJoin.refl _ term.native
  | more edge _ rest =>
    exact nativeJoin_trans (edge.elim BaseStep.preserves_native (fun back => back.preserves_native.symm)) rest

theorem join_reflects {first next : State check}
    (joined : ReductionJoin Step (complete first) (complete next)) :
    writtenTag first = writtenTag next ∧ NativeJoin first.native next.native := by
  have actual := join_iff_certified_conversion.mp joined
  exact ⟨conversion_preserves_written actual, conversion_preserves_native actual⟩

/-- The rule for source replay talks about the checker-selected
proofs. No equality of their observations substitutes for a join. -/
def ReplaysWritten (check : Compiler s decls) : Prop :=
  ∀ {first next read}, QuotientScriptStep unitalCutRoots first next →
    check first = some read →
    ∃ after, check next = some after ∧ NativeJoin (emitted read) (emitted after)

/-- In particular, a compiler factoring through the unit/fusion
quotient replays those equations with literally the same proof. -/
theorem replaysWritten_of_compilerInvariant
    (stable : ∀ {first next}, QuotientScriptStep unitalCutRoots first next → check first = check next) :
    ReplaysWritten check := by
  intro first next read move accepted
  exact ⟨read, (stable move).symm.trans accepted, ReductionJoin.refl _ _⟩

private theorem Fits.native_path {origin : ScriptClass s decls} {first next : CompletedMixedProof s}
    (support : Fits check origin first) (path : ReductionPath CompletedMixedStep first next) :
    Fits check origin next := by
  obtain ⟨read, accepted, joins⟩ := support
  exact ⟨read, accepted, nativeJoin_trans joins ⟨next, path, .refl _⟩⟩

private theorem Fits.written_step (replay : ReplaysWritten check) {first next : ScriptClass s decls}
    {native : CompletedMixedProof s} (support : Fits check first native)
    (move : QuotientScriptStep unitalCutRoots first next) : Fits check next native := by
  obtain ⟨read, checked, fits⟩ := support
  obtain ⟨after, rechecked, joined⟩ := replay move checked
  exact ⟨after, rechecked, nativeJoin_trans joined.symm fits⟩

private theorem State.ext_coords {first next : State check}
    (written : first.written = next.written) (native : first.native = next.native) : first = next := by
  cases first
  cases next
  cases written
  cases native
  rfl

private theorem native_path {state : State check} {next : CompletedMixedProof s}
    (path : ReductionPath CompletedMixedStep state.native next) :
    ∃ state', state'.written = state.written ∧ state'.native = next ∧
      ReductionPath (BaseStep check) state state' := by
  let known := state.fits
  let lift := fun (proof : {proof : CompletedMixedProof s // ReductionPath CompletedMixedStep state.native proof}) =>
    (⟨state.written, proof.val, known.native_path proof.property⟩ : State check)
  let finish : State check := lift ⟨next,path⟩
  refine ⟨finish,rfl,rfl,?_⟩
  have all {first after : CompletedMixedProof s} (initial : ReductionPath CompletedMixedStep state.native first)
      (moves : ReductionPath CompletedMixedStep first after) :
      ReductionPath (BaseStep check) (lift ⟨first,initial⟩) (lift ⟨after,initial.trans moves⟩) := by
    induction moves with
    | refl term => exact .refl _
    | more step _ rest =>
      exact .more (.native (next := lift ⟨_,initial.trans (.single step)⟩) rfl step) (rest _)
  exact all (.refl _) path

private theorem written_path (replay : ReplaysWritten check) {state : State check} {target : ScriptClass s decls}
    (path : ReductionPath (QuotientScriptStep unitalCutRoots) state.written target) :
    ∃ state', state'.written = target ∧ state'.native = state.native ∧
      ReductionPath (BaseStep check) state state' := by
  have all {first next : ScriptClass s decls}
      (path : ReductionPath (QuotientScriptStep unitalCutRoots) first next) :
      ∀ (state : State check), state.written = first →
        ∃ state', state'.written = next ∧ state'.native = state.native ∧
          ReductionPath (BaseStep check) state state' := by
    induction path with
    | refl term => exact fun state same => ⟨state, same, rfl, .refl _⟩
    | @more initial middle final edge _ rest =>
      intro state same
      let child : State check := ⟨middle, state.native, state.fits.written_step replay (same.symm ▸ edge)⟩
      have now : BaseStep check state child := .written (same.symm ▸ edge) (ReductionJoin.refl _ _)
      obtain ⟨finish, written, native, steps⟩ := rest child rfl
      exact ⟨finish,written,native,.more now steps⟩
  exact all path state rfl

private theorem writtenTag_iff_join {first next : State check} :
    writtenTag first = writtenTag next ↔
      ReductionJoin (QuotientScriptStep unitalCutRoots) first.written next.written := by
  obtain ⟨left, leftEq⟩ := Quotient.exists_rep first.written
  obtain ⟨right, rightEq⟩ := Quotient.exists_rep next.written
  unfold writtenTag
  rw [← leftEq, ← rightEq]
  exact unitalScriptClass_eq_iff_join

/-- When the actual compiler proof replays each source step, the
joint comparison is exactly the written quotient together with
native derivation conversion. -/
theorem join_iff_written_and_native (replay : ReplaysWritten check) {first next : State check} :
    ReductionJoin Step (complete first) (complete next) ↔
      writtenTag first = writtenTag next ∧ NativeJoin first.native next.native := by
  refine ⟨join_reflects, ?_⟩
  rintro ⟨equivalent, native⟩
  obtain ⟨written, leftWritten, rightWritten⟩ := writtenTag_iff_join.mp equivalent
  obtain ⟨proof, leftNative, rightNative⟩ := native
  obtain ⟨leftMiddle, wL, nL, l1⟩ := written_path replay leftWritten
  obtain ⟨rightMiddle, wR, nR, r1⟩ := written_path replay rightWritten
  obtain ⟨leftEnd, leftAt, leftProof, l2⟩ := native_path (nL.symm ▸ leftNative)
  obtain ⟨rightEnd, rightAt, rightProof, r2⟩ := native_path (nR.symm ▸ rightNative)
  have same : leftEnd = rightEnd := State.ext_coords (leftAt.trans (wL.trans (wR.symm.trans rightAt.symm)))
    (leftProof.trans rightProof.symm)
  have forward {a b : State check} (path : ReductionPath (BaseStep check) a b) :
      ReductionPath Step (complete a) (complete b) :=
    path.lift complete (fun move => .single (complete_step move))
  exact ⟨complete leftEnd, forward (l1.trans l2), same.symm ▸ forward (r1.trans r2)⟩

/-- The native coordinate identifies only actual native
conversions, witnessed by joins in the mixed proof calculus. -/
def nativeConversionSetoid (s : Telescope c n) : Setoid (CompletedMixedProof s) where
  r := NativeJoin
  iseqv := ⟨ReductionJoin.refl _, ReductionJoin.symm, nativeJoin_trans⟩

abbrev NativeConversionClass (s : Telescope c n) :=
  Quotient (nativeConversionSetoid s)

private def nativeTag (state : State check) : NativeConversionClass s :=
  Quotient.mk (nativeConversionSetoid s) state.native

def completedWrittenTag : Completed check → UnitalScriptClass s decls :=
  Quotient.lift writtenTag (fun _ _ same => conversion_preserves_written same.2.replay)

def completedNativeTag : Completed check → NativeConversionClass s :=
  Quotient.lift nativeTag (fun _ _ same =>
    Quotient.sound (s := nativeConversionSetoid s) (conversion_preserves_native same.2.replay))

/-- Each retained certificate projects to the existing written
equations and to the existing native conversion, even on arbitrary
representatives of the completed joint state. -/
theorem path_preserves_tags {first next : Completed check} (path : ReductionPath Step first next) :
    completedWrittenTag first = completedWrittenTag next ∧ completedNativeTag first = completedNativeTag next := by
  induction path with
  | refl => exact ⟨rfl,rfl⟩
  | more step _ rest =>
    obtain ⟨before, after, rfl, rfl, certificate, _⟩ := step
    exact ⟨(conversion_preserves_written certificate.replay).trans rest.1,
      (Quotient.sound (s := nativeConversionSetoid s)
        (conversion_preserves_native certificate.replay)).trans rest.2⟩

theorem completed_join_iff_tags (replay : ReplaysWritten check) {first next : Completed check} :
    ReductionJoin Step first next ↔
      completedWrittenTag first = completedWrittenTag next ∧ completedNativeTag first = completedNativeTag next := by
  constructor
  · intro joined
    obtain ⟨common, left, right⟩ := joined
    exact ⟨(path_preserves_tags left).1.trans (path_preserves_tags right).1.symm,
      (path_preserves_tags left).2.trans (path_preserves_tags right).2.symm⟩
  · obtain ⟨before, rfl⟩ := Quotient.exists_rep first
    obtain ⟨after, rfl⟩ := Quotient.exists_rep next
    rintro ⟨written, native⟩
    exact (join_iff_written_and_native replay).mpr
      ⟨written, Quotient.exact (s := nativeConversionSetoid s) native⟩

private theorem native_terminal {state : State check}
    (terminal : ∀ next, ¬ Step (complete state) next) :
    ∀ next, ¬ CompletedMixedStep state.native next := by
  intro next moved
  let after : State check := ⟨state.written,next,state.fits.native_path (.single moved)⟩
  exact terminal (complete after) (complete_step (.native rfl moved))

private theorem written_terminal (replay : ReplaysWritten check) {state : State check}
    (terminal : ∀ next, ¬ Step (complete state) next) :
    ∀ next, ¬ QuotientScriptStep unitalCutRoots state.written next := by
  intro next moved
  let after : State check := ⟨next,state.native,state.fits.written_step replay moved⟩
  exact terminal (complete after) (complete_step (.written moved (ReductionJoin.refl _ _)))

/-- The completed state reaches a literal cut-free native proof.
Under replay the same terminal state also has a normal written
origin for the actual unit/fusion relation. -/
theorem reaches_terminal (replay : ReplaysWritten check) (source : Completed check) :
    ∃ (normal : State check) (read : SurfaceReading s),
      ReductionPath Step source (complete normal) ∧
      (∀ next, ¬ Step (complete normal) next) ∧
      (∀ next, ¬ QuotientScriptStep unitalCutRoots normal.written next) ∧
      normal.native = emitted read := by
  obtain ⟨last,path,terminal⟩ :=
    CertifiedPeakCompletion.reaches_normal rank (BaseStep check) source
  obtain ⟨state,rfl⟩ := Quotient.exists_rep last
  have noNative := native_terminal terminal
  obtain ⟨proof, atProof⟩ := Quotient.exists_rep state.native
  have representative : completedMixed proof = state.native := atProof
  have noReduct : ∀ next, ¬ CompletedMixedStep (completedMixed proof) next := by
    rw [representative]
    exact noNative
  have quote := NativeCutProof.completedMixedTerminal_quoted proof noReduct
  exact ⟨state,proof.normalReading,path,terminal,written_terminal replay terminal,
    atProof.symm.trans (congrArg completedMixed quote.symm)⟩

/-- Use the canonical written representative before producing the
native proof. This retains a genuine checked output at that origin. -/
noncomputable def canonicalCompiler (host : Host) : Compiler s decls :=
  fun origin => eliminateUnitalClass host (canonicalUnitalClass origin)

theorem canonicalCompiler_replays (host : Host) : ReplaysWritten (canonicalCompiler (s := s) (decls := decls) host) := by
  apply replaysWritten_of_compilerInvariant
  intro first next move
  have same := canonicalUnitalClass_eq_iff_join.mpr ⟨next, .single move, .refl _⟩
  exact congrArg (eliminateUnitalClass host) same

/-- In the canonical graph, written equality already determines the
native conversion class of every proof supported at that origin.
Thus the actual native witnesses give full reflection of written
unit/fusion equality in the joint completion. -/
theorem canonical_completed_join_iff_written (host : Host)
    {first next : Completed (canonicalCompiler (s := s) (decls := decls) host)} :
    ReductionJoin Step first next ↔ completedWrittenTag first = completedWrittenTag next := by
  refine ⟨fun joined => ((completed_join_iff_tags (canonicalCompiler_replays host)).mp joined).1, ?_⟩
  obtain ⟨before, rfl⟩ := Quotient.exists_rep first
  obtain ⟨after, rfl⟩ := Quotient.exists_rep next
  intro same
  have atCanonical := canonicalUnitalClass_eq_iff_join.mpr (writtenTag_iff_join.mp same)
  have sameProof : canonicalCompiler host before.written = canonicalCompiler host after.written :=
    congrArg (eliminateUnitalClass host) atCanonical
  obtain ⟨r,fromBefore,left⟩ := before.fits
  obtain ⟨q,fromAfter,right⟩ := after.fits
  have rEqQ := Option.some.inj (fromBefore.symm.trans (sameProof.trans fromAfter))
  exact (join_iff_written_and_native (canonicalCompiler_replays host)).mpr
    ⟨same, nativeJoin_trans left.symm (rEqQ.symm ▸ right)⟩

/-- Exact adequacy for the actual checked outputs of the canonical
written compiler, including the source origin of each result. -/
theorem canonical_emissions_join_iff_written (host : Host) {first next : CutSource s decls}
    {before after : SurfaceReading s} (left : eliminateCanonicalUnital host first = some before)
    (right : eliminateCanonicalUnital host next = some after) :
    ReductionJoin Step
      (complete (compileState (check := canonicalCompiler host) (origin := scriptClass first) left))
      (complete (compileState (check := canonicalCompiler host) (origin := scriptClass next) right)) ↔
        unitalScriptClass first = unitalScriptClass next :=
  canonical_completed_join_iff_written host

/-- Joint normalization of an accepted canonical emission ends at a
normal written script and a literal cut-free native proof. Quoting
its unital formation reproduces the observation at every receiver. -/
theorem canonical_emission_reaches_cutFree {host : Host} {written : CutSource s decls}
    {emission : SurfaceReading s} (accepted : eliminateCanonicalUnital host written = some emission) :
    ∃ (normal : State (canonicalCompiler host)) (read : SurfaceReading s),
      ReductionPath Step
        (complete (compileState (check := canonicalCompiler host) (origin := scriptClass written) accepted))
        (complete normal) ∧
      (∀ next, ¬ Step (complete normal) next) ∧
      (∀ next, ¬ QuotientScriptStep unitalCutRoots normal.written next) ∧
      normal.native = emitted read ∧
      ∀ receiver : Conversions,
        (ParameterSurface.decorated (unitalReading read).term).infer receiver = observeUnital host written := by
  let source := compileState (check := canonicalCompiler host) (origin := scriptClass written) accepted
  obtain ⟨normal,read,path,terminal,sourceNormal,proof⟩ :=
    reaches_terminal (canonicalCompiler_replays host) (complete source)
  have keepNative : nativeTag source = nativeTag normal := (path_preserves_tags path).2
  have native : NativeJoin source.native normal.native :=
    Quotient.exact (s := nativeConversionSetoid s) keepNative
  change NativeJoin (emitted emission) normal.native at native
  rw [proof] at native
  have same := NativeCutProof.completedMixedJoin_preserves_unital native
  rw [NativeCutProof.ofReading_inferred_exact, NativeCutProof.ofReading_inferred_exact] at same
  have observed : observeUnital host written = some emission.inferredMember := by
    rw [← eliminateCanonicalUnital_exact, accepted]
    rfl
  have canonical := observeUnital_fixed host written
  rw [observed] at canonical
  refine ⟨normal,read,path,terminal,sourceNormal,proof,fun _ => ?_⟩
  change some (unitalReading read).inferredMember = observeUnital host written
  rw [unitalReading_inferred, ← same, Option.some.inj canonical, observed]

section CheckedExamples

variable {host : Host}

/-- Existing identity-cut replay supplies a real source-origin move
between the new proof-carrying compiler states. -/
theorem normalizedIdentity_step {written : CutSource s decls} {read : SurfaceReading s}
    (accepted : eliminateUnital host written = some read) :
    ∃ after, ∃ checked : eliminateUnital host (.cut (identityCutContext decls) written) = some after,
      Step
        (complete (compileState (check := eliminateUnitalClass host)
          (origin := scriptClass (.cut (identityCutContext decls) written)) checked))
        (complete (compileState (check := eliminateUnitalClass host) (origin := scriptClass written) accepted)) := by
  obtain ⟨after, checked, joined⟩ := eliminateUnital_identityCut_mixedJoin accepted
  exact ⟨after,checked,complete_step (.written ⟨_,_,.root (.identity written),rfl,rfl⟩ joined)⟩

private theorem canonical_name (label : Nat) :
    canonicalUnitalClass (scriptClass (.name label : CutSource s decls)) = scriptClass (.name label) := by
  symm
  apply canonicalUnitalClass_unique (.refl _)
  apply (unitalClass_terminal_iff_noGeometricStep _).mpr
  intro next move
  cases move with
  | root redex => cases (show GeometricUnitalCut (.name label) _ from redex)

/-- Two genuinely accepted names whose canonical compiler payloads
join still have separate completed origins. -/
theorem same_native_distinct_origins (scope : Telescope c n) (decls : VariableDeclarations scope) :
    ∃ left right : State (canonicalCompiler (s := scope) (decls := decls) NamedReflection.identityPayloadHost),
      left.written = scriptClass (.name 0) ∧ right.written = scriptClass (.name 1) ∧
      NativeJoin left.native right.native ∧ ¬ ReductionJoin Step (complete left) (complete right) := by
  obtain ⟨a,b,readsA,readsB,joins,different⟩ := unitalCompiler_nameJoin_not_scriptEq scope decls
  have checkedA : canonicalCompiler NamedReflection.identityPayloadHost (scriptClass (.name 0 : CutSource scope decls)) = some a := by
    unfold canonicalCompiler
    rw [canonical_name]
    exact readsA
  have checkedB : canonicalCompiler NamedReflection.identityPayloadHost (scriptClass (.name 1 : CutSource scope decls)) = some b := by
    unfold canonicalCompiler
    rw [canonical_name]
    exact readsB
  let left := compileState checkedA
  let right := compileState checkedB
  exact ⟨left,right,rfl,rfl,joins,fun joined => different (join_reflects joined).1⟩

end CheckedExamples

end OriginCompletion

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
