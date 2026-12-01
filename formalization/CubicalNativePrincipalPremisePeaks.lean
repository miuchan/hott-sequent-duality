import CubicalNativeBoundaryComputation
import CubicalNativePathSpecializationReplay

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof

open FormationCompiler (Derivation)
open NativeJudgement (CompatibleStep)
open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionJoin ReductionPath)
open CutBoundary (KanOperands KanPremises FullWall upperWallCut upperWallFrame)
open DependentPaths (endpointSite)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n}

theorem allowCuts_formation {A : Small c} {a : Section A} (proof : NativeJudgement false s a) :
    proof.allowCuts.formation = proof.formation := by
  rw [← proof.allowCuts.eliminate_formation, NativeJudgement.allowCuts_eliminate]

theorem premise_path_formation {core : NativeJudgement.RootRelation} (sound : core.PreservesFormation)
    {A : Small c} {a : Section A} {first next : NativeJudgement true s a}
    (path : ReductionPath (CompatibleStep core) first next) :
    first.formation = next.formation := by
  induction path with
  | refl => rfl
  | more step _ rest => exact (step.preserves_formation sound).trans rest

theorem packed_premise_path {core : NativeJudgement.RootRelation}
    {A : Small c} {a : Section A} {first next : NativeJudgement true s a}
    (path : ReductionPath (CompatibleStep core) first next) :
    ReductionPath (ContextualComputation core) ⟨A, a, first⟩ ⟨A, a, next⟩ :=
  path.lift (next := ContextualComputation core) (NativeCutProof.mk A a)
    (fun step => .single (.inr (.atProof step)))

theorem structural_contractions {core : NativeJudgement.RootRelation} (proof : NativeCutProof s) :
    ReductionPath (ContextualComputation core) proof ⟨proof.type, proof.member, proof.proof.normalizeCuts.allowCuts⟩ := by
  have trail := proof.reaches_normalReading
  rw [ofReading_normalReading] at trail
  exact trail.lift id (fun step => .single (.inl step))

private theorem glue_root_included {core : NativeJudgement.RootRelation} (includes : gluePackedRoots.align.Subset core)
    {first next : NativeCutProof s} (step : GlueBeta first next) : ContextualComputation core first next :=
  .inr ((gluePackedRoots.compatible step step.preserves_inferredMember).weakenRoots includes)

section Glue

variable {formed : DependentGlue.Formation c}
  {whole : Section formed.input.base} {side : Section formed.input.part}
  (base : NativeJudgement false s whole)
  (part : NativeJudgement false (.face s formed.input.face) side)
  (selected : base.formation = formed.base)
  {nextBase : NativeJudgement true s whole}
  {nextPart : NativeJudgement true (.face s formed.input.face) side}
  {core : NativeJudgement.RootRelation}
  (sound : core.PreservesFormation) (includes : gluePackedRoots.align.Subset core)
  (basePath : ReductionPath (CompatibleStep core) base.allowCuts nextBase)
  (partPath : ReductionPath (CompatibleStep core) part.allowCuts nextPart)

include selected sound includes basePath partPath

/-- The checked Glue root joins contextual computation in either
premise at arbitrary depth. A premise principal may create cuts.
The premises explicitly contract those cuts before the root replays. -/
theorem glue_checked_premises_peak (fit : DependentGlue.Compatible formed.input whole side) :
    let source := glueRedex formed base part fit
    let rootTarget : NativeCutProof s := ⟨_, whole, base.allowCuts⟩
    let nestedTarget : NativeCutProof s := ⟨_, _, .unglue formed (.glue formed nextBase nextPart fit)⟩
    GlueBeta source rootTarget ∧ ReductionPath (ContextualComputation core) source nestedTarget ∧
      ReductionJoin (ContextualComputation core) rootTarget nestedTarget := by
  intro source rootTarget nestedTarget
  have root : GlueBeta source rootTarget := .checked formed base part fit selected
  have left := basePath.lift
    (fun proof => NativeJudgement.unglue formed (.glue formed proof part.allowCuts fit))
    (fun step => ReductionPath.single (CompatibleStep.unglue formed (.glueBase formed part.allowCuts fit step)))
  have right := partPath.lift
    (fun proof => NativeJudgement.unglue formed (.glue formed nextBase proof fit))
    (fun step => ReductionPath.single (CompatibleStep.unglue formed (.gluePart formed nextBase fit step)))
  have coreTrail : ReductionPath (ContextualComputation core) source nestedTarget :=
    packed_premise_path (left.trans right)
  have exactBase : nextBase.normalizeCuts.formation = formed.base :=
    nextBase.normalizeCuts_formation.trans ((premise_path_formation sound basePath).symm.trans
      ((allowCuts_formation base).trans selected))
  have normalTarget : NativeCutProof.mk nestedTarget.type nestedTarget.member nestedTarget.proof.normalizeCuts.allowCuts =
      glueRedex formed nextBase.normalizeCuts nextPart.normalizeCuts fit := rfl
  have replay : GlueBeta (glueRedex formed nextBase.normalizeCuts nextPart.normalizeCuts fit)
      ⟨_, whole, nextBase.normalizeCuts.allowCuts⟩ :=
    .checked formed nextBase.normalizeCuts nextPart.normalizeCuts fit exactBase
  have pathInner := structural_contractions (core := core) nestedTarget
  rw [normalTarget] at pathInner
  exact ⟨root, coreTrail, _, (packed_premise_path basePath).trans (structural_contractions ⟨_, whole, nextBase⟩),
    pathInner.trans (.single (glue_root_included includes replay))⟩

/-- The same diagram works when the original checked Glue base
contains the registered identity conversion, and the root returns its
underlying proof. No unrelated conversion is removed. -/
theorem glue_identity_premises_peak
    (fit : DependentGlue.Compatible formed.input (convert (FibrantIso.identity _) whole) side) :
    let source := glueRedex formed (.convert formed.base (FibrantIso.identity _) base) part fit
    let rootTarget : NativeCutProof s := ⟨_, whole, base.allowCuts⟩
    let nestedTarget : NativeCutProof s := ⟨_, _, .unglue formed
      (.glue formed (.convert formed.base (FibrantIso.identity _) nextBase) nextPart fit)⟩
    GlueBeta source rootTarget ∧ ReductionPath (ContextualComputation core) source nestedTarget ∧
      ReductionJoin (ContextualComputation core) rootTarget nestedTarget := by
  intro source rootTarget nestedTarget
  have root : GlueBeta source rootTarget := .identity formed base part fit selected
  let wrapped (proof : NativeJudgement true s whole) :=
    NativeJudgement.convert formed.base (FibrantIso.identity _) proof
  have left := basePath.lift
    (fun proof => NativeJudgement.unglue formed (.glue formed (wrapped proof) part.allowCuts fit))
    (fun step => ReductionPath.single (CompatibleStep.unglue formed
      (.glueBase formed part.allowCuts fit (.convert formed.base (FibrantIso.identity _) step))))
  have right := partPath.lift
    (fun proof => NativeJudgement.unglue formed (.glue formed (wrapped nextBase) proof fit))
    (fun step => ReductionPath.single (CompatibleStep.unglue formed (.gluePart formed (wrapped nextBase) fit step)))
  have coreTrail : ReductionPath (ContextualComputation core) source nestedTarget :=
    packed_premise_path (left.trans right)
  have exactBase : nextBase.normalizeCuts.formation = formed.base :=
    nextBase.normalizeCuts_formation.trans ((premise_path_formation sound basePath).symm.trans
      ((allowCuts_formation base).trans selected))
  have normalTarget : NativeCutProof.mk nestedTarget.type nestedTarget.member nestedTarget.proof.normalizeCuts.allowCuts =
      glueRedex formed (.convert formed.base (FibrantIso.identity _) nextBase.normalizeCuts) nextPart.normalizeCuts fit := rfl
  have replay : GlueBeta
      (glueRedex formed (.convert formed.base (FibrantIso.identity _) nextBase.normalizeCuts) nextPart.normalizeCuts fit)
      ⟨_, whole, nextBase.normalizeCuts.allowCuts⟩ :=
    .identity formed nextBase.normalizeCuts nextPart.normalizeCuts fit exactBase
  have pathInner := structural_contractions (core := core) nestedTarget
  rw [normalTarget] at pathInner
  exact ⟨root, coreTrail, _, (packed_premise_path basePath).trans (structural_contractions ⟨_, whole, nextBase⟩),
    pathInner.trans (.single (glue_root_included includes replay))⟩

end Glue

private theorem kan_root_included {core : NativeJudgement.RootRelation} (includes : kanFullPackedRoots.align.Subset core)
    {first next : NativeCutProof s} (step : KanFullBeta first next) : ContextualComputation core first next :=
  .inr ((kanFullPackedRoots.compatible step step.preserves_inferredMember).weakenRoots includes)

/-- The full-wall rule discards its cap proof. Compatible principal
computation inside the cap nevertheless replays the exact registered
cap conversion and fits the original, literally unchanged wall table. -/
theorem fullKan_cap_premises_peak {host : Host}
    {ambient : Lexical.TypeReading (Russell.UATransport.intervalProduct c)}
    {cap : SurfaceReading s} {box : KanOperands s} (checked : KanPremises host.lexical ambient cap box)
    (decls : VariableDeclarations s) (index : Fin box.arity) (full : FullWall (box.guards index))
    {core : NativeJudgement.RootRelation} (sound : core.PreservesFormation) (includes : kanFullPackedRoots.align.Subset core)
    {nextCap : NativeJudgement true s cap.member}
    (capPath : ReductionPath (CompatibleStep core) cap.term.read.allowCuts nextCap) :
    ∃ movedCap : NativeJudgement true s checked.lower.member,
      ReductionPath (CompatibleStep core) checked.lower.term.read.allowCuts movedCap ∧
      let source := ofReading checked.result
      let fullTarget := fullKanCut decls checked index full
      let nestedTarget : NativeCutProof s := ⟨_, _, .kan box.faces ambient.expected.form movedCap
        (fun i => (checked.walls i).term.read.allowCuts) checked.fits⟩
      KanFullBeta source fullTarget ∧ ReductionPath (ContextualComputation core) source nestedTarget ∧
        ReductionJoin (ContextualComputation core) fullTarget nestedTarget := by
  cases checked with
  | mk lower walls capAt wallsAt boundary offered fit =>
    let capForm := Derivation.pull ambient.expected.form (endpointSite c false)
    obtain ⟨iso, query, rfl⟩ := (cap.coerce_exact host.lexical.conversions capForm lower).mp capAt
    let wrap (proof : NativeJudgement true s cap.member) := NativeJudgement.convert capForm iso proof
    have liftedCap := capPath.lift wrap (fun step => ReductionPath.single (CompatibleStep.convert capForm iso step))
    refine ⟨wrap nextCap, liftedCap, ?_⟩
    intro source fullTarget nestedTarget
    let old : KanPremises host.lexical ambient cap box :=
      ⟨_, walls, capAt, wallsAt, boundary, offered, fit⟩
    let nextReading := SurfaceReading.ofDecorated nextCap.normalizeCuts.quoteDecorated
    have selectedFormation : nextReading.formation = cap.formation := by
      change nextCap.normalizeCuts.quoteDecorated.read.formation = _
      rw [NativeJudgement.quoteDecorated_read, NativeJudgement.normalizeCuts_formation,
        ← premise_path_formation sound capPath, allowCuts_formation]
    let nextLower : SurfaceAt s capForm := ⟨_, .convert capForm iso nextReading.term, rfl⟩
    have nextAt : nextReading.coerce host.lexical.conversions capForm = some nextLower :=
      (nextReading.coerce_exact _ _ nextLower).mpr ⟨iso, by rw [selectedFormation]; exact query, rfl⟩
    let updated : KanPremises host.lexical ambient nextReading box :=
      ⟨nextLower, walls, nextAt, wallsAt, boundary, offered, fit⟩
    have original : KanFullBeta source fullTarget := .contract decls old index full
    have capInside := liftedCap.lift
      (fun proof => NativeJudgement.kan box.faces ambient.expected.form proof
        (fun i => (walls i).term.read.allowCuts) fit)
      (fun step => ReductionPath.single (CompatibleStep.kanCap box.faces ambient.expected.form
        (fun i => (walls i).term.read.allowCuts) fit step))
    have headTrail : ReductionPath (ContextualComputation core) source nestedTarget :=
      packed_premise_path capInside
    have exactNormalized : NativeCutProof.mk nestedTarget.type nestedTarget.member nestedTarget.proof.normalizeCuts.allowCuts =
        ofReading updated.result := by
      simp only [nestedTarget, wrap, NativeJudgement.normalizeCuts, NativeJudgement.allowCuts,
        NativeJudgement.normalizeCuts_allowCuts, ofReading, updated, KanPremises.result,
        nextLower, nextReading, SurfaceReading.ofDecorated, ParameterDecorated.read, NativeJudgement.quoteDecorated_read]
    have replay : KanFullBeta (ofReading updated.result) fullTarget := .contract decls updated index full
    have normalize := structural_contractions (core := core) nestedTarget
    rw [exactNormalized] at normalize
    exact ⟨original, headTrail, fullTarget, .refl _, normalize.trans (.single (kan_root_included includes replay))⟩

def recheckedAt {A : Small c} (form : Derivation c A) {value : Section A}
    (native : NativeJudgement true s value) (formation : native.formation = form) : SurfaceAt s form :=
  ⟨value, native.normalizeCuts.quoteDecorated, by
    rw [NativeJudgement.quoteDecorated_read]
    exact native.normalizeCuts_formation.trans formation⟩

structure ConvertedPremiseReplay {A : Small c} (registry : Conversions)
    (form : Derivation c A) (before : SurfaceAt s form) where
  raw : SurfaceReading s
  proof : NativeJudgement true s before.member
  formation : proof.formation = form
  selected : raw.coerce registry form = some (recheckedAt form proof formation)

theorem replay_converted_premise {A : Small c} (registry : Conversions)
    (form : Derivation c A) (before : SurfaceReading s) (selected : SurfaceAt s form)
    (accepted : before.coerce registry form = some selected)
    {core : NativeJudgement.RootRelation} (sound : core.PreservesFormation)
    {next : NativeJudgement true s before.member}
    (path : ReductionPath (CompatibleStep core) before.term.read.allowCuts next) :
    ∃ exact : ConvertedPremiseReplay registry form selected,
      ReductionPath (CompatibleStep core) selected.term.read.allowCuts exact.proof := by
  obtain ⟨iso, query, rfl⟩ := (before.coerce_exact registry form selected).mp accepted
  let raw := SurfaceReading.ofDecorated next.normalizeCuts.quoteDecorated
  have same : raw.formation = before.formation := by
    change next.normalizeCuts.quoteDecorated.read.formation = _
    rw [NativeJudgement.quoteDecorated_read, NativeJudgement.normalizeCuts_formation,
      ← premise_path_formation sound path, allowCuts_formation]
  let target := NativeJudgement.convert form iso next
  refine ⟨⟨raw, target, rfl, ?_⟩, ?_⟩
  · exact (raw.coerce_exact registry form _).mpr ⟨iso, by rw [same]; exact query, rfl⟩
  · exact path.lift (NativeJudgement.convert form iso)
      (fun move => .single (CompatibleStep.convert form iso move))

private theorem replacePremise_at {I : Type} [DecidableEq I] {P : I → Type u}
    (before : ∀ i, P i) (focus : I) (replacement : P focus) :
    replacePremise before focus replacement focus = replacement := by
  unfold replacePremise
  rw [dite_eq_left (Eq.refl focus)]

private theorem replacePremise_original {I : Type} [DecidableEq I] {P : I → Type u}
    (before : ∀ i, P i) (focus : I) :
    replacePremise before focus (before focus) = before := by
  funext i
  by_cases focused : i = focus
  · subst i
    exact replacePremise_at before focus (before focus)
  · simp only [replacePremise, dite_eq_right focused]

/-- The inner principal path may be in any wall, including the wall
actually selected at the full face. Replay reconstructs the checked
table with the same ordered guards and exact native sections. On the
full-wall-first arm, only the selected row's path moves through its
own upper cut and canonical conversion. -/
theorem fullKan_wall_premises_peak {host : Host}
    {ambient : Lexical.TypeReading (Russell.UATransport.intervalProduct c)}
    {cap : SurfaceReading s} {box : KanOperands s} (checked : KanPremises host.lexical ambient cap box)
    (decls : VariableDeclarations s) (index focus : Fin box.arity) (full : FullWall (box.guards index))
    {core : NativeJudgement.RootRelation} (sound : core.PreservesFormation) (includes : kanFullPackedRoots.align.Subset core)
    {next : NativeJudgement true (.dimension (.face s (box.faces focus).face)) (box.terms focus).member}
    (wallPath : ReductionPath (CompatibleStep core) (box.terms focus).term.read.allowCuts next) :
    ∃ movedWall : NativeJudgement true (.dimension (.face s (box.faces focus).face)) (checked.walls focus).member,
      ReductionPath (CompatibleStep core) (checked.walls focus).term.read.allowCuts movedWall ∧
      let originalWalls := fun i => (checked.walls i).term.read.allowCuts
      let updatedWalls := replacePremise originalWalls focus movedWall
      let source := ofReading checked.result
      let fullTarget := fullKanCut decls checked index full
      let nestedTarget : NativeCutProof s := ⟨_, _, .kan box.faces ambient.expected.form checked.lower.term.read.allowCuts
        updatedWalls checked.fits⟩
      KanFullBeta source fullTarget ∧ ReductionPath (ContextualComputation core) source nestedTarget ∧
        ReductionJoin (ContextualComputation core) fullTarget nestedTarget := by
  let wallForm (i : Fin box.arity) := Derivation.pull ambient.expected.form (box.faces i).includeInterval
  obtain ⟨replay, moved⟩ := replay_converted_premise host.lexical.conversions (wallForm focus)
    (box.terms focus) (checked.walls focus) (checked.wallsChecked focus) sound wallPath
  refine ⟨replay.proof, moved, ?_⟩
  intro originalWalls updatedWalls source fullTarget nestedTarget
  have focusedProof : updatedWalls focus = replay.proof := replacePremise_at originalWalls focus replay.proof
  have otherProof (i : Fin box.arity) (different : i ≠ focus) : updatedWalls i = originalWalls i := by
    simp only [updatedWalls, replacePremise, dite_eq_right different]
  have paths (i : Fin box.arity) : ReductionPath (CompatibleStep core) (originalWalls i) (updatedWalls i) := by
    by_cases same : i = focus
    · subst i
      rw [focusedProof]
      exact moved
    · rw [otherProof i same]
      exact .refl _
  have preserved (i : Fin box.arity) : (updatedWalls i).formation = wallForm i :=
    (premise_path_formation sound (paths i)).symm.trans
      ((allowCuts_formation (checked.walls i).term.read).trans (checked.walls i).formation)
  let nextBox : KanOperands s := ⟨box.arity, box.guards, replacePremise box.terms focus replay.raw⟩
  let nextTable (i : Fin box.arity) := recheckedAt (wallForm i) (updatedWalls i) (preserved i)
  have wallChecked (i : Fin box.arity) : nextBox.checkAt host.lexical.conversions ambient.expected.form i = some (nextTable i) := by
    by_cases focused : i = focus
    · subst i
      simpa only [KanOperands.checkAt, nextBox, replacePremise_at, nextTable, focusedProof] using replay.selected
    · have same : nextTable i = checked.walls i := by
        simp only [nextTable, otherProof i focused, originalWalls, recheckedAt,
          NativeJudgement.normalizeCuts_allowCuts, ParameterDecorated.read_quoteDecorated]
        rfl
      rw [same]
      simpa only [KanOperands.checkAt, nextBox, replacePremise, dite_eq_right focused] using checked.wallsChecked i
  let refreshed : KanPremises host.lexical ambient cap nextBox :=
    ⟨checked.lower, nextTable, checked.capChecked, wallChecked, checked.boundary, checked.offered, checked.fits⟩
  have nestedTrail : ReductionPath (ContextualComputation core) source nestedTarget := by
    let fill (proof : NativeJudgement true (.dimension (.face s (box.faces focus).face)) (checked.walls focus).member) :=
      NativeJudgement.kan box.faces ambient.expected.form checked.lower.term.read.allowCuts
        (replacePremise originalWalls focus proof) checked.fits
    have under {first next} (step : CompatibleStep core first next) : CompatibleStep core (fill first) (fill next) := by
      apply CompatibleStep.kanWall box.faces ambient.expected.form checked.lower.term.read.allowCuts checked.fits focus
      · simpa only [replacePremise_at] using step
      · intro i off
        simp only [replacePremise, dite_eq_right off]
    have trail := packed_premise_path (moved.lift fill (fun edge => .single (under edge)))
    have old : replacePremise originalWalls focus (checked.walls focus).term.read.allowCuts = originalWalls :=
      replacePremise_original originalWalls focus
    simpa only [fill, old, source, nestedTarget, ofReading, KanPremises.result, SurfaceReading.ofDecorated,
      ParameterDecorated.read, NativeJudgement.allowCuts] using trail
  have normalized : NativeCutProof.mk nestedTarget.type nestedTarget.member nestedTarget.proof.normalizeCuts.allowCuts =
      ofReading refreshed.result := by
    simp only [nestedTarget, NativeJudgement.normalizeCuts, NativeJudgement.allowCuts, NativeJudgement.normalizeCuts_allowCuts,
      ofReading, refreshed, KanPremises.result, nextTable, recheckedAt, SurfaceReading.ofDecorated,
      ParameterDecorated.read, NativeJudgement.quoteDecorated_read]
    rfl
  have fromNested := structural_contractions (core := core) nestedTarget
  rw [normalized] at fromNested
  have replayFull : KanFullBeta (ofReading refreshed.result) (fullKanCut decls refreshed index full) :=
    .contract decls refreshed index full
  have fromFull : ReductionPath (ContextualComputation core) fullTarget (fullKanCut decls refreshed index full) := by
    let cut := upperWallCut decls (box.guards index) full
    let comparison := upperWallFrame decls (box.guards index) full ambient.expected.type
    let form := Derivation.pull ambient.expected.form (endpointSite c true)
    have selectedTrail := (packed_premise_path (paths index)).trans
      (structural_contractions (core := core) ⟨_, _, updatedWalls index⟩)
    let fill (proof : NativeJudgement true (.dimension (.face s (box.faces index).face)) (checked.walls index).member) :=
      NativeJudgement.convert form comparison.identityIso
        (NativeJudgement.substitute (newScope := s) rfl cut.geometry.code proof)
    have through := contextualComputation_path_underPremise fill
      (fun edge => CompatibleStep.convert form comparison.identityIso (CompatibleStep.underCut cut.geometry.code edge))
      selectedTrail
    simpa only [fullTarget, fullKanCut, refreshed, nextTable, recheckedAt, NativeJudgement.quoteDecorated_read] using through
  exact ⟨.contract decls checked index full, nestedTrail, _, fromFull,
    fromNested.trans (.single (kan_root_included includes replayFull))⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof
