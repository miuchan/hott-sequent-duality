import CubicalLexicalDirectSelectedEndpointRecovery

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionJoin ReductionPath)

variable {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}
variable {host : Host}

namespace PrincipalSelectionProfile

/-- Use exactly the result of the existing principal selector. -/
def selectedMoves (profile : PrincipalSelectionProfile host) (first next : CutSource scope decls) : Prop :=
  (profile.next first).map Subtype.val = some next

def selectedRules (profile : PrincipalSelectionProfile host) : RootRelation := ⟨profile.selectedMoves⟩

variable (profile : PrincipalSelectionProfile host)

theorem selected_principal {first next : CutSource scope decls} (move : profile.selectedMoves first next) :
    PrincipalRoot host first next := by
  obtain ⟨found, _, rfl⟩ := Option.map_eq_some_iff.mp move
  exact found.property.1

theorem selected_sound : RootSound profile.selectedRules host :=
  fun move => (profile.selected_principal move).toEquality

theorem selected_decreases : RootDecreasing profile.selectedRules :=
  fun move => principalRules_decrease host (profile.selected_principal move)

private theorem selected_excludes_intro : ExcludesPrincipalIntro profile.selectedRules := by
  intro _ _ _ _ source target move shell
  cases profile.selected_principal move <;> exact shell

private theorem selected_deterministic {source first next : CutSource scope decls}
    (left : profile.selectedMoves source first) (right : profile.selectedMoves source next) : first = next :=
  Option.some.inj (left.symm.trans right)

private theorem beta_read {source : CutSource scope decls} (atBeta : source.IsBetaHead) :
    (profile.next source).map Subtype.val = (selectBetaHeadRoot host source).map Subtype.val := by
  cases source <;> first | exact atBeta.elim | rfl | skip
  case apply fn arg => cases fn <;> rfl
  case pathApply position term => cases term <;> rfl

theorem includesBeta {source target : CutSource scope decls} (move : selectedBetaMoves host source target) :
    profile.selectedMoves source target :=
  (profile.beta_read (selectedBeta_in_written move).2.1).trans move

private theorem onKan {arity : Nat} {family : Expr .formation count (scope.dimensionCount + 1)}
    {cap : CutSource scope decls} {guards : Fin arity → WrittenFace scope}
    {walls : ∀ i, WallSource (decls := decls) guards i} {target : CutSource scope decls} :
    profile.selectedMoves (.compose family cap guards walls) target ↔
      profile.kan.selectedMoves (.compose family cap guards walls) target := by
  simp only [selectedMoves, FiniteKanProfile.selectedMoves, PrincipalSelectionProfile.next, Option.map_map]
  rfl

theorem includesKan {source target : CutSource scope decls} (move : profile.kan.selectedMoves source target) :
    profile.selectedMoves source target := by
  have listed := profile.kan.selectedMoves_listed move
  cases source <;> first | exact listed.elim | exact profile.onKan.mpr move

variable {rule : RootRelation}
variable (retains : ∀ {c n} {s : Telescope c n} {ds : VariableDeclarations s} {a b : CutSource s ds},
  profile.selectedMoves a b → rule.moves a b) (sound : RootSound rule host)

section Pair

variable {domain : Small context} {family : Small domain.family.total}
variable {head : Derivation context domain} {tail : Derivation _ family}
variable {lhs rhs newLhs newRhs : CutSource scope decls}

private theorem firstChoice (checked : PairPremises host head tail lhs rhs) :
    (profile.next (.first (.pair head tail lhs rhs))).map Subtype.val =
      (findAnnotation profile.kan.tests decls (profile.annotations scope) ⟨domain, head⟩).map
        (fun found => .ascribeBuilt found.code lhs) := by
  rw [PrincipalSelectionProfile.next, selectFirstRoot, checkPairPremises_complete checked]
  simp [Option.bind_eq_bind, Option.bind_some, Function.comp_def]
  exact Option.map_eq_bind.symm

private theorem secondChoice (checked : PairPremises host head tail lhs rhs) :
    (profile.next (.second (.pair head tail lhs rhs))).map Subtype.val =
      (findAnnotation profile.kan.tests decls (profile.annotations scope) ⟨_, .pull tail checked.left.member.member⟩).map
        (fun found => .ascribeBuilt found.code rhs) := by
  rw [PrincipalSelectionProfile.next, selectSecondRoot, checkPairPremises_complete checked]
  simp [Option.bind_eq_bind, Option.bind_some, Function.comp_def]
  exact Option.map_eq_bind.symm

include retains sound in
private theorem replayFirst (checked : PairPremises host head tail lhs rhs)
    {selected : CutSource scope decls} (choice : profile.selectedMoves (.first (.pair head tail lhs rhs)) selected)
    (left : ContextSteps rule lhs newLhs) (right : ContextSteps rule rhs newRhs) :
    ReductionJoin (ContextStep rule) selected (.first (.pair head tail newLhs newRhs)) := by
  obtain ⟨updated, _⟩ := checked.replayOperands (left.toEquality sound)
    (right.toEquality sound)
  have picked := (profile.firstChoice checked).symm.trans choice
  obtain ⟨annotation, exact, rfl⟩ := Option.map_eq_some_iff.mp picked
  have moved : profile.selectedMoves (.first (.pair head tail newLhs newRhs)) (.ascribeBuilt annotation.code newLhs) :=
    (profile.firstChoice updated).trans (by rw [exact]; rfl)
  exact ⟨_, left.lift (ascribeBuilt annotation.code) (fun step => .single (.ascribeBuilt _ step)), .single (.root (retains moved))⟩

include retains sound in
private theorem replaySecond (checked : PairPremises host head tail lhs rhs)
    {selected : CutSource scope decls} (choice : profile.selectedMoves (.second (.pair head tail lhs rhs)) selected)
    (left : ContextSteps rule lhs newLhs) (right : ContextSteps rule rhs newRhs) :
    ReductionJoin (ContextStep rule) selected (.second (.pair head tail newLhs newRhs)) := by
  obtain ⟨updated, sameLeft⟩ := checked.replayOperands (left.toEquality sound)
    (right.toEquality sound)
  have picked := (profile.secondChoice checked).symm.trans choice
  obtain ⟨annotation, exact, rfl⟩ := Option.map_eq_some_iff.mp picked
  have moved : profile.selectedMoves (.second (.pair head tail newLhs newRhs)) (.ascribeBuilt annotation.code newRhs) :=
    (profile.secondChoice updated).trans (by rw [← sameLeft, exact]; rfl)
  exact ⟨_, right.lift (ascribeBuilt annotation.code) (fun step => .single (.ascribeBuilt _ step)), .single (.root (retains moved))⟩

end Pair

section Glue

variable {formed : DependentGlue.Formation context} {base newBase : CutSource scope decls}
variable {part newPart : CutSource (.face scope formed.input.face) (decls.faceExtension formed.input.face)}

private theorem exactReading_present (tests : KanRootTests host) (read : SurfaceReading scope)
    (goal : ExpectedType context) :
    (checkExactReading tests read goal).isSome ↔ (⟨read.type, read.formation⟩ : ExpectedType context) = goal := by
  unfold checkExactReading
  dsimp only
  split <;> simp_all

private theorem identityAvailability (tests : KanRootTests host) (checked : CheckedGlueHead host formed base part) :
    (checked.identityRoot tests).isSome ↔
      (⟨checked.whole.type, checked.whole.formation⟩ : ExpectedType context) = ⟨formed.input.base, formed.base⟩ ∧
      host.lexical.conversions.query formed.base formed.base = some (FibrantIso.identity formed.input.base) := by
  cases found : checkExactReading tests checked.whole ⟨formed.input.base, formed.base⟩ with
  | none =>
    have rejected : (⟨checked.whole.type, checked.whole.formation⟩ : ExpectedType context) ≠
        ⟨formed.input.base, formed.base⟩ := by
      intro same
      have expected := (exactReading_present tests checked.whole _).mpr same
      rw [found] at expected
      contradiction
    simp [CheckedGlueHead.identityRoot, found, rejected]
  | some exactBase =>
    have accepted := (exactReading_present tests checked.whole ⟨formed.input.base, formed.base⟩).mp
      (by rw [found]; rfl)
    have form := exactBase.val.formation
    change exactBase.val.term.read.formation = formed.base at form
    by_cases written : host.lexical.conversions.query formed.base formed.base = some (FibrantIso.identity formed.input.base)
    · have offer : host.lexical.conversions.query exactBase.val.term.read.formation formed.base =
          some (FibrantIso.identity formed.input.base) := form.symm ▸ written
      simp [CheckedGlueHead.identityRoot, found, accepted, written, offer]
    · have noOffer : host.lexical.conversions.query exactBase.val.term.read.formation formed.base ≠
          some (FibrantIso.identity formed.input.base) := form.symm ▸ written
      simp [CheckedGlueHead.identityRoot, found, accepted, written, noOffer]

private theorem glueChoice (checked : CheckedGlueHead host formed base part) :
    (profile.next (.unglue (.glue formed base part))).map Subtype.val =
      if (checked.identityRoot profile.kan.tests).isSome then some base else
        (findAnnotation profile.kan.tests decls (profile.annotations scope) ⟨formed.input.base, formed.base⟩).map
          (fun found => .ascribeBuilt found.code base) := by
  rw [PrincipalSelectionProfile.next, checkGlueHead_complete checked]
  simp only [Option.bind_eq_bind, Option.bind_some]
  cases checked.identityRoot profile.kan.tests <;>
    simp [CheckedGlueHead.annotationRoot, Option.map_map, Function.comp_def]

include retains sound in
private theorem replayGlue (checked : CheckedGlueHead host formed base part)
    {selected : CutSource scope decls} (choice : profile.selectedMoves (.unglue (.glue formed base part)) selected)
    (left : ContextSteps rule base newBase) (right : ContextSteps rule part newPart) :
    ReductionJoin (ContextStep rule) selected (.unglue (.glue formed newBase newPart)) := by
  obtain ⟨afterBase, baseAt, baseEq⟩ := (left.toEquality sound).transport checked.baseAt
  obtain ⟨afterPart, partAt, partEq⟩ := (right.toEquality sound).transport checked.partAt
  obtain ⟨boundary⟩ := replayGlueOperands checked.boundary baseEq partEq
  let updated : CheckedGlueHead host formed newBase newPart := ⟨afterBase, afterPart, baseAt, partAt, boundary⟩
  have same : (⟨checked.whole.type, checked.whole.formation⟩ : ExpectedType context) =
      ⟨updated.whole.type, updated.whole.formation⟩ :=
    congrArg (fun value : InferredMember context => (⟨value.type, value.formation⟩ : ExpectedType context)) baseEq
  have status : (checked.identityRoot profile.kan.tests).isSome ↔ (updated.identityRoot profile.kan.tests).isSome := by
    rw [identityAvailability, identityAvailability, same]
  have selectedFrom := (profile.glueChoice checked).symm.trans choice
  by_cases available : (checked.identityRoot profile.kan.tests).isSome
  · rw [ite_eq_left available] at selectedFrom
    have selectedIsBase := Option.some.inj selectedFrom
    have moved : profile.selectedMoves (.unglue (.glue formed newBase newPart)) newBase :=
      (profile.glueChoice updated).trans (ite_eq_left (status.mp available))
    exact ⟨_, selectedIsBase ▸ left, .single (.root (retains moved))⟩
  · rw [ite_eq_right available] at selectedFrom
    obtain ⟨annotation, exact, rfl⟩ := Option.map_eq_some_iff.mp selectedFrom
    have moved : profile.selectedMoves (.unglue (.glue formed newBase newPart)) (.ascribeBuilt annotation.code newBase) :=
      (profile.glueChoice updated).trans (by rw [ite_eq_right (fun yes => available (status.mpr yes)), exact]; rfl)
    exact ⟨_, left.lift (ascribeBuilt annotation.code) (fun step => .single (.ascribeBuilt _ step)), .single (.root (retains moved))⟩

include retains sound in
private theorem gluePeak
    (excludes : ExcludesPrincipalIntro rule)
    (sameRoot : ∀ {c n} {s : Telescope c n} {ds : VariableDeclarations s} {a b d : CutSource s ds},
      profile.selectedMoves a b → rule.moves a d → b = d)
    (checked : CheckedGlueHead host formed base part)
    {selected target : CutSource scope decls}
    (choice : profile.selectedMoves (.unglue (.glue formed base part)) selected)
    (competing : ContextStep rule (.unglue (.glue formed base part)) target) :
    ReductionJoin (ContextStep rule) selected target := by
  cases competing with
  | root other => exact sameRoot choice other ▸ ReductionJoin.refl _ _
  | unglue inside =>
    cases inside with
    | root impossible => exact (excludes impossible True.intro).elim
    | glueBase _ _ step => exact profile.replayGlue retains sound checked choice (.single step) (.refl _)
    | gluePart _ _ step => exact profile.replayGlue retains sound checked choice (.refl _) (.single step)

end Glue

include retains sound in
private theorem betaPeak
    (excludes : ExcludesPrincipalIntro rule)
    (sameRoot : ∀ {c n} {s : Telescope c n} {ds : VariableDeclarations s} {a b d : CutSource s ds},
      profile.selectedMoves a b → rule.moves a d → b = d)
    {source left right : CutSource scope decls}
    (choice : profile.selectedMoves source left) (atBeta : source.IsBetaHead)
    (competing : ContextStep rule source right) :
    ReductionJoin (ContextStep rule) left right :=
  selectedBeta_peak_with (fun move => retains (profile.includesBeta move)) sound excludes
    (fun first next => sameRoot (profile.includesBeta first) next) ((profile.beta_read atBeta).symm.trans choice) competing

include retains sound in
/-- A selected principal contraction joins every compatible step of
a sound extension with the same selected root reducts and intact introductions. -/
theorem selected_rootPeak_with
    (excludes : ExcludesPrincipalIntro rule)
    (sameRoot : ∀ {c n} {s : Telescope c n} {ds : VariableDeclarations s} {a b d : CutSource s ds},
      profile.selectedMoves a b → rule.moves a d → b = d)
    {source left right : CutSource scope decls}
    (choice : profile.selectedMoves source left) (competing : ContextStep rule source right) :
    ReductionJoin (ContextStep rule) left right := by
  cases profile.selected_principal choice with
  | lambda _ _ _ _ | path _ _ | declaredPath _ _ _ _ _ _ | endpoint _ _ _ _ _ _ _ _ _ =>
    exact profile.betaPeak retains sound excludes sameRoot choice True.intro competing
  | first pair formed =>
    cases competing with
    | root other => exact sameRoot choice other ▸ ReductionJoin.refl _ _
    | first inner =>
      cases inner with
      | root impossible => exact (excludes impossible True.intro).elim
      | pairLeft _ _ _ step => exact profile.replayFirst retains sound pair choice (.single step) (.refl _)
      | pairRight _ _ _ step => exact profile.replayFirst retains sound pair choice (.refl _) (.single step)
  | second pair formed =>
    cases competing with
    | root other => exact sameRoot choice other ▸ ReductionJoin.refl _ _
    | second inner =>
      cases inner with
      | root impossible => exact (excludes impossible True.intro).elim
      | pairLeft _ _ _ step => exact profile.replaySecond retains sound pair choice (.single step) (.refl _)
      | pairRight _ _ _ step => exact profile.replaySecond retains sound pair choice (.refl _) (.single step)
  | unglue boundary formedAt baseAt partAt =>
    exact profile.gluePeak retains sound excludes sameRoot ⟨_, _, baseAt, partAt, boundary⟩ choice competing
  | unglueIdentity boundary baseAt partAt same =>
    exact profile.gluePeak retains sound excludes sameRoot ⟨_, _, baseAt, partAt, boundary⟩ choice competing
  | kanFull =>
    exact profile.kan.selected_rootPeak_with
      (fun move => retains (profile.includesKan move)) sound
      (fun first next => sameRoot (profile.includesKan first) next) (profile.onKan.mp choice) competing

theorem selected_rootPeaks : RootContextPeaks profile.selectedRules :=
  fun choice competing => profile.selected_rootPeak_with (fun move => move) profile.selected_sound
    profile.selected_excludes_intro (fun first next => profile.selected_deterministic first next) choice competing

theorem selected_confluent {source left right : CutSource scope decls}
    (first : ContextSteps profile.selectedRules source left)
    (next : ContextSteps profile.selectedRules source right) :
    ReductionJoin (ContextStep profile.selectedRules) left right :=
  ContextSteps.confluent_of_rootPeaks profile.selected_rootPeaks
    (ContextStep.stronglyNormalizing profile.selected_decreases) first next

def selectedSelector : RootSelector profile.selectedRules where
  next term := (profile.next term).attach.map fun found =>
    ⟨found.val.val, by
      change (profile.next term).map Subtype.val = some found.val.val
      exact congrArg (Option.map Subtype.val) found.property⟩
  exhausted term absent target move := by
    have noChoice := Option.attach_eq_none_iff.mp (Option.map_eq_none_iff.mp absent)
    change (profile.next term).map Subtype.val = some target at move
    rw [noChoice] at move
    cases move

/-- Normalize the entire selected principal system, retaining the
checked literal reading of the original term. -/
def normalizeSelected (term : CutSource scope decls) : FinishedReduction profile.selectedRules term :=
  normalizeWith profile.selectedSelector profile.selected_decreases term

theorem normalizeSelected_reading (term : CutSource scope decls) (receiver : Conversions) :
    (compile host term).bind (ParameterSurface.infer receiver) =
      (compile host (profile.normalizeSelected term).normal).bind (ParameterSurface.infer receiver) :=
  normalizeWith_compiler profile.selectedSelector profile.selected_decreases profile.selected_sound term receiver

theorem normalizeSelected_eq_iff (first next : CutSource scope decls) :
    (profile.normalizeSelected first).normal = (profile.normalizeSelected next).normal ↔
      SourceConversion profile.selectedRules first next := by
  constructor
  · intro same
    have left : SourceConversion profile.selectedRules first (profile.normalizeSelected first).normal :=
      (profile.normalizeSelected first).path.lift id (fun move => .single (.inl move))
    have right : SourceConversion profile.selectedRules next (profile.normalizeSelected first).normal := by
      rw [same]
      exact (profile.normalizeSelected next).path.lift id (fun move => .single (.inl move))
    exact left.trans right.reverse
  · have edge {before after : CutSource scope decls} (step : ContextStep profile.selectedRules before after) :
        (profile.normalizeSelected before).normal = (profile.normalizeSelected after).normal :=
      ContextSteps.terminal_unique_of_rootPeaks profile.selected_rootPeaks
        (ContextStep.stronglyNormalizing profile.selected_decreases)
        (profile.normalizeSelected before).path (.more step (profile.normalizeSelected after).path)
        (profile.normalizeSelected before).terminal (profile.normalizeSelected after).terminal
    intro conversion
    induction conversion with
    | refl => rfl
    | more move _ rest =>
      exact (move.elim edge (fun backwards => (edge backwards).symm)).trans rest

variable {reading : InferredMember context}

abbrev SelectedPrincipalFormationState (host : Host) (reading : InferredMember context) :=
  TermFormationState (fun term : CutSource scope decls => observe host term) reading

abbrev SelectedPrincipalFormationStep :=
  TermFormationState.Step (observation := fun term : CutSource scope decls => observe host term)
    (reading := reading) (ContextStep profile.selectedRules)

theorem selected_step_observe {first next : CutSource scope decls}
    (move : ContextStep profile.selectedRules first next) : observe host first = observe host next :=
  (move.toEquality profile.selected_sound).observe_eq

theorem selectedPrincipalFormation_stronglyNormalizing :
    WellFounded (fun next first : SelectedPrincipalFormationState (scope := scope) (decls := decls) host reading =>
      profile.SelectedPrincipalFormationStep first next) :=
  TermFormationState.stronglyNormalizing (ContextStep.stronglyNormalizing profile.selected_decreases)

theorem selectedPrincipalFormation_confluent
    {source first next : SelectedPrincipalFormationState (scope := scope) (decls := decls) host reading}
    (left : ReductionPath profile.SelectedPrincipalFormationStep source first)
    (right : ReductionPath profile.SelectedPrincipalFormationStep source next) :
    ReductionJoin profile.SelectedPrincipalFormationStep first next :=
  (TermFormationState.join_iff_script_join (term := ContextStep profile.selectedRules) profile.selected_step_observe).mpr
    (profile.selected_confluent (TermFormationState.scriptPath left) (TermFormationState.scriptPath right))

def normalizeSelectedPrincipalFormation
    (start : SelectedPrincipalFormationState (scope := scope) (decls := decls) host reading) :
    SelectedPrincipalFormationState (scope := scope) (decls := decls) host reading :=
  let finish := profile.normalizeSelected start.1.val
  ⟨⟨finish.normal, (finish.path.toEquality profile.selected_sound).observe_eq.symm.trans start.1.property⟩,
    TermFormationState.preparedForm reading⟩

theorem reachesSelectedPrincipalFormation
    (start : SelectedPrincipalFormationState (scope := scope) (decls := decls) host reading) :
    ReductionPath profile.SelectedPrincipalFormationStep start (profile.normalizeSelectedPrincipalFormation start) := by
  obtain ⟨_, path⟩ := TermFormationState.liftScriptPath (term := ContextStep profile.selectedRules)
    profile.selected_step_observe start (profile.normalizeSelected start.1.val).path
  exact path.trans (TermFormationState.reachesPrepared _)

theorem normalizeSelectedPrincipalFormation_terminal
    (start : SelectedPrincipalFormationState (scope := scope) (decls := decls) host reading) :
    ∀ next, ¬ profile.SelectedPrincipalFormationStep (profile.normalizeSelectedPrincipalFormation start) next :=
  (TermFormationState.terminal_iff (term := ContextStep profile.selectedRules) profile.selected_step_observe _).mpr
    ⟨(profile.normalizeSelected start.1.val).terminal, reading.formation.prepare_separated⟩

theorem normalizeSelectedPrincipalFormation_readback
    (start : SelectedPrincipalFormationState (scope := scope) (decls := decls) host reading) :
    ∃ (original : SurfaceReading scope) (output : ParameterSurface scope),
      Derives host (profile.normalizeSelectedPrincipalFormation start).1.val original ∧
      output.CutFreeSyntax ∧ output.ruleTree = original.term.ruleTree ∧
      ∀ receiver, output.infer receiver = some reading.prepared :=
  TermFormationState.readback_of_observation (profile.normalizeSelectedPrincipalFormation start).1.property
    (profile.normalizeSelectedPrincipalFormation start).2.val

def selectedWith (extra : RootRelation) : RootRelation :=
  ⟨fun first next => profile.selectedMoves first next ∨ extra.moves first next⟩

/-- The full selected principal calculus retains its actual β choice.
An added endpoint is conservative when the retained repair system
joins its exact endpoint residual to that β residual. -/
theorem endpoint_conversion_conservative (extra : RootRelation)
    (synchronization : DeclaredEndpointSynchronization (profile.selectedWith extra) host)
    (first next : ScriptClass scope decls) :
    ScriptClassConversion (withDeclaredEndpoints host (profile.selectedWith extra)) first next ↔
      ScriptClassConversion (profile.selectedWith extra) first next :=
  declaredEndpoint_conversion_conservative (base := profile.selectedWith extra)
    (fun move => Or.inl (profile.includesBeta move)) synchronization first next

end PrincipalSelectionProfile

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
