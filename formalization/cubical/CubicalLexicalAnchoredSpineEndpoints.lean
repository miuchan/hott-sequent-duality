import CubicalLexicalAnchoredIdentityRepair

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.AnchoredNames

open CutSource
open SimpleFunctions (ReductionJoin)

variable {parameters : Presheaf.{0}} (names : AnchoredNames parameters) (host : Host)
variable (catalogue : LostEndpointCatalogue) (profile : PrincipalSelectionProfile (names.install host))
variable {context : Presheaf.{0}} {scope : Telescope context n} {decls : VariableDeclarations scope}

/-- A recovered endpoint can be exposed as an actual name, either
already bare or by the host's checked identity contraction. -/
inductive ExposedEndpoint (host : Host) {c : Presheaf.{0}} {k : Nat}
    {s : Telescope c k} {ds : VariableDeclarations s} : CutSource s ds → Nat → Prop
  | bare (label : Nat) : ExposedEndpoint host (.name label) label
  | identity {written : Expr .formation k s.dimensionCount} {label : Nat}
      (erase : IdentityAscriptionRoot host (.ascribeBuilt (decls := ds) written (.name label)) (.name label)) :
      ExposedEndpoint host (.ascribeBuilt written (.name label)) label

def exposedRecoveryRules : RootRelation :=
  ⟨fun first next => (catalogue.recoveredRules profile).moves first next ∧
    ∃ label, ExposedEndpoint (names.install host) next label⟩

private theorem ExposedEndpoint.reaches {term : CutSource scope decls} {label : Nat}
    (endpoint : ExposedEndpoint (names.install host) term label) :
    ContextSteps (names.jointRules host catalogue profile) term (.name label) := by
  cases endpoint with
  | bare => exact .refl _
  | identity erase =>
    exact .single (.root (.inr (.inl
      (profile.selectedAscription_moves_iff.mpr (.inr (.inl (.inl erase)))))))

/-- A recovery anywhere in a name spine retains the anchored outer
cuts. Contract its exposed endpoint and reuse precisely those cuts
over the replacement name. -/
theorem replay_spine {first moved : CutSource scope decls} {oldLabel : Nat} (spine : names.Spine oldLabel first)
    (recovered : ContextStep (names.exposedRecoveryRules host catalogue profile) first moved) :
    ∃ (label : Nat) (bare : CutSource scope decls),
      names.Spine label bare ∧ ContextSteps (names.jointRules host catalogue profile) moved bare := by
  induction spine with
  | name =>
    cases recovered with
    | root move => cases catalogue.recovered_sound profile move.1
  | cut over tail ih =>
    rcases recovered.cut_view with atRoot | ⟨next, atChild, rfl⟩
    · obtain ⟨label, endpoint⟩ := atRoot.2
      exact ⟨label, .name label, .name, endpoint.reaches names host catalogue profile⟩
    · obtain ⟨label, child, replayed, reduces⟩ := ih atChild
      exact ⟨label, .cut _ child, .cut over replayed,
        reduces.lift (CutSource.cut _) (fun step => .single (.cut _ step))⟩

private theorem spine_erases {bare : CutSource scope decls} {label : Nat} (spine : names.Spine label bare)
    {written : Expr .formation n scope.dimensionCount} {read : SurfaceReading scope}
    (atSource : Derives (names.install host) (.ascribeBuilt written bare) read) :
    ContextSteps (names.jointRules host catalogue profile) (.ascribeBuilt written bare)
      (.ascribeBuilt written (.name label)) := by
  cases spine with
  | name => exact .refl _
  | @cut ctx child over tail =>
    have depth : 1 < (CutSource.cut ctx child).reductionWeight :=
      Nat.succ_lt_succ (reductionWeight_pos child)
    exact .single (.root (.inl (.erase (.cut over tail) depth atSource)))

/-- The two arms of a peak at arbitrary cut depth reach checked
names at the very same outer written annotation. Their conversion
is supplied by the actual original fork. -/
theorem anchored_spine_endpoint_peak (stable : CarrierConversions host.lexical.conversions)
    {body moved first : CutSource scope decls} {written : Expr .formation n scope.dimensionCount}
    (anchor : names.EraseRoot host (.ascribeBuilt written body) first)
    (recovered : ContextStep (names.exposedRecoveryRules host catalogue profile) body moved) :
    ∃ firstLabel nextLabel, first = .ascribeBuilt written (.name firstLabel) ∧
      ContextSteps (names.jointRules host catalogue profile) (.ascribeBuilt written moved)
        (.ascribeBuilt written (.name nextLabel)) ∧
      SourceConversion (names.jointRules host catalogue profile) first (.ascribeBuilt written (.name nextLabel)) := by
  have recovery : ContextStep (names.jointRules host catalogue profile) body moved :=
    recovered.weakenRoots (firstRule := names.exposedRecoveryRules host catalogue profile)
      (nextRule := names.jointRules host catalogue profile)
      (fun move => .inr (.inr move.1))
  cases anchor with
  | erase spine nonempty checked =>
    rename_i originalLabel reading
    obtain ⟨label, namedBody, anchored, replay⟩ := names.replay_spine host catalogue profile spine recovered
    have contextTrace : ContextSteps (names.jointRules host catalogue profile)
        (.ascribeBuilt written body) (.ascribeBuilt written namedBody) :=
      (.single (.ascribeBuilt written recovery) :
        ContextSteps (names.jointRules host catalogue profile) (.ascribeBuilt written body) (.ascribeBuilt written moved)).trans
        (replay.lift (CutSource.ascribeBuilt written) (fun step => .single (.ascribeBuilt written step)))
    have readback := contextTrace.toEquality (names.jointSound host catalogue profile stable)
    obtain ⟨_, typechecks, _⟩ := readback.transport checked
    have leaves := names.spine_erases host catalogue profile anchored typechecks
    have pathBack : SourceConversion (names.jointRules host catalogue profile)
        (.ascribeBuilt written (.name originalLabel)) (.ascribeBuilt written body) :=
      .single (.inr (.root (.inl (.erase spine nonempty checked))))
    exact ⟨originalLabel, label, rfl,
      (replay.lift (CutSource.ascribeBuilt written) (fun step => .single (.ascribeBuilt written step))).trans leaves,
      pathBack.trans ((contextTrace.trans leaves).lift id (fun step => .single (.inl step)))⟩

section LabelMerge

variable (base : RootRelation)

/-- Orient only a literal conversion already witnessed in the base
calculus. Each move changes the label at a common written goal. -/
inductive SpineLabelMerge (base : RootRelation) {c : Presheaf.{0}} {k : Nat}
    {s : Telescope c k} {ds : VariableDeclarations s} : CutSource s ds → CutSource s ds → Prop
  | merge {written : Expr .formation k s.dimensionCount} {before after : Nat} (smaller : after < before)
      (supported : SourceConversion base (.ascribeBuilt (decls := ds) written (.name before))
        (.ascribeBuilt written (.name after))) :
      SpineLabelMerge base (.ascribeBuilt written (.name before)) (.ascribeBuilt written (.name after))

def spineLabelRules : RootRelation :=
  ⟨fun first next => base.moves first next ∨ SpineLabelMerge base first next⟩

theorem SpineLabelMerge.expands {base : RootRelation} {first next : CutSource scope decls}
    (step : SpineLabelMerge base first next) : SourceConversion base first next := by
  cases step with | merge shorter witnessed => exact witnessed

theorem spineLabel_conversion_iff (first next : CutSource scope decls) :
    SourceConversion (spineLabelRules base) first next ↔ SourceConversion base first next := by
  constructor
  · apply SourceConversion.convert_via_roots
    intro _ _ _ _ _ _ root
    exact root.elim (fun earlier => .single (.inl (.root earlier))) SpineLabelMerge.expands
  · exact SourceConversion.convert_via_roots (targetRule := spineLabelRules base)
      (fun step => .single (.inl (.root (.inl step))))

theorem SpineLabelMerge.root_rank {base : RootRelation} {first next : CutSource scope decls}
    (step : SpineLabelMerge base first next) :
    next.lexRank = first.lexRank ∧ (canonicalEndpointMergeRank next).2 < (canonicalEndpointMergeRank first).2 := by
  cases step with | merge smaller _ => exact ⟨rfl, smaller⟩

def spineLabelOnly (base : RootRelation) : RootRelation := ⟨SpineLabelMerge base⟩

theorem context_preservesWord_lowersLabels {rule : RootRelation} {first next : CutSource scope decls}
    (roots : ∀ {c k} {s : Telescope c k} {ds : VariableDeclarations s} {a b : CutSource s ds},
      rule.moves a b → b.preorderWord = a.preorderWord ∧ primitiveLabelSum b < primitiveLabelSum a)
    (step : ContextStep rule first next) :
    next.preorderWord = first.preorderWord ∧ primitiveLabelSum next < primitiveLabelSum first := by
  induction step with
  | root root => exact roots root
  | @composeWall _ _ _ _ _ _ _ _ before after index _ others ih =>
    have words : (fun row => (after row).preorderWord) = fun row => (before row).preorderWord := by
      funext row
      by_cases selected : row = index
      · subst row
        exact ih.1
      · rw [others row selected]
    have labels := wallWeight_lt_at index ih.2 (fun row distinct => congrArg primitiveLabelSum (others row distinct))
    exact ⟨by simp only [preorderWord, words], by simp only [primitiveLabelSum]; omega⟩
  | _ =>
    rename_i ih
    obtain ⟨words, labels⟩ := ih
    exact ⟨by simp only [preorderWord, words], by simp only [primitiveLabelSum]; omega⟩

theorem spineLabel_context_word {base : RootRelation} {first next : CutSource scope decls}
    (step : ContextStep (spineLabelOnly base) first next) :
    next.preorderWord = first.preorderWord ∧ primitiveLabelSum next < primitiveLabelSum first :=
  context_preservesWord_lowersLabels (fun root => by cases root with | merge smaller _ => exact ⟨rfl, smaller⟩) step

theorem spineLabel_context_rank {base : RootRelation} {first next : CutSource scope decls}
    (step : ContextStep (spineLabelOnly base) first next) :
    next.lexRank = first.lexRank ∧ (canonicalEndpointMergeRank next).2 < (canonicalEndpointMergeRank first).2 := by
  obtain ⟨word, labels⟩ := spineLabel_context_word step
  have weight := congrArg List.length word
  rw [preorderWord_length, preorderWord_length] at weight
  exact ⟨Prod.ext weight (congrArg preorderValue word), labels⟩

theorem same_written_names_join {written : Expr .formation n scope.dimensionCount} {left right : Nat}
    (converted : SourceConversion base (.ascribeBuilt (decls := decls) written (.name left))
      (.ascribeBuilt written (.name right))) :
    ReductionJoin (ContextStep (spineLabelRules base))
      (.ascribeBuilt (decls := decls) written (.name left)) (.ascribeBuilt written (.name right)) := by
  rcases Nat.lt_trichotomy left right with lower | same | larger
  · exact ⟨_, .refl _, .single (.root (.inr (.merge lower converted.reverse)))⟩
  · subst right
    exact ⟨_, .refl _, .refl _⟩
  · exact ⟨_, .single (.root (.inr (.merge larger converted))), .refl _⟩

end LabelMerge

/-- Finite contextual replay and one label merge close the peak
without comparing annotations from different scopes. -/
theorem anchored_spine_endpoint_join (stable : CarrierConversions host.lexical.conversions)
    {body moved first : CutSource scope decls} {written : Expr .formation n scope.dimensionCount}
    (anchor : names.EraseRoot host (.ascribeBuilt written body) first)
    (recovered : ContextStep (names.exposedRecoveryRules host catalogue profile) body moved) :
    ReductionJoin (ContextStep (spineLabelRules (names.jointRules host catalogue profile)))
      first (.ascribeBuilt written moved) := by
  obtain ⟨left, right, rfl, reaches, converted⟩ :=
    names.anchored_spine_endpoint_peak host catalogue profile stable anchor recovered
  obtain ⟨common, fromLeft, fromRight⟩ :=
    same_written_names_join (names.jointRules host catalogue profile) converted
  have beforeMerge := reaches.lift id (fun step => .single
    (step.weakenRoots (nextRule := spineLabelRules (names.jointRules host catalogue profile)) Or.inl))
  exact ⟨common, fromLeft, beforeMerge.trans fromRight⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.AnchoredNames
