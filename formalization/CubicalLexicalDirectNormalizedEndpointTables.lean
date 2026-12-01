import CubicalLexicalDirectEndpointTableTransport

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open SimpleFunctions (ReductionJoin ReductionPath)
open Lexical (SubstitutionContext)

variable {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
variable {decls : VariableDeclarations scope} {host : Host}

/-- A checked endpoint can retain its written type, use its least spelling,
or lose the ascription by its actual identity query. Keeping the original
certificate is necessary when the least spelling adds Path metadata. -/
inductive CoveredNamedEndpoint (host : Host) (beta : CutSource scope decls) (goal : ExpectedType context) :
    CutSource scope decls → Prop
  | original (entry : EndpointSpelling host beta goal) : CoveredNamedEndpoint host beta goal entry.term
  | canonical (entry : EndpointSpelling host beta goal) (least : LeastWrittenAnnotation host decls goal) :
      CoveredNamedEndpoint host beta goal (entry.canonicalTerm least)
  | bare (entry : EndpointSpelling host beta goal) (erase : IdentityAscriptionRoot host entry.term (.name entry.endpoint.label)) :
      CoveredNamedEndpoint host beta goal (.name entry.endpoint.label)

namespace PrincipalSelectionProfile

variable (profile : PrincipalSelectionProfile host)

private theorem name_step {label : Nat} {next : CutSource scope decls}
    (moved : ContextStep profile.selectedAscriptionAliasRules (.name label) next) :
    ∃ changed, next = .name changed ∧ CheckedNameAliasRoot host (.name (decls := decls) label) (.name changed) := by
  cases moved with
  | root root =>
    rcases root with (ordinary | alias) | typeAlias
    · rcases profile.selectedAscription_moves_iff.mp ordinary with selected | computation
      · cases profile.selected_principal selected
      · rcases computation with (type | code) | exposure <;> cases ‹_›
    · cases alias
      exact ⟨_, rfl, .alias ‹_› ‹_› ‹_› ‹_›⟩
    · cases typeAlias

private inductive AscribedNameStep (host : Host) (written : Expr .formation count scope.dimensionCount) (label : Nat) :
    CutSource scope decls → Prop
  | erase (step : IdentityAscriptionRoot host (.ascribeBuilt written (.name (decls := decls) label)) (.name label)) :
      AscribedNameStep host written label (.name label)
  | rename (code : Expr .formation count scope.dimensionCount)
      (step : CanonicalTypeAliasRoot host (.ascribeBuilt written (.name (decls := decls) label)) (.ascribeBuilt code (.name label))) :
      AscribedNameStep host written label (.ascribeBuilt code (.name label))
  | name (changed : Nat) (step : CheckedNameAliasRoot host (.name (decls := decls) label) (.name changed)) :
      AscribedNameStep host written label (.ascribeBuilt written (.name changed))

private theorem ascribed_name_step {written : Expr .formation count scope.dimensionCount}
    {label : Nat} {next : CutSource scope decls}
    (moved : ContextStep profile.selectedAscriptionAliasRules (.ascribeBuilt written (.name label)) next) :
    AscribedNameStep (decls := decls) host written label next := by
  cases moved with
  | root root =>
    rcases root with (ordinary | alias) | typeAlias
    · rcases profile.selectedAscription_moves_iff.mp ordinary with selected | computation
      · cases profile.selected_principal selected
      · rcases computation with (type | code) | exposure
        · cases type
          exact .erase (.erase ‹_› ‹_› ‹_›)
        · cases code
        · cases exposure
    · cases alias
    · cases typeAlias
      exact .rename _ (.rename ‹_› ‹_› ‹_› ‹_› ‹_›)
  | ascribeBuilt _ inner =>
    obtain ⟨_, rfl, alias⟩ := profile.name_step inner
    exact .name _ alias

private theorem renamed_least {goal : ExpectedType context} {written code : Expr .formation count scope.dimensionCount}
    {label : Nat} (known : AnnotationAt host scope decls written goal)
    (step : CanonicalTypeAliasRoot host (.ascribeBuilt written (.name (decls := decls) label))
      (.ascribeBuilt code (.name label))) :
    ∃ least : LeastWrittenAnnotation host decls goal, least.selected.1 = code ∧
      writtenFormationRank code < writtenFormationRank written := by
  cases step with
  | rename offered least _ _ smaller =>
    have same := congrArg Lexical.TypeReading.expected
      (Option.some.inj (offered.accepts.accepts.symm.trans known.accepts.accepts))
    cases same
    exact ⟨least, rfl, smaller⟩

private theorem covered_name_step {beta first next : CutSource scope decls} {goal : ExpectedType context}
    (covered : CoveredNamedEndpoint host beta goal first) (moved : ContextStep profile.selectedAscriptionAliasRules first next) :
    CoveredNamedEndpoint host beta goal next := by
  cases covered with
  | original entry =>
    have step := profile.ascribed_name_step moved
    cases step with
    | erase actual => exact .bare entry actual
    | rename _ changed =>
      obtain ⟨least, spelling, _⟩ := renamed_least entry.annotation changed
      exact (congrArg (fun code => CutSource.ascribeBuilt code (.name entry.endpoint.label)) spelling) ▸
        CoveredNamedEndpoint.canonical entry least
    | name _ alias =>
      obtain ⟨replay, spelling, label, _⟩ := entry.replay_after_name_alias profile alias
      have same := (congrArg (fun code => CutSource.ascribeBuilt (decls := decls) code (.name replay.endpoint.label)) spelling).trans
        (congrArg (fun name => CutSource.ascribeBuilt entry.written (.name name)) label)
      exact same ▸ CoveredNamedEndpoint.original replay
  | canonical entry least =>
    have step := profile.ascribed_name_step moved
    cases step with
    | erase actual => exact .bare entry ((entry.canonicalErasure_iff least).mp actual)
    | rename _ changed =>
      obtain ⟨another, spelling, smaller⟩ := renamed_least least.selected.2 changed
      rw [← spelling] at smaller
      exact (Nat.not_lt_of_ge (least.least another.selected) smaller).elim
    | name _ alias =>
      obtain ⟨replay, _, label, _⟩ := entry.replay_after_name_alias profile alias
      exact (congrArg (fun name => CutSource.ascribeBuilt least.selected.1 (.name name)) label) ▸
        CoveredNamedEndpoint.canonical replay least
  | bare entry erase =>
    obtain ⟨_, rfl, alias⟩ := profile.name_step moved
    obtain ⟨replay, spelling, label, _⟩ := entry.replay_after_name_alias profile alias
    have computes := erase.replayBody (checkedNameAliasRules_sound host alias)
    exact (congrArg (fun name => CutSource.name (decls := decls) name) label) ▸
      CoveredNamedEndpoint.bare replay (by
        change IdentityAscriptionRoot host (.ascribeBuilt replay.written (.name replay.endpoint.label))
          (.name replay.endpoint.label)
        rw [label]
        exact (congrArg (fun code => IdentityAscriptionRoot host (.ascribeBuilt code (.name _)) (.name _)) spelling).mpr computes)

/-- Every reduction under the selected principal, identity, exposure,
name and least-type rules preserves a genuine replayable endpoint. -/
theorem covered_named_endpoint_reduces {beta first next : CutSource scope decls} {goal : ExpectedType context}
    (covered : CoveredNamedEndpoint host beta goal first) (path : ContextSteps profile.selectedAscriptionAliasRules first next) :
    CoveredNamedEndpoint host beta goal next := by
  induction path with
  | refl => exact covered
  | more step _ ih => exact ih (profile.covered_name_step covered step)

private theorem cut_step {ctx : SubstitutionContext} {body : CutSource ctx.source ctx.sourceDecls}
    {next : CutSource ctx.target ctx.targetDecls}
    (moved : ContextStep profile.selectedAscriptionAliasRules (.cut ctx body) next) :
    ∃ changed, next = .cut ctx changed ∧ ContextStep profile.selectedAscriptionAliasRules body changed := by
  rcases moved.cut_view with root | ⟨changed, inside, rfl⟩
  · rcases root with (ordinary | name) | typeAlias
    · rcases profile.selectedAscription_moves_iff.mp ordinary with selected | computation
      · cases profile.selected_principal selected
      · rcases computation with (type | code) | exposure
        · cases type
        · cases code
        · cases exposure
    · cases name
    · cases typeAlias
  · exact ⟨changed, rfl, inside⟩

private theorem cut_path {ctx : SubstitutionContext} {first next : CutSource ctx.target ctx.targetDecls}
    (path : ContextSteps profile.selectedAscriptionAliasRules first next) :
    ∀ {body}, first = .cut ctx body →
      ∃ changed, next = .cut ctx changed ∧ ContextSteps profile.selectedAscriptionAliasRules body changed := by
  induction path with
  | refl written =>
    intro body shape
    exact ⟨body, shape, .refl _⟩
  | more step _ ih =>
    intro body shape
    rw [shape] at step
    obtain ⟨other, moved, into⟩ := profile.cut_step step
    obtain ⟨target, final, out⟩ := ih moved
    exact ⟨target, final, .more into out⟩

end PrincipalSelectionProfile

theorem CheckedEndpointFork.replay_beta_line {beta endpoint : CutSource scope decls}
    (fork : CheckedEndpointFork host beta endpoint)
    {family : Expr .formation count (scope.dimensionCount + 1)}
    {line : CutSource scope.dimension decls.dimensionExtension}
    (moved : ContextualEquality host (.ascribeBuilt fork.family fork.line) (.ascribeBuilt family line)) :
    Nonempty (CheckedEndpointFork host
      (.cut (SubstitutionContext.singleDimension decls fork.position) (.ascribeBuilt family line)) endpoint) := by
  rcases fork with ⟨_, lower, upper, _, position, _, endpointStep, _, endpointShape⟩
  obtain ⟨written, operand, rfl⟩ := endpointShape
  cases endpointStep with
  | endpoint formed lowAt highAt lineAt boundary _ side atEnd endpointAt =>
    obtain ⟨_, _, nextFamilyAt, nextLineAt, ⟨replayed⟩⟩ := replayAscribedPathLine formed lineAt boundary moved
    exact ⟨checkedDeclaredPathFork nextFamilyAt lowAt highAt nextLineAt replayed position side atEnd endpointAt⟩

namespace CoveredNamedEndpoint

variable {goal : ExpectedType context} {beta nextBeta first next : CutSource scope decls}

theorem reaches_from_beta (covered : CoveredNamedEndpoint host beta goal first) (profile : PrincipalSelectionProfile host) :
    ContextSteps profile.withOuterEndpointRepairs beta first := by
  have starts (entry : EndpointSpelling host beta goal) : ContextStep profile.withOuterEndpointRepairs beta entry.term :=
    .root (.inr entry.endpoint.original_repair)
  cases covered with
  | original entry => exact .single (starts entry)
  | canonical entry least => exact .more (starts entry) ((entry.alias_to_least least).lift id
      (fun step => .single (step.weakenRoots (nextRule := profile.withOuterEndpointRepairs)
        (fun alias => .inl (.inr alias)))))
  | bare entry erase =>
    exact .more (starts entry) (.single (.root (.inl (.inl (.inl
      (profile.selectedAscription_moves_iff.mpr (.inr (.inl (.inl erase)))))))))

/-- Transport the actual endpoint certificate while retaining its current
written term, including a least spelling or an already erased name. -/
theorem transfer (covered : CoveredNamedEndpoint host beta goal first)
    (profile : PrincipalSelectionProfile host) (anchor : EndpointSpelling host nextBeta goal)
    (converted : ScriptClassConversion profile.withOuterEndpointRepairs (scriptClass beta) (scriptClass nextBeta)) :
    CoveredNamedEndpoint host nextBeta goal first := by
  cases covered with
  | original entry =>
    obtain ⟨replay, spelling, label⟩ := entry.transfer_of_conversion profile anchor converted
    have same := (congrArg (fun code => CutSource.ascribeBuilt (decls := decls) code (.name replay.endpoint.label)) spelling).trans
      (congrArg (fun name => CutSource.ascribeBuilt (decls := decls) entry.written (.name name)) label)
    change replay.term = entry.term at same
    exact same ▸ CoveredNamedEndpoint.original replay
  | canonical entry least =>
    obtain ⟨replay, _, label⟩ := entry.transfer_of_conversion profile anchor converted
    have same := congrArg (fun name => CutSource.ascribeBuilt (decls := decls) least.selected.1 (.name name)) label
    change replay.canonicalTerm least = entry.canonicalTerm least at same
    exact same ▸ CoveredNamedEndpoint.canonical replay least
  | bare entry erase =>
    obtain ⟨replay, spelling, label⟩ := entry.transfer_of_conversion profile anchor converted
    exact (congrArg (fun name => CutSource.name (decls := decls) name) label) ▸ CoveredNamedEndpoint.bare replay (by
      change IdentityAscriptionRoot host (.ascribeBuilt replay.written (.name replay.endpoint.label))
        (.name replay.endpoint.label)
      rw [label]
      exact (congrArg (fun code => IdentityAscriptionRoot host (.ascribeBuilt code (.name _)) (.name _)) spelling).mpr erase)

private theorem canonical_or_bare
    (covered : CoveredNamedEndpoint host beta goal first) (profile : PrincipalSelectionProfile host)
    (least : LeastWrittenAnnotation host decls goal) :
    ∃ entry : EndpointSpelling host beta goal,
      ContextSteps profile.withCanonicalEndpointMerges first (entry.canonicalTerm least) ∨
      (first = .name entry.endpoint.label ∧ IdentityAscriptionRoot host entry.term (.name entry.endpoint.label)) := by
  cases covered with
  | original entry =>
    refine ⟨entry, .inl ?_⟩
    exact (entry.alias_to_least least).lift id (fun step => .single
      (step.weakenRoots (nextRule := profile.withCanonicalEndpointMerges) (fun alias => .inl (.inl (.inr alias)))))
  | canonical entry previous =>
    have spelling := congrArg (fun code => CutSource.ascribeBuilt (decls := decls) code (.name entry.endpoint.label))
      (previous.same_spelling least)
    change entry.canonicalTerm previous = entry.canonicalTerm least at spelling
    exact ⟨entry, .inl (spelling ▸ .refl (entry.canonicalTerm previous))⟩
  | bare entry erase => exact ⟨entry, .inr ⟨rfl, erase⟩⟩

/-- Any two covered descendants with one beta source have a common
literal reduct, even after independently chosen name and type changes. -/
theorem join (left : CoveredNamedEndpoint host beta goal first) (right : CoveredNamedEndpoint host beta goal next)
    (profile : PrincipalSelectionProfile host) (seed : EndpointSpelling host beta goal)
    (test : FormationGoalTest host decls goal) :
    ReductionJoin (ContextStep profile.withCanonicalEndpointMerges) first next := by
  let least := leastWrittenAnnotation ⟨seed.written, seed.annotation⟩ test
  obtain ⟨one, oneCase⟩ := left.canonical_or_bare profile least
  obtain ⟨two, twoCase⟩ := right.canonical_or_bare profile least
  rcases oneCase with fromLeft | ⟨firstBare, eraseFirst⟩ <;> rcases twoCase with fromRight | ⟨nextBare, eraseNext⟩
  · rcases Nat.lt_trichotomy one.endpoint.label two.endpoint.label with smaller | equal | larger
    · exact ⟨_, fromLeft, fromRight.trans (.single (.root (.inr (.ascribed two one least smaller))))⟩
    · have same := congrArg (fun name => CutSource.ascribeBuilt (decls := decls) least.selected.1 (.name name)) equal
      change one.canonicalTerm least = two.canonicalTerm least at same
      exact ⟨_, same ▸ fromLeft, fromRight⟩
    · exact ⟨_, fromLeft.trans (.single (.root (.inr (.ascribed one two least larger)))), fromRight⟩
  · exact ⟨_, fromLeft.trans (.single (.root (.inr (.bare one two least eraseNext)))), nextBare ▸ .refl next⟩
  · exact ⟨_, firstBare ▸ .refl first, fromRight.trans (.single (.root (.inr (.bare two one least eraseFirst))))⟩
  · have oneListed : one ∈ seed :: [one, two] := by simp
    have twoListed : two ∈ seed :: [one, two] := by simp
    exact ⟨_, firstBare.symm ▸ EndpointSpellingChoice.select_after_original_erasure profile seed _ test oneListed eraseFirst,
      nextBare.symm ▸ EndpointSpellingChoice.select_after_original_erasure profile seed _ test twoListed eraseNext⟩

end CoveredNamedEndpoint

namespace EndpointSpelling

variable {goal : ExpectedType context} {firstBeta secondBeta first next : CutSource scope decls}

/-- The actual base reducer may run to arbitrary descendants before
joining. The two starting spellings may be supplied by different beta
sources linked by the original script conversion. -/
theorem join_after_independent_reductions (profile : PrincipalSelectionProfile host)
    (left : EndpointSpelling host firstBeta goal) (right : EndpointSpelling host secondBeta goal)
    (leftSteps : ContextSteps profile.selectedAscriptionAliasRules left.term first)
    (rightSteps : ContextSteps profile.selectedAscriptionAliasRules right.term next)
    (converted : ScriptClassConversion profile.withOuterEndpointRepairs (scriptClass secondBeta) (scriptClass firstBeta))
    (test : FormationGoalTest host decls goal) :
    ReductionJoin (ContextStep profile.withCanonicalEndpointMerges) first next :=
  (profile.covered_named_endpoint_reduces (.original left) leftSteps).join
    ((profile.covered_named_endpoint_reduces (.original right) rightSteps).transfer profile left converted)
    profile left test

/-- The competing beta branch may reduce before applying the endpoint
repair. If the final line is still ascribed, recheck that actual line and
rebuild its Path premises. Every independently reduced endpoint is then
reachable from the final beta cut using the original rules. -/
theorem replay_after_beta_line_reduction (profile : PrincipalSelectionProfile host)
    {beta : CutSource scope decls} (entry : EndpointSpelling host beta goal)
    {family : Expr .formation count (scope.dimensionCount + 1)}
    {line : CutSource scope.dimension decls.dimensionExtension}
    (betaSteps : ContextSteps profile.selectedAscriptionAliasRules entry.endpoint.fromBeta
      (.cut (SubstitutionContext.singleDimension decls entry.endpoint.fork.position) (.ascribeBuilt family line)))
    (endpointSteps : ContextSteps profile.selectedAscriptionAliasRules entry.term next) :
    ContextSteps profile.withOuterEndpointRepairs
      (.cut (SubstitutionContext.singleDimension decls entry.endpoint.fork.position) (.ascribeBuilt family line)) next := by
  obtain ⟨_, target, childSteps⟩ := profile.cut_path
    (ctx := SubstitutionContext.singleDimension decls entry.endpoint.fork.position) betaSteps entry.endpoint.fork.betaShape
  have childEquality := (CutSource.cut.inj target).symm ▸
    childSteps.toEquality profile.selectedAscriptionAlias_sound
  obtain ⟨fork⟩ := entry.endpoint.fork.replay_beta_line childEquality
  let replay : EndpointSpelling host
      (.cut (SubstitutionContext.singleDimension decls entry.endpoint.fork.position) (.ascribeBuilt family line)) goal :=
    ⟨entry.written, ⟨entry.endpoint.label, _, fork, .refl _⟩, entry.annotation⟩
  exact (profile.covered_named_endpoint_reduces (.original replay) endpointSteps).reaches_from_beta profile

end EndpointSpelling

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
