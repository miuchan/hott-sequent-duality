import CubicalLexicalDirectCheckedConfluence

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open SimpleFunctions (ReductionJoin)

variable {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
variable {decls : VariableDeclarations scope} {host : Host}

private theorem beta_weight {beta endpoint : CutSource scope decls} (fork : CheckedEndpointFork host beta endpoint) :
    3 ≤ beta.reductionWeight := by
  exact (congrArg (fun source => 3 ≤ source.reductionWeight) fork.betaShape).mpr
    (Nat.succ_le_succ (Nat.succ_le_succ (reductionWeight_pos fork.line)))

private theorem endpointRepair_source_weight {first next : CutSource scope decls}
    (move : EndpointRepairRoot host first next) : 3 ≤ first.reductionWeight := by
  cases move with
  | toEndpoint fork _ => exact beta_weight fork
  | toBeta fork strict => exact Nat.le_trans (beta_weight fork) (Nat.le_of_lt strict)

private theorem spelling_weight {first next : CutSource scope decls}
    (path : SimpleFunctions.ReductionPath (CheckedOuterAscriptionStep host) first next) :
    first.reductionWeight = next.reductionWeight := by
  induction path with
  | refl => rfl
  | more edge _ ih =>
    cases edge with
    | alias written =>
      cases written
      exact ih
    | annotation => exact ih

private theorem endpointAscription_source_weight {first next : CutSource scope decls}
    (move : (endpointRepairAfterAscriptionRules host).moves first next) : 3 ≤ first.reductionWeight := by
  obtain ⟨_, _, initial, writes, scripts⟩ := move
  obtain ⟨_, root, initialScripts⟩ := initial
  have writing : _ := spelling_weight writes
  exact (initialScripts.weight_eq.trans (writing.trans scripts.weight_eq)) ▸ endpointRepair_source_weight root

private theorem CutFusionRoot.source_weight {first next : CutSource scope decls}
    (move : CutFusionRoot host first next) : 4 ≤ first.reductionWeight := by
  cases move <;> simp only [stagedCuts, reductionWeight] <;>
    exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (reductionWeight_pos _)))

private theorem CutFusionRoot.target_weight {first next : CutSource scope decls}
    (move : CutFusionRoot host first next) : 3 ≤ next.reductionWeight := by
  cases move <;> simp only [fusedCut, reductionWeight] <;>
    exact Nat.succ_le_succ (Nat.succ_le_succ (reductionWeight_pos _))

private theorem IdentityFusionRoot.source_weight {first next : CutSource scope decls}
    (move : IdentityFusionRoot host first next) : 3 ≤ first.reductionWeight := by
  cases move with
  | bridge erased fusion =>
    cases erased
    exact Nat.le_of_succ_le_succ fusion.source_weight

private theorem frameRepair_source_weight {first next : CutSource scope decls}
    (move : (scriptFusionFrameRepairRules host).moves first next) : 4 ≤ first.reductionWeight := by
  obtain ⟨_, repair, scripts⟩ := move
  have target : 3 ≤ next.reductionWeight := by
    cases repair with
    | type fusion _ | code fusion _ => exact fusion.target_weight
  exact scripts.weight_eq ▸ (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt target repair.decreases))

private def RootCut : {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    {decls : VariableDeclarations scope} → CutSource scope decls → Prop
  | _, _, _, _, .cut _ _ => True
  | _, _, _, _, _ => False

private theorem ScriptEquivalent.rootCut_iff {first next : CutSource scope decls}
    (scripts : ScriptEquivalent first next) : RootCut first ↔ RootCut next := by
  induction scripts with
  | symm _ ih => exact ih.symm
  | trans _ _ former latter => exact former.trans latter
  | _ => rfl

private theorem endpointShortcut_source_shape {first next : CutSource scope decls}
    (move : (endpointCutShortcutRules (checkedScriptComputations host) host).moves first next) :
    RootCut first ∨ 3 ≤ first.reductionWeight := by
  obtain ⟨_, checked, scripts⟩ := move
  cases checked with
  | toEndpoint _ _ => exact .inl (scripts.rootCut_iff.mp True.intro)
  | toCut peak shorter =>
    have atLeast : 2 ≤ peak.cutResult.reductionWeight := Nat.succ_le_succ (reductionWeight_pos _)
    exact .inr (scripts.weight_eq ▸ (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt atLeast shorter)))

private theorem checked_name_no_root (label : Nat) {next : CutSource scope decls}
    (move : (checkedScriptWithCutRepair host).moves (.name label) next) : False := by
  rcases move with (((((((principal | fusion) | endpoint) | frame) | identity) | bridge) | alias) | annotation) | shortcut
  · cases principal
  · have weight : 4 ≤ 1 := fusion.source_weight
    omega
  · have weight : 3 ≤ 1 := endpointAscription_source_weight endpoint
    omega
  · have weight : 4 ≤ 1 := frameRepair_source_weight frame
    omega
  · cases identity
  · have weight : 3 ≤ 1 := bridge.source_weight
    omega
  · cases alias
  · cases annotation.1
  · rcases endpointShortcut_source_shape shortcut with cut | large
    · exact cut
    · change 3 ≤ 1 at large
      omega

/-- Bare primitive names have no compatible checked step. -/
theorem checked_name_terminal (host : Host) (label : Nat) (next : CutSource scope decls) :
    ¬ ContextStep (checkedScriptWithCutRepair host) (.name label) next := by
  intro step
  cases step with
  | root chosen => exact checked_name_no_root label chosen

/-- Terminality descends to the script class of each bare name,
including over a pointwise empty cube context. -/
theorem checked_name_class_terminal (host : Host) (label : Nat) (next : ScriptClass scope decls) :
    ¬ QuotientScriptStep (checkedScriptWithCutRepair host) (scriptClass (.name label : CutSource scope decls)) next := by
  intro picked
  obtain ⟨target, move, _⟩ :=
    (QuotientScriptStep.atRepresentative (checkedScriptWithCutRepair_replay host) (.name label) next).mp picked
  exact checked_name_terminal host label target move

private theorem checked_ascribed_name_root {label : Nat} {written : Expr .formation count scope.dimensionCount}
    {target : CutSource scope decls}
    (move : (checkedScriptWithCutRepair host).moves (.ascribeBuilt written (.name label)) target) :
    PassiveName label target := by
  rcases move with (((((((principal | fusion) | endpoint) | frame) | identity) | bridge) | alias) | annotation) | shortcut
  · cases principal
  · have weight : 4 ≤ 2 := fusion.source_weight
    omega
  · have weight : 3 ≤ 2 := endpointAscription_source_weight endpoint
    omega
  · have weight : 4 ≤ 2 := frameRepair_source_weight frame
    omega
  · cases identity
    exact .name
  · have weight : 3 ≤ 2 := bridge.source_weight
    omega
  · cases alias
    exact .ascribe _
  · cases annotation.1
    exact .ascribe _
  · rcases endpointShortcut_source_shape shortcut with cut | large
    · exact cut.elim
    · change 3 ≤ 2 at large
      omega

/-- Checked contextual computation may erase or rename an
ascription, and preserves the opaque name that it encloses. -/
theorem PassiveName.checked_preserved {label : Nat} {first next : CutSource scope decls}
    (named : PassiveName label first) (steps : ContextSteps (checkedScriptWithCutRepair host) first next) :
    PassiveName label next := by
  induction steps with
  | refl => exact named
  | more move _ ih =>
    apply ih
    cases named with
    | name => exact (checked_name_terminal host label _ move).elim
    | ascribe written =>
      cases move with
      | root chosen => exact checked_ascribed_name_root chosen
      | ascribeBuilt _ child => exact (checked_name_terminal host label _ child).elim

private def passiveNameKey : {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    {decls : VariableDeclarations scope} → CutSource scope decls → Option Nat
  | _, _, _, _, .name label => some label
  | _, _, _, _, .ascribeBuilt _ body => passiveNameKey body
  | _, _, _, _, _ => none

private theorem ScriptEquivalent.passiveNameKey_eq {first next : CutSource scope decls}
    (scripts : ScriptEquivalent first next) : passiveNameKey first = passiveNameKey next := by
  induction scripts with
  | symm _ ih => exact ih.symm
  | trans _ _ before after => exact before.trans after
  | ascribeBuilt _ _ ih => exact ih
  | _ => rfl

theorem PassiveName.checked_scriptNonjoin {left right : Nat} {first next : CutSource scope decls}
    (different : left ≠ right) (former : PassiveName left first) (latter : PassiveName right next) :
    ¬ ScriptJoin (checkedScriptWithCutRepair host) first next := by
  rintro ⟨one, two, firstPath, nextPath, scripts⟩
  have firstName := former.checked_preserved firstPath
  have nextName := latter.checked_preserved nextPath
  have key {term : CutSource scope decls} {label : Nat} (entry : PassiveName label term) :
      passiveNameKey term = some label := by
    cases entry <;> rfl
  exact different (Option.some.inj ((key firstName).symm.trans (scripts.passiveNameKey_eq.trans (key nextName))))

private theorem names_disprove_opposite {source first next : CutSource scope decls}
    (lower : PrincipalRoot host source first) (upper : PrincipalRoot host source next)
    (opposite : OppositeDeclaredEndpointPair source first next)
    (namedFirst : PassiveName 7 first) (namedNext : PassiveName 8 next) : ¬ CheckedOppositeEndpointJoins host :=
  fun solve => PassiveName.checked_scriptNonjoin (by decide : (7 : Nat) ≠ 8) namedFirst namedNext
    (solve lower upper opposite)

/-- The already accepted literal false-face fixture remains a
counterexample after adding certified annotations and the checked
endpoint/cut shortcut. -/
theorem exists_failed_checked_opposite_endpoints :
    ∃ host : Host, ¬ CheckedOppositeEndpointJoins host := by
  obtain ⟨lower, upper, _, oldNonjoin⟩ := EmptyPathExample.checked_empty_face_nonjoin
  have opposite := (lower.canonicalSource_sameRoot_cases upper).resolve_left oldNonjoin
  exact ⟨_, names_disprove_opposite lower upper opposite (.ascribe _) (.ascribe _)⟩

theorem PassiveName.checked_quotient_nonjoin {left right : Nat} {first next : CutSource scope decls}
    (different : left ≠ right) (former : PassiveName left first) (latter : PassiveName right next) :
    ¬ ReductionJoin (QuotientScriptStep (checkedScriptWithCutRepair host)) (scriptClass first) (scriptClass next) :=
  fun joined => former.checked_scriptNonjoin different latter
    ((ScriptJoin.iff_quotientJoin (checkedScriptWithCutRepair_replay host) first next).mpr joined)

/-- Both contractions of the actual checked false-face source
project to quotient steps. Its two distinct passive endpoints have
no directed join on the checked script quotient. -/
theorem exists_checked_opposite_quotient_peak :
    ∃ (host : Host) (context : Presheaf.{0}) (count : Nat)
      (scope : Telescope context count) (decls : VariableDeclarations scope)
      (source first next : CutSource scope decls),
      PrincipalRoot host source first ∧ PrincipalRoot host source next ∧
      OppositeDeclaredEndpointPair source first next ∧
      QuotientScriptStep (checkedScriptWithCutRepair host) (scriptClass source) (scriptClass first) ∧
      QuotientScriptStep (checkedScriptWithCutRepair host) (scriptClass source) (scriptClass next) ∧
      ¬ ReductionJoin (QuotientScriptStep (checkedScriptWithCutRepair host)) (scriptClass first) (scriptClass next) := by
  have quote {thisHost : Host} {context : Presheaf.{0}} {n : Nat} {scope : Telescope context n}
      {decls : VariableDeclarations scope} {source target : CutSource scope decls}
      (edge : PrincipalRoot thisHost source target) :
      QuotientScriptStep (checkedScriptWithCutRepair thisHost) (scriptClass source) (scriptClass target) :=
    ⟨source, target, .root (checkedScriptWithCutRepair_includesPrincipal thisHost edge), rfl, rfl⟩
  obtain ⟨lower, upper, _, oldNonjoin⟩ := EmptyPathExample.checked_empty_face_nonjoin
  have opposite := (lower.canonicalSource_sameRoot_cases upper).resolve_left oldNonjoin
  exact ⟨_, _, _, _, _, _, _, _, lower, upper, opposite, quote lower, quote upper,
    PassiveName.checked_quotient_nonjoin (by decide : (7 : Nat) ≠ 8) (.ascribe _) (.ascribe _)⟩

/-- Add the existing typed empty result to the checked calculus at
the result level. Written reductions are unchanged. Discharging a
checked written result reaches the empty system at its exact
formation. -/
inductive CheckedEmptyResultStep (host : Host) : EmptySystemResult scope decls → EmptySystemResult scope decls → Prop
  | written {first next : CutSource scope decls} :
      ContextStep (checkedScriptWithCutRepair host) first next →
      CheckedEmptyResultStep host (.written first) (.written next)
  | discharge {term : CutSource scope decls} {read : SurfaceReading scope}
      (empty : EmptyCubeContext context) (checked : Derives host term read) :
      CheckedEmptyResultStep host (.written term) (.zero (inferredExpected read.inferredMember) empty)

theorem CheckedEmptyResultStep.observe_eq {first next : EmptySystemResult scope decls}
    (step : CheckedEmptyResultStep host first next) : first.observe host = next.observe host := by
  cases step with
  | written move => exact (move.toEquality (checkedScriptWithCutRepair_sound host)).observe_eq
  | discharge empty checked => exact (EmptySystemResult.Step.discharge empty checked).observe_eq

private theorem zero_accessible (host : Host) (goal : ExpectedType context) (empty : EmptyCubeContext context) :
    Acc (fun next first : EmptySystemResult scope decls => CheckedEmptyResultStep host first next) (.zero goal empty) :=
  .intro _ (fun _ step => nomatch step)

private theorem written_accessible (host : Host) {term : CutSource scope decls}
    (accessible : Acc (fun next first : CutSource scope decls => ContextStep (checkedScriptWithCutRepair host) first next) term) :
    Acc (fun next first : EmptySystemResult scope decls => CheckedEmptyResultStep host first next) (.written term) := by
  induction accessible with
  | intro current _ ih =>
    refine .intro _ (fun next step => ?_)
    cases step with
    | written move => exact ih _ move
    | discharge empty _ => exact zero_accessible host _ empty

theorem CheckedEmptyResultStep.stronglyNormalizing (host : Host) :
    WellFounded (fun next first : EmptySystemResult scope decls => CheckedEmptyResultStep host first next) := by
  have written : WellFounded (fun next first : CutSource scope decls => ContextStep (checkedScriptWithCutRepair host) first next) := by
    apply Subrelation.wf _ (InvImage.wf scriptClass (checkedScriptWithCutRepair_stronglyNormalizing host))
    intro target source actual
    exact ⟨source, target, actual, rfl, rfl⟩
  refine ⟨fun current => ?_⟩
  cases current with
  | written term => exact written_accessible host (written.apply term)
  | zero goal empty => exact zero_accessible host goal empty

/-- Every checked opposite endpoint pair has a literal one-step
common result in the typed empty-result presentation. The proof
uses the actual accepted endpoints and does not compare their
written names. -/
theorem checked_opposite_endpoints_zero_join {source first next : CutSource scope decls}
    (left : PrincipalRoot host source first) (right : PrincipalRoot host source next)
    (opposite : OppositeDeclaredEndpointPair source first next) :
    ReductionJoin (CheckedEmptyResultStep host) (.written first) (.written next) := by
  obtain ⟨leftCheck⟩ := left.exact
  obtain ⟨rightCheck⟩ := right.exact
  let empty : EmptyCubeContext context := opposite.pointwiseEmpty
  have same : inferredExpected leftCheck.after.inferredMember = inferredExpected rightCheck.after.inferredMember :=
    congrArg inferredExpected (leftCheck.joinReadings rightCheck).reads
  refine ⟨.zero _ empty, .single (.discharge empty leftCheck.targetAt), ?_⟩
  rw [same]
  exact .single (.discharge empty rightCheck.targetAt)

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
