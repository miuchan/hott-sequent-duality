import CubicalLexicalDirectCodeAscription

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open SimpleFunctions (ReductionJoin ReductionPath)

variable {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}
variable {host : Host}

private def administrativeHead : {c : Presheaf.{0}} → {n : Nat} → {s : Telescope c n} →
    {ds : VariableDeclarations s} → CutSource s ds → Prop
  | _, _, _, _, .ascribeBuilt _ _ | _, _, _, _, .ascribeBuiltCode _ _ => True
  | _, _, _, _, _ => False

private theorem ascriptionComputation_administrative {source target : CutSource scope decls}
    (move : (ascriptionComputationRules host).moves source target) : administrativeHead source := by
  rcases move with (ordinary | code) | expose
  · cases ordinary
    exact True.intro
  · cases code
    exact True.intro
  · cases expose
    exact True.intro

private theorem principal_not_administrative {source target : CutSource scope decls}
    (move : PrincipalRoot host source target) : ¬ administrativeHead source := by
  cases move <;> exact id

def checkTypeIdentity (tests : KanRootTests host)
    (written : Expr .formation count scope.dimensionCount) (body : CutSource scope decls) :
    Option {target // IdentityAscriptionRoot host (.ascribeBuilt written body) target} := do
  let formed : {answer : Lexical.TypeReading context // infer host scope decls written = some answer} ←
    (infer host scope decls written).attach
  let read : {answer : SurfaceReading scope // eliminate host body = some answer} ← (eliminate host body).attach
  let whole ← checkExactReading tests read.val formed.val.expected
  let form := whole.val.term.read.formation
  let goal := formed.val.expected
  let identity := FibrantIso.identity goal.type
  letI := tests.matchOffer form goal.form identity
  if selected : host.lexical.conversions.query form goal.form = some identity then
    let accepted := eliminate_reflects host body _ read.property
    return ⟨body, .erase ((infer_iff _ _ _ _ _).mp formed.property) (whole.property ▸ accepted) selected⟩
  else none

theorem checkTypeIdentity_present (tests : KanRootTests host)
    {written : Expr .formation count scope.dimensionCount} {body : CutSource scope decls}
    (erase : IdentityAscriptionRoot host (.ascribeBuilt written body) body) :
    (checkTypeIdentity tests written body).isSome = true := by
  cases erase with
  | erase formed accepted selected =>
    rename_i goal metadata whole
    unfold checkTypeIdentity
    rw [Option.attach_eq_some _ ⟨(⟨goal, metadata⟩ : Lexical.TypeReading context), (infer_iff _ _ _ _ _).mpr formed⟩]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [Option.attach_eq_some _ ⟨_, accepted.accepts⟩]
    simp only [Option.bind_some]
    rw [checkExactReading_complete tests whole]
    exact congrArg Option.isSome (@dite_eq_left _ (tests.matchOffer _ _ _) selected _ _ _)

def checkCodeIdentity (tests : KanRootTests host)
    (written : Expr .code count scope.dimensionCount) (body : CutSource scope decls) :
    Option {target // IdentityCodeAscriptionRoot host (.ascribeBuiltCode written body) target} := do
  let formed : {answer : Reading context // infer host scope decls written = some answer} ←
    (infer host scope decls written).attach
  let read : {answer : SurfaceReading scope // eliminate host body = some answer} ← (eliminate host body).attach
  let whole ← checkExactReading tests read.val ⟨formed.val.asType.type, formed.val.asType.form⟩
  let form := whole.val.term.read.formation
  let goal := formed.val.formed.expected.form
  let wanted := decodedToFormed formed.val
  letI := tests.matchOffer form goal wanted
  if selected : host.lexical.conversions.query form goal = some wanted then
    let accepted := eliminate_reflects host body _ read.property
    return ⟨body, .erase ((infer_iff _ _ _ _ _).mp formed.property) (whole.property ▸ accepted) selected⟩
  else none

theorem checkCodeIdentity_present (tests : KanRootTests host)
    {written : Expr .code count scope.dimensionCount} {body : CutSource scope decls}
    (erase : IdentityCodeAscriptionRoot host (.ascribeBuiltCode written body) body) :
    (checkCodeIdentity tests written body).isSome = true := by
  cases erase with
  | erase formed accepted selected =>
    rename_i code whole
    unfold checkCodeIdentity
    rw [Option.attach_eq_some _ ⟨code, (infer_iff _ _ _ _ _).mpr formed⟩]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [Option.attach_eq_some _ ⟨_, accepted.accepts⟩]
    simp only [Option.bind_some]
    rw [checkExactReading_complete (goal := ⟨code.asType.type, code.asType.form⟩) tests whole]
    exact congrArg Option.isSome (@dite_eq_left _ (tests.matchOffer _ _ _) selected _ _ _)

def checkCodeExposure (tests : KanRootTests host)
    (written : Expr .code count scope.dimensionCount) (body : CutSource scope decls) :
    Option {target // CodeAscriptionExposureRoot host (.ascribeBuiltCode written body) target} := do
  let formed : {answer : Reading context // infer host scope decls written = some answer} ←
    (infer host scope decls written).attach
  let read : {answer : SurfaceReading scope // eliminate host body = some answer} ← (eliminate host body).attach
  match offered : host.lexical.conversions.query read.val.formation formed.val.formed.expected.form with
  | none => none
  | some iso =>
    let decoded := formed.val.asType.form
    let wanted := decodedTarget formed.val iso
    letI := tests.matchOffer read.val.formation decoded wanted
    if selected : host.lexical.conversions.query read.val.formation decoded = some wanted then
      return ⟨.ascribeBuilt (.decode written) body, .expose ((infer_iff _ _ _ _ _).mp formed.property)
        (eliminate_reflects host body _ read.property) offered selected⟩
    else none

theorem checkCodeExposure_present (tests : KanRootTests host)
    {written : Expr .code count scope.dimensionCount} {body : CutSource scope decls}
    (expose : CodeAscriptionExposureRoot host (.ascribeBuiltCode written body) (.ascribeBuilt (.decode written) body)) :
    (checkCodeExposure tests written body).isSome = true := by
  cases expose with
  | expose formed accepted original selected =>
    rename_i code read iso
    unfold checkCodeExposure
    rw [Option.attach_eq_some _ ⟨code, (infer_iff _ _ _ _ _).mpr formed⟩]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [Option.attach_eq_some _ ⟨read, accepted.accepts⟩]
    simp only [Option.bind_some]
    split
    · rename_i missing
      exact (Option.some_ne_none iso (original.symm.trans missing)).elim
    · rename_i found offered
      have same : iso = found := Option.some.inj (original.symm.trans offered)
      subst found
      exact congrArg Option.isSome (@dite_eq_left _ (tests.matchOffer _ _ _) selected _ _ _)

private theorem optionOrElse_isSome {α : Type u} (test : Option α) (fallback : Unit → Option α) :
    (test.orElse fallback).isSome = (test.isSome || (fallback ()).isSome) := by
  cases test <;> rfl

private def selectAscription (tests : KanRootTests host) :
    (source : CutSource scope decls) → Option {target // (ascriptionComputationRules host).moves source target}
  | .ascribeBuilt written body =>
    (checkTypeIdentity tests written body).map fun found => ⟨found.val, .inl (.inl found.property)⟩
  | .ascribeBuiltCode written body =>
    ((checkCodeIdentity tests written body).map fun found => ⟨found.val, .inl (.inr found.property)⟩).orElse fun _ =>
      (checkCodeExposure tests written body).map fun found => ⟨found.val, .inr found.property⟩
  | _ => none

private theorem selectAscription_present (tests : KanRootTests host)
    {source target : CutSource scope decls} (move : (ascriptionComputationRules host).moves source target) :
    (selectAscription tests source).isSome = true := by
  rcases move with (ordinary | code) | expose
  · cases ordinary with
    | erase formed checked exactOffer =>
      rw [selectAscription, Option.isSome_map]
      exact checkTypeIdentity_present tests (.erase formed checked exactOffer)
  · cases code with
    | erase formed checked exactOffer =>
      simp only [selectAscription, optionOrElse_isSome, Option.isSome_map]
      simp [checkCodeIdentity_present tests (.erase formed checked exactOffer)]
  · cases expose with
    | expose formed checked original exposure =>
      simp only [selectAscription, optionOrElse_isSome, Option.isSome_map]
      simp [checkCodeExposure_present tests (.expose formed checked original exposure)]

namespace PrincipalSelectionProfile

variable (profile : PrincipalSelectionProfile host)

private def selectedWithIdentityAscriptions : RootRelation :=
  ⟨fun first next => profile.selectedMoves first next ∨ (identityAscriptionRules host).moves first next⟩

/-- Keep the actual principal selector and all three checked
ascription computations in a single contextual relation. -/
def selectedAscriptionRules : RootRelation :=
  withCodeExposure host profile.selectedWithIdentityAscriptions

theorem selectedAscription_moves_iff {first next : CutSource scope decls} :
    profile.selectedAscriptionRules.moves first next ↔
      profile.selectedMoves first next ∨ (ascriptionComputationRules host).moves first next :=
  or_assoc

theorem selectedAscription_sound : RootSound profile.selectedAscriptionRules host :=
  withCodeExposure_sound (base := profile.selectedWithIdentityAscriptions)
    (fun move => move.elim profile.selected_sound (identityAscriptionRules_sound host))

private theorem selectedWithIdentityAscriptions_decreases : RootDecreasing profile.selectedWithIdentityAscriptions :=
  fun move => move.elim profile.selected_decreases (identityAscriptionRules_decreases host)

theorem selectedAscription_stronglyNormalizing :
    WellFounded (fun next first : CutSource scope decls => ContextStep profile.selectedAscriptionRules first next) :=
  withCodeExposure_terminating profile.selectedWithIdentityAscriptions_decreases

private theorem selectedAscription_excludes_intro : ExcludesPrincipalIntro profile.selectedAscriptionRules := by
  intro _ _ _ _ _ _ move shell
  rcases profile.selectedAscription_moves_iff.mp move with principal | ascription
  · cases profile.selected_principal principal <;> exact shell
  · rcases ascription with (ordinary | code) | expose
    · cases ordinary
      exact shell
    · cases code
      exact shell
    · cases expose
      exact shell

theorem selectedAscription_rootPeaks : RootContextPeaks profile.selectedAscriptionRules := by
  intro _ _ _ _ _ _ _ origin competing
  rcases profile.selectedAscription_moves_iff.mp origin with principal | ascription
  · refine profile.selected_rootPeak_with (fun move => profile.selectedAscription_moves_iff.mpr (.inl move))
      profile.selectedAscription_sound profile.selectedAscription_excludes_intro ?_ principal competing
    intro _ _ _ _ _ _ _ own other
    rcases profile.selectedAscription_moves_iff.mp other with selected | admin
    · exact Option.some.inj (own.symm.trans selected)
    · exact (principal_not_administrative (profile.selected_principal own)
        (ascriptionComputation_administrative admin)).elim
  · refine ascriptionComputation_rootPeak_with (fun move => profile.selectedAscription_moves_iff.mpr (.inr move))
      profile.selectedAscription_sound ascription ?_ competing
    intro _ other
    rcases profile.selectedAscription_moves_iff.mp other with principal | admin
    · exact (principal_not_administrative (profile.selected_principal principal)
        (ascriptionComputation_administrative ascription)).elim
    · exact admin

theorem selectedAscription_confluent {source first next : CutSource scope decls}
    (left : ContextSteps profile.selectedAscriptionRules source first)
    (right : ContextSteps profile.selectedAscriptionRules source next) :
    ReductionJoin (ContextStep profile.selectedAscriptionRules) first next :=
  ContextSteps.confluent_of_rootPeaks profile.selectedAscription_rootPeaks
    profile.selectedAscription_stronglyNormalizing left right

theorem selectedAscription_path_readback {first next : CutSource scope decls}
    (path : ContextSteps profile.selectedAscriptionRules first next) (receiver : Conversions) :
    (compile host first).bind (ParameterSurface.infer receiver) =
      (compile host next).bind (ParameterSurface.infer receiver) := by
  rw [observe_compiled, observe_compiled]
  exact (path.toEquality profile.selectedAscription_sound).observe_eq

def selectedAscriptionSelector : RootSelector profile.selectedAscriptionRules where
  next source :=
    ((profile.selectedSelector.next source).map fun found =>
      ⟨found.val, profile.selectedAscription_moves_iff.mpr (.inl found.property)⟩).orElse fun _ =>
      (selectAscription profile.kan.tests source).map fun found =>
        ⟨found.val, profile.selectedAscription_moves_iff.mpr (.inr found.property)⟩
  exhausted source missing target move := by
    have empty : ((profile.selectedSelector.next source).isSome ||
        (selectAscription profile.kan.tests source).isSome) = false := by
      have both := congrArg Option.isSome missing
      simpa only [optionOrElse_isSome, Option.isSome_map, Option.isSome_none] using both
    rcases profile.selectedAscription_moves_iff.mp move with principal | ascription
    · have unavailable : profile.selectedSelector.next source = none := by simpa using (Bool.or_eq_false_iff.mp empty).1
      exact profile.selectedSelector.exhausted source unavailable target principal
    · have present := selectAscription_present profile.kan.tests ascription
      rw [(Bool.or_eq_false_iff.mp empty).2] at present
      exact Bool.false_ne_true present

/-- Follow the exact contextual selector. A code exposure decreases the
annotation component when the term weight stays fixed. -/
def normalizeSelectedAscription (term : CutSource scope decls) :
    FinishedReduction profile.selectedAscriptionRules term :=
  match found : profile.selectedAscriptionSelector.locate term with
  | none => ⟨term, .refl _, (profile.selectedAscriptionSelector.locate_none_iff term).mp found⟩
  | some selected =>
    let rest := normalizeSelectedAscription selected.val
    ⟨rest.normal, .more selected.property rest.path, rest.terminal⟩
termination_by (term.reductionWeight, term.quoteShapeCost)
decreasing_by exact withCodeExposure_rank_lt profile.selectedWithIdentityAscriptions_decreases selected.property

theorem normalizeSelectedAscription_readback (term : CutSource scope decls) (receiver : Conversions) :
    (compile host term).bind (ParameterSurface.infer receiver) =
      (compile host (profile.normalizeSelectedAscription term).normal).bind (ParameterSurface.infer receiver) :=
  profile.selectedAscription_path_readback (profile.normalizeSelectedAscription term).path receiver

theorem normalizeSelectedAscription_unique {term normal : CutSource scope decls}
    (path : ContextSteps profile.selectedAscriptionRules term normal)
    (terminal : ∀ target, ¬ ContextStep profile.selectedAscriptionRules normal target) :
    (profile.normalizeSelectedAscription term).normal = normal :=
  ContextSteps.terminal_unique_of_rootPeaks profile.selectedAscription_rootPeaks
    profile.selectedAscription_stronglyNormalizing (profile.normalizeSelectedAscription term).path path
    (profile.normalizeSelectedAscription term).terminal terminal

theorem normalizeSelectedAscription_eq_iff (first next : CutSource scope decls) :
    (profile.normalizeSelectedAscription first).normal = (profile.normalizeSelectedAscription next).normal ↔
      SourceConversion profile.selectedAscriptionRules first next := by
  constructor
  · intro same
    have left : SourceConversion profile.selectedAscriptionRules first (profile.normalizeSelectedAscription first).normal :=
      (profile.normalizeSelectedAscription first).path.lift id (fun move => .single (.inl move))
    have right : SourceConversion profile.selectedAscriptionRules next (profile.normalizeSelectedAscription first).normal := by
      rw [same]
      exact (profile.normalizeSelectedAscription next).path.lift id (fun move => .single (.inl move))
    exact left.trans right.reverse
  · have edge {before after : CutSource scope decls} (step : ContextStep profile.selectedAscriptionRules before after) :
        (profile.normalizeSelectedAscription before).normal = (profile.normalizeSelectedAscription after).normal :=
      profile.normalizeSelectedAscription_unique (.more step (profile.normalizeSelectedAscription after).path)
        (profile.normalizeSelectedAscription after).terminal
    intro conversion
    induction conversion with
    | refl => rfl
    | more move _ rest =>
      exact (move.elim edge (fun backwards => (edge backwards).symm)).trans rest

variable {reading : InferredMember context}

abbrev SelectedAscriptionFormationStep :=
  TermFormationState.Step (observation := fun term : CutSource scope decls => observe host term)
    (reading := reading) (ContextStep profile.selectedAscriptionRules)

theorem selectedAscriptionFormation_stronglyNormalizing :
    WellFounded (fun next first : SelectedPrincipalFormationState (scope := scope) (decls := decls) host reading =>
      profile.SelectedAscriptionFormationStep first next) :=
  TermFormationState.stronglyNormalizing profile.selectedAscription_stronglyNormalizing

theorem selectedAscriptionFormation_confluent
    {source first next : SelectedPrincipalFormationState (scope := scope) (decls := decls) host reading}
    (left : ReductionPath profile.SelectedAscriptionFormationStep source first)
    (right : ReductionPath profile.SelectedAscriptionFormationStep source next) :
    ReductionJoin profile.SelectedAscriptionFormationStep first next :=
  (TermFormationState.join_iff_script_join (term := ContextStep profile.selectedAscriptionRules)
    (fun move => (move.toEquality profile.selectedAscription_sound).observe_eq)).mpr
    (profile.selectedAscription_confluent (TermFormationState.scriptPath left) (TermFormationState.scriptPath right))

end PrincipalSelectionProfile

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
