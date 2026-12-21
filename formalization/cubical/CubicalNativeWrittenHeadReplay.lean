import CubicalNativeWrittenBoundaryReplay

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)
open BoundSides (Dimension)
open NativeCutProof (CompiledReadingConversion ExactNativeComputations writtenReplayComputations symmetricConversion_underPremise)
open SurfaceReading (ProductHead SumHead productAt sumAt pathAtHead unglueAtHead)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n}

section Heads

variable {system : ExactNativeComputations}

local notation "Replay" => fun first next => CompiledReadingConversion first next system

private theorem aligned_operand {first next : SurfaceReading s} (moves : Replay first next) :
    ∃ term : ParameterDecorated s first.member, next = .ofDecorated term := by
  cases next with
  | mk type member term =>
    obtain ⟨sameType, sameMember, _⟩ := InferredMember.mk.inj moves.preserves_inferred
    change first.type = type at sameType
    subst type
    have same : first.member = member := eq_of_heq sameMember
    subst member
    exact ⟨term, rfl⟩

/-- Both operands receive the same canonical comparison at the
identical inferred formation. The proof below it still moves in its
original native fibre. -/
theorem NativeCutProof.CompiledReadingConversion.expose {first next : SurfaceReading s}
    (moves : Replay first next) :
    Replay first.expose next.expose := by
  obtain ⟨term, rfl⟩ := aligned_operand moves
  have same : first.formation = term.read.formation :=
    eq_of_heq (InferredMember.mk.inj moves.preserves_inferred).2.2
  let rebuilt := first.formation.rebuild (Map.identityMap c)
  let iso := rebuilt.comparison.identityIso
  let inverse : FibrantIso first.type rebuilt.value :=
    ⟨iso.backward, iso.forward, iso.forward_backward, iso.backward_forward, iso.backward_preserves, iso.forward_preserves⟩
  have literal : (SurfaceReading.ofDecorated term).expose =
      .ofDecorated (.convert rebuilt.tree inverse term) := by
    unfold SurfaceReading.expose
    change (let rebuilt := term.read.formation.rebuild (Map.identityMap c)
      let iso := rebuilt.comparison.identityIso
      SurfaceReading.ofDecorated (.convert rebuilt.tree
        ⟨iso.backward, iso.forward, iso.forward_backward, iso.backward_forward, iso.backward_preserves, iso.forward_preserves⟩ term)) = _
    rw [← same]
  rw [literal]
  exact symmetricConversion_underPremise moves (NativeJudgement.convert rebuilt.tree inverse)
    (fun step => .convert rebuilt.tree inverse step)

/-- Successful checks have related outputs, and failed head
recognition is shared by both inputs. -/
private inductive OptionalReplay {A : Type u} (related : A → A → Prop) : Option A → Option A → Prop where
  | none : OptionalReplay related none none
  | some {first next : A} : related first next → OptionalReplay related (some first) (some next)

private def firstAvailable (direct fallback : Option A) : Option A :=
  match direct with
  | some head => some head
  | none => fallback

private theorem OptionalReplay.firstAvailable {A : Type u} {related : A → A → Prop}
    {before after fallbackBefore fallbackAfter : Option A}
    (primary : OptionalReplay related before after) (fallback : OptionalReplay related fallbackBefore fallbackAfter) :
    OptionalReplay related (firstAvailable before fallbackBefore) (firstAvailable after fallbackAfter) := by
  cases primary with
  | none => exact fallback
  | some same => exact .some same

private theorem OptionalReplay.target_of_some {A : Type u} {related : A → A → Prop} {first : A} {next : Option A}
    (seen : OptionalReplay related (Option.some first) next) :
    ∃ reached, next = Option.some reached ∧ related first reached := by
  cases seen with
  | some relation => exact ⟨_, rfl, relation⟩

private theorem OptionalReplay.toOptionRel {A : Type u} {related : A → A → Prop} {first next : Option A}
    (seen : OptionalReplay related first next) : Option.Rel related first next := by
  cases seen with
  | none => exact .none
  | some evidence => exact .some evidence

private def ProductReplay (system : ExactNativeComputations) (first next : ProductHead s) : Prop :=
  ∃ term : ParameterDecorated s first.member, ∃ exact : term.read.formation = .pi first.head first.tail,
    next = { first with term := term, formation := exact } ∧
    CompiledReadingConversion (.ofDecorated first.term) (.ofDecorated term) system

private def SumReplay (system : ExactNativeComputations) (first next : SumHead s) : Prop :=
  ∃ term : ParameterDecorated s first.member, ∃ exact : term.read.formation = .sigma first.head first.tail,
    next = { first with term := term, formation := exact } ∧
    CompiledReadingConversion (.ofDecorated first.term) (.ofDecorated term) system

private theorem productAt_replay {A : Small c} (form : Derivation c A) {value : Section A}
    (first next : ParameterDecorated s value) (left : first.read.formation = form) (right : next.read.formation = form)
    (moves : Replay (.ofDecorated first) (.ofDecorated next)) :
    OptionalReplay (ProductReplay system) ((productAt form first left).map Subtype.val) ((productAt form next right).map Subtype.val) := by
  cases form
  case pi => exact .some ⟨next, right, rfl, moves⟩
  all_goals exact .none

private theorem sumAt_replay {A : Small c} (form : Derivation c A) {value : Section A}
    (first next : ParameterDecorated s value) (left : first.read.formation = form) (right : next.read.formation = form)
    (moves : Replay (.ofDecorated first) (.ofDecorated next)) :
    OptionalReplay (SumReplay system) ((sumAt form first left).map Subtype.val) ((sumAt form next right).map Subtype.val) := by
  cases form
  case sigma => exact .some ⟨next, right, rfl, moves⟩
  all_goals exact .none

private theorem visibleProduct_map {A : Small c} (form : Derivation c A) {value : Section A}
    (term : ParameterDecorated s value) (given : term.read.formation = form) :
    (SurfaceReading.ofDecorated term).visibleProduct.map Subtype.val = (productAt form term given).map Subtype.val := by
  subst form
  rfl

private theorem visibleSum_map {A : Small c} (form : Derivation c A) {value : Section A}
    (term : ParameterDecorated s value) (given : term.read.formation = form) :
    (SurfaceReading.ofDecorated term).visibleSum.map Subtype.val = (sumAt form term given).map Subtype.val := by
  subst form
  rfl

private theorem visibleProduct_replay {first next : SurfaceReading s} (moves : Replay first next) :
    OptionalReplay (ProductReplay system) (first.visibleProduct.map Subtype.val) (next.visibleProduct.map Subtype.val) := by
  obtain ⟨term, rfl⟩ := aligned_operand moves
  have same : first.formation = term.read.formation :=
    eq_of_heq (InferredMember.mk.inj moves.preserves_inferred).2.2
  rw [visibleProduct_map first.formation term same.symm]
  exact productAt_replay first.formation first.term term rfl same.symm moves

private theorem visibleSum_replay {first next : SurfaceReading s} (moves : Replay first next) :
    OptionalReplay (SumReplay system) (first.visibleSum.map Subtype.val) (next.visibleSum.map Subtype.val) := by
  obtain ⟨term, rfl⟩ := aligned_operand moves
  have same : first.formation = term.read.formation :=
    eq_of_heq (InferredMember.mk.inj moves.preserves_inferred).2.2
  rw [visibleSum_map first.formation term same.symm]
  exact sumAt_replay first.formation first.term term rfl same.symm moves

private theorem productHead_as_firstAvailable (read : SurfaceReading s) :
    read.productHead = firstAvailable (read.visibleProduct.map Subtype.val) (read.expose.visibleProduct.map Subtype.val) := by
  unfold SurfaceReading.productHead
  cases read.visibleProduct <;> rfl

private theorem sumHead_as_firstAvailable (read : SurfaceReading s) :
    read.sumHead = firstAvailable (read.visibleSum.map Subtype.val) (read.expose.visibleSum.map Subtype.val) := by
  unfold SurfaceReading.sumHead
  cases read.visibleSum <;> rfl

private theorem productHead_replay {first next : SurfaceReading s} (moves : Replay first next) :
    OptionalReplay (ProductReplay system) first.productHead next.productHead := by
  rw [productHead_as_firstAvailable, productHead_as_firstAvailable]
  exact (visibleProduct_replay moves).firstAvailable (visibleProduct_replay moves.expose)

private theorem sumHead_replay {first next : SurfaceReading s} (moves : Replay first next) :
    OptionalReplay (SumReplay system) first.sumHead next.sumHead := by
  rw [sumHead_as_firstAvailable, sumHead_as_firstAvailable]
  exact (visibleSum_replay moves).firstAvailable (visibleSum_replay moves.expose)

private theorem pathAtHead_replay (position : WrittenPosition s) {A : Small c} (form : Derivation c A)
    {value : Section A} (first next : ParameterDecorated s value)
    (moves : Replay (.ofDecorated first) (.ofDecorated next)) :
    OptionalReplay Replay (pathAtHead position form first) (pathAtHead position form next) := by
  cases form
  case path family data =>
    exact .some (symmetricConversion_underPremise moves
      (fun proof => NativeJudgement.pathApply family data proof position.interpret)
      (fun edge => .pathApply family data position.interpret edge))
  all_goals exact .none

private theorem unglueAtHead_replay {A : Small c} (form : Derivation c A)
    {value : Section A} (first next : ParameterDecorated s value)
    (moves : Replay (.ofDecorated first) (.ofDecorated next)) :
    OptionalReplay Replay (unglueAtHead form first) (unglueAtHead form next) := by
  cases form
  case glue base part extension =>
    let formed : DependentGlue.Formation c := ⟨_, base, part, extension⟩
    exact .some (symmetricConversion_underPremise moves (NativeJudgement.unglue formed) (fun edge => .unglue formed edge))
  all_goals exact .none

private theorem visiblePath_replay (position : WrittenPosition s) {first next : SurfaceReading s}
    (moves : Replay first next) :
    OptionalReplay Replay (pathAtHead position first.formation first.term)
      (pathAtHead position next.formation next.term) := by
  obtain ⟨term, rfl⟩ := aligned_operand moves
  have same : first.formation = term.read.formation :=
    eq_of_heq (InferredMember.mk.inj moves.preserves_inferred).2.2
  change OptionalReplay Replay _ (pathAtHead position term.read.formation term)
  rw [← same]
  exact pathAtHead_replay position first.formation first.term term moves

private theorem visibleUnglue_replay {first next : SurfaceReading s}
    (moves : Replay first next) :
    OptionalReplay Replay (unglueAtHead first.formation first.term) (unglueAtHead next.formation next.term) := by
  obtain ⟨term, rfl⟩ := aligned_operand moves
  have same : first.formation = term.read.formation :=
    eq_of_heq (InferredMember.mk.inj moves.preserves_inferred).2.2
  change OptionalReplay Replay _ (unglueAtHead term.read.formation term)
  rw [← same]
  exact unglueAtHead_replay first.formation first.term term moves

private theorem pathApply_as_firstAvailable (read : SurfaceReading s) (position : WrittenPosition s) :
    read.pathApply position = firstAvailable (pathAtHead position read.formation read.term)
      (pathAtHead position read.expose.formation read.expose.term) := by
  unfold SurfaceReading.pathApply firstAvailable
  cases pathAtHead position read.formation read.term <;> rfl

private theorem unglue_as_firstAvailable (read : SurfaceReading s) :
    read.unglue = firstAvailable (unglueAtHead read.formation read.term)
      (unglueAtHead read.expose.formation read.expose.term) := by
  unfold SurfaceReading.unglue firstAvailable
  cases unglueAtHead read.formation read.term <;> rfl

private theorem pathApply_replay (position : WrittenPosition s) {first next : SurfaceReading s}
    (moves : Replay first next) :
    OptionalReplay Replay (first.pathApply position) (next.pathApply position) := by
  rw [pathApply_as_firstAvailable, pathApply_as_firstAvailable]
  exact (visiblePath_replay position moves).firstAvailable (visiblePath_replay position moves.expose)

private theorem unglue_replay {first next : SurfaceReading s} (moves : Replay first next) :
    OptionalReplay Replay first.unglue next.unglue := by
  rw [unglue_as_firstAvailable, unglue_as_firstAvailable]
  exact (visibleUnglue_replay moves).firstAvailable (visibleUnglue_replay moves.expose)

/-- Lift matching successful checks in both directions to a relation
that also records simultaneous failure. -/
theorem optionRelation_of_rechecks {A : Type u} {rel : A → A → Prop} {left right : Option A}
    (forward : ∀ a, left = some a → ∃ b, right = some b ∧ rel a b)
    (backward : ∀ b, right = some b → ∃ a, left = some a ∧ rel a b) :
    Option.Rel rel left right := by
  cases left with
  | none =>
    cases right with
    | none => exact .none
    | some b =>
      obtain ⟨_, impossible, _⟩ := backward b rfl
      cases impossible
  | some a =>
    obtain ⟨b, rfl, evidence⟩ := forward a rfl
    exact .some evidence

private theorem application_rechecks (registry : Conversions)
    {fn nextFn arg nextArg result : SurfaceReading s} (function : Replay fn nextFn) (argument : Replay arg nextArg)
    (checked : SurfaceReading.apply registry fn arg = some result) :
    ∃ next, SurfaceReading.apply registry nextFn nextArg = some next ∧ Replay result next := by
  obtain ⟨head, visible, used, chosen, rfl⟩ := (SurfaceReading.apply_exact registry fn arg result).mp checked
  have heads := productHead_replay function
  rw [visible] at heads
  obtain ⟨target, found, ⟨term, formation, rfl, first⟩⟩ := heads.target_of_some
  obtain ⟨nextTerm, nextFormation, nextChosen, second⟩ := argument.coerce registry head.head used chosen
  have replayFn := symmetricConversion_underPremise first
    (fun proof => NativeJudgement.apply head.tail proof used.term.read.allowCuts)
    (fun edge => .applyFn head.tail used.term.read.allowCuts edge)
  have replayArg := second.applyArgument ({ head with term := term, formation := formation } : ProductHead s)
  exact ⟨_, (SurfaceReading.apply_exact registry _ _ _).mpr
    ⟨_, found, ⟨used.member, nextTerm, nextFormation⟩, nextChosen, rfl⟩, replayFn.trans replayArg⟩

theorem NativeCutProof.CompiledReadingConversion.applyOptions (registry : Conversions)
    {fn nextFn arg nextArg : SurfaceReading s} (function : Replay fn nextFn) (argument : Replay arg nextArg) :
    Option.Rel Replay (SurfaceReading.apply registry fn arg) (SurfaceReading.apply registry nextFn nextArg) :=
  optionRelation_of_rechecks (fun _ => application_rechecks registry function argument)
    (fun _ checked => by
      obtain ⟨_, accepted, replay⟩ := application_rechecks registry function.reverse argument.reverse checked
      exact ⟨_, accepted, replay.reverse⟩)

private theorem first_rechecks {first next result : SurfaceReading s} (moves : Replay first next)
    (checked : first.first = some result) :
    ∃ found, next.first = some found ∧ Replay result found := by
  obtain ⟨head, visible, rfl⟩ := (SurfaceReading.first_exact first result).mp checked
  have heads := sumHead_replay moves
  rw [visible] at heads
  obtain ⟨_, found, ⟨term, formation, rfl, replay⟩⟩ := heads.target_of_some
  exact ⟨_, (SurfaceReading.first_exact _ _).mpr ⟨_, found, rfl⟩,
    symmetricConversion_underPremise replay (NativeJudgement.first head.head) (fun edge => .first head.head edge)⟩

theorem NativeCutProof.CompiledReadingConversion.firstOptions {first next : SurfaceReading s}
    (moves : Replay first next) : Option.Rel Replay first.first next.first :=
  optionRelation_of_rechecks (fun _ => first_rechecks moves)
    (fun _ checked => by
      obtain ⟨_, accepted, replay⟩ := first_rechecks moves.reverse checked
      exact ⟨_, accepted, replay.reverse⟩)

private theorem second_rechecks {first next result : SurfaceReading s} (moves : Replay first next)
    (checked : first.second = some result) :
    ∃ found, next.second = some found ∧ Replay result found := by
  obtain ⟨head, visible, rfl⟩ := (SurfaceReading.second_exact first result).mp checked
  have heads := sumHead_replay moves
  rw [visible] at heads
  obtain ⟨_, found, ⟨term, formation, rfl, replay⟩⟩ := heads.target_of_some
  exact ⟨_, (SurfaceReading.second_exact _ _).mpr ⟨_, found, rfl⟩,
    symmetricConversion_underPremise replay (NativeJudgement.second head.tail) (fun edge => .second head.tail edge)⟩

theorem NativeCutProof.CompiledReadingConversion.secondOptions {first next : SurfaceReading s}
    (moves : Replay first next) : Option.Rel Replay first.second next.second :=
  optionRelation_of_rechecks (fun _ => second_rechecks moves)
    (fun _ checked => by
      obtain ⟨_, accepted, replay⟩ := second_rechecks moves.reverse checked
      exact ⟨_, accepted, replay.reverse⟩)

theorem NativeCutProof.CompiledReadingConversion.pathApplyOptions (position : Dimension s.dimensionCount)
    {first next : SurfaceReading s} (moves : Replay first next) :
    Option.Rel Replay (first.pathApplyScoped position) (next.pathApplyScoped position) :=
  (pathApply_replay (WrittenPosition.ofScoped s position) moves).toOptionRel

theorem NativeCutProof.CompiledReadingConversion.unglueOptions {first next : SurfaceReading s} (moves : Replay first next) :
    Option.Rel Replay first.unglue next.unglue :=
  (unglue_replay moves).toOptionRel

end Heads

namespace CheckedNativeReplay

variable {decls : VariableDeclarations s} {host : Host}

variable {system : ExactNativeComputations} {admission : RootRelation}

local notation "Rechecks" => fun first next => CheckedNativeReplay host first next system admission

/-- Recheck the actual application after computing in its function
operand. The selected product formation and the argument's registered
conversion are literally the original ones. -/
theorem applyFn (argument : CutSource s decls) {first next : CutSource s decls}
    (move : Rechecks first next) :
    Rechecks (.apply first argument) (.apply next argument) := by
  refine ⟨.applyFn argument move.admitted, ?_⟩
  intro reading checked
  cases checked with
  | apply fnAt selected argAt offered =>
    rename_i original argRead head operand
    obtain ⟨result, accepted, native⟩ := move.recheck fnAt
    have both := productHead_replay native
    rw [selected] at both
    obtain ⟨_, visible, ⟨term, exactFormation, rfl, same⟩⟩ := both.target_of_some
    have replay := symmetricConversion_underPremise same
      (fun proof => NativeJudgement.apply head.tail proof operand.term.read.allowCuts)
      (fun step => .applyFn head.tail operand.term.read.allowCuts step)
    exact ⟨_, .apply accepted visible argAt offered, replay⟩

theorem first {before after : CutSource s decls} (move : Rechecks before after) :
    Rechecks (.first before) (.first after) := by
  refine ⟨.first move.admitted, ?_⟩
  intro reading checked
  cases checked with
  | first pairAt selected =>
    obtain ⟨head, old, rfl⟩ := SurfaceReading.first_exact _ _ |>.mp selected
    obtain ⟨_, accepted, native⟩ := move.recheck pairAt
    have both := sumHead_replay native
    rw [old] at both
    obtain ⟨_, visible, ⟨term, exactFormation, rfl, same⟩⟩ := both.target_of_some
    have replay := symmetricConversion_underPremise same (NativeJudgement.first head.head)
      (fun step => .first head.head step)
    exact ⟨_, .first accepted ((SurfaceReading.first_exact _ _).mpr ⟨_, visible, rfl⟩), replay⟩

/-- The second projection reuses the original dependent sum family,
including its actual instantiated fibre. -/
theorem second {before after : CutSource s decls} (move : Rechecks before after) :
    Rechecks (.second before) (.second after) := by
  refine ⟨.second move.admitted, ?_⟩
  intro reading checked
  cases checked with
  | second pairAt selected =>
    obtain ⟨head, old, rfl⟩ := SurfaceReading.second_exact _ _ |>.mp selected
    obtain ⟨_, accepted, native⟩ := move.recheck pairAt
    have both := sumHead_replay native
    rw [old] at both
    obtain ⟨_, visible, ⟨term, exactFormation, rfl, same⟩⟩ := both.target_of_some
    have replay := symmetricConversion_underPremise same (NativeJudgement.second head.tail)
      (fun step => .second head.tail step)
    exact ⟨_, .second accepted ((SurfaceReading.second_exact _ _).mpr ⟨_, visible, rfl⟩), replay⟩

theorem pathApply (position : Dimension s.dimensionCount) {before after : CutSource s decls}
    (move : Rechecks before after) :
    Rechecks (.pathApply before position) (.pathApply after position) := by
  refine ⟨.pathApply position move.admitted, ?_⟩
  intro reading checked
  cases checked with
  | pathApply operand selected =>
    obtain ⟨_, accepted, native⟩ := move.recheck operand
    have both := pathApply_replay (WrittenPosition.ofScoped s position) native
    change SurfaceReading.pathApply _ (WrittenPosition.ofScoped s position) = some reading at selected
    rw [selected] at both
    obtain ⟨_, actual, replay⟩ := both.target_of_some
    exact ⟨_, .pathApply accepted actual, replay⟩

theorem unglue {before after : CutSource s decls} (move : Rechecks before after) :
    Rechecks (.unglue before) (.unglue after) := by
  refine ⟨.unglue move.admitted, ?_⟩
  intro reading checked
  cases checked with
  | unglue operand selected =>
    obtain ⟨_, accepted, native⟩ := move.recheck operand
    have both := unglue_replay native
    rw [selected] at both
    obtain ⟨_, actual, replay⟩ := both.target_of_some
    exact ⟨_, .unglue accepted actual, replay⟩

end CheckedNativeReplay

/-- Adjoining any roots whose literal checked compilations replay
automatically gives a replay in every actual written term position. -/
def RootsReplayNatively (host : Host) (rule : RootRelation)
    (system : ExactNativeComputations := writtenReplayComputations)
    (admission : RootRelation := checkedScriptComputations host) : Prop :=
  ∀ {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {decls : VariableDeclarations s}
    {first next : CutSource s decls}, rule.moves first next → CheckedNativeReplay host first next system admission

theorem ContextStep.replay_native_allContexts {host : Host} {rule admission : RootRelation} {system : ExactNativeComputations}
    (roots : RootsReplayNatively host rule system admission)
    {decls : VariableDeclarations s} {first next : CutSource s decls} (move : ContextStep rule first next) :
    CheckedNativeReplay host first next system admission := by
  induction move with
  | root step => exact roots step
  | ascribeBuilt type _ ih => exact ih.ascribeBuilt type
  | ascribeBuiltCode code _ ih => exact ih.ascribeBuiltCode code
  | cut ctx _ ih => exact ih.cut ctx
  | lambda head _ ih => exact ih.lambda head
  | applyFn argument _ ih => exact ih.applyFn argument
  | applyArg fn _ ih => exact ih.applyArg fn
  | pairLeft head tail right _ ih => exact ih.pairLeft head tail right
  | pairRight head tail left _ ih => exact ih.pairRight head tail left
  | first _ ih => exact ih.first
  | second _ ih => exact ih.second
  | pathAbstract _ ih => exact ih.pathAbstract
  | pathLower family upper body _ ih => exact ih.pathLower family upper body
  | pathUpper family lower body _ ih => exact ih.pathUpper family lower body
  | pathBody family lower upper _ ih => exact ih.pathBody family lower upper
  | pathApply position _ ih => exact ih.pathApply position
  | glueBase formed part _ ih => exact ih.glueBase part
  | gluePart formed base _ ih => exact ih.gluePart base
  | unglue _ ih => exact ih.unglue
  | composeCap family guards walls _ ih => exact ih.composeCap family guards walls
  | composeWall family cap guards focus _ unchanged ih => exact ih.composeWall family cap guards focus unchanged

theorem principalRules_replayNatively (host : Host) : RootsReplayNatively host (principalRules host) :=
  fun step => .ofWrittenStep (.principal step)

theorem checkedPrincipalAscriptions_replayNatively (host : Host) :
    RootsReplayNatively host (withAscriptionAliases (withIdentityAscriptions (principalRules host) host)
      host writtenFormationRank) := by
  intro c n s decls first next root
  rcases root with ((principal | identity) | alias)
  · exact .ofWrittenStep (.principal principal)
  · exact .ofWrittenStep (.identity identity)
  · exact .ofWrittenStep (.alias alias)

open SimpleFunctions (ReductionJoin)
open NativeCutProof (CompletedStep completed ofReading)

variable {decls : VariableDeclarations s}

/-- Script recodings preserve the literal decorated compilation, so
an actual checked reading descends to the original script quotient. -/
def readScriptClass (host : Host) (source : ScriptClass s decls) : Option (SurfaceReading s) :=
  Quotient.lift (s := scriptSetoid s decls) (eliminate host)
    (fun _ _ equivalent => ScriptEquivalent.eliminate_eq equivalent host) source

private theorem replay_script_edge {host : Host} {rule admission : RootRelation} {system : ExactNativeComputations}
    (roots : RootsReplayNatively host rule system admission)
    {first next : ScriptClass s decls} (step : QuotientScriptStep rule first next)
    {read : SurfaceReading s} (checked : readScriptClass host first = some read) :
    ∃ result, readScriptClass host next = some result ∧ CompiledReadingConversion read result system := by
  obtain ⟨origin, endpoint, actual, rfl, rfl⟩ := step
  have admitted := actual.replay_native_allContexts roots
  obtain ⟨result, accepted, native⟩ := admitted.recheck (eliminate_reflects host origin read checked)
  exact ⟨result, accepted.accepts, native⟩

private theorem replay_reversed_script_edge {host : Host} {rule admission : RootRelation} {system : ExactNativeComputations}
    (roots : RootsReplayNatively host rule system admission) (sound : RootSound admission host)
    {first next : ScriptClass s decls} (step : QuotientScriptStep rule next first)
    {read : SurfaceReading s} (checked : readScriptClass host first = some read) :
    ∃ result, readScriptClass host next = some result ∧ CompiledReadingConversion read result system := by
  obtain ⟨origin, endpoint, actual, rfl, rfl⟩ := step
  have admitted := actual.replay_native_allContexts roots
  have after := eliminate_reflects host endpoint read checked
  obtain ⟨sourceRead, before, _⟩ := (admitted.admitted.toEquality sound).symm.transport after
  obtain ⟨_, reached, native⟩ := admitted.recheck before
  exact ⟨sourceRead, before.accepts, sameReading reached after ▸ native.reverse⟩

/-- Finite conversion on the actual original script classes maps to
native conversion of the literal emissions. Each directed or
backward edge uses its representative and the checked host.
Changing the spelling of a substitution preserves the literal reading. -/
theorem ScriptClassConversion.replay_nativeWith {host : Host} {rule admission : RootRelation} {system : ExactNativeComputations}
    (roots : RootsReplayNatively host rule system admission) (sound : RootSound admission host)
    {first next : ScriptClass s decls} (path : ScriptClassConversion rule first next)
    {read : SurfaceReading s} (checked : readScriptClass host first = some read) :
    ∃ result, readScriptClass host next = some result ∧ CompiledReadingConversion read result system := by
  induction path generalizing read with
  | refl => exact ⟨_, checked, .refl _⟩
  | more edge _ ih =>
    obtain ⟨_, middle, firstPart⟩ := edge.elim
      (fun step => replay_script_edge roots step checked)
      (fun step => replay_reversed_script_edge roots sound step checked)
    obtain ⟨result, accepted, secondPart⟩ := ih middle
    exact ⟨result, accepted, firstPart.trans secondPart⟩

theorem ScriptClassConversion.replay_native {host : Host} {rule : RootRelation} (roots : RootsReplayNatively host rule)
    {first next : ScriptClass s decls} (path : ScriptClassConversion rule first next)
    {read : SurfaceReading s} (checked : readScriptClass host first = some read) :
    ∃ result, readScriptClass host next = some result ∧ CompiledReadingConversion read result :=
  path.replay_nativeWith roots (checkedScriptComputations_sound host) checked

/-- Original contextual principal reduction, written identity
ascription erasure and checked aliases replay through all term
constructors. The completed join relates all pairs of exact traces. -/
theorem principalAndAscriptionConversion_replays_completed {host : Host} {first next : CutSource s decls}
    (path : ScriptClassConversion
      (withAscriptionAliases (withIdentityAscriptions (principalRules host) host) host writtenFormationRank)
      (scriptClass first) (scriptClass next))
    {read : SurfaceReading s} (checked : Derives host first read) :
    ∃ result, Derives host next result ∧
      ReductionJoin CompletedStep (completed (ofReading read)) (completed (ofReading result)) ∧
      ∀ (left : ExactNativeTrace read first.explicitCuts) (right : ExactNativeTrace result next.explicitCuts),
        ReductionJoin CompletedStep (completed left.atProof) (completed right.atProof) := by
  obtain ⟨result, compiled, native⟩ := path.replay_native (checkedPrincipalAscriptions_replayNatively host) checked.accepts
  exact ⟨result, eliminate_reflects host next result compiled, native.completed_join, native.completed_join_on_exactTraces⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
