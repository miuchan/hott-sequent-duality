import CubicalLexicalDirectNamedWallErasureJoins
import CubicalLexicalDirectKanResidualAliasPeaks

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open SimpleFunctions (ReductionJoin ReductionPath)
open CutBoundary (upperWallCut fullWallTarget)
open Lexical (SubstitutionContext)
open AnchoredNames

variable {host : Host} {context : Presheaf.{0}} {scope : Telescope context n} {decls : VariableDeclarations scope}

private def innerName : CutSource scope decls → Option Nat
  | .name label => some label
  | _ => none

private theorem innerName_exact {term : CutSource scope decls} {label : Nat} (named : innerName term = some label) :
    term = .name label := by
  cases term <;> simp_all only [innerName, Option.some.injEq, reduceCtorEq]

private def wallName : CutSource scope decls → Option Nat
  | .ascribeBuilt _ (.cut _ (.ascribeBuilt _ body)) => innerName body
  | _ => none

private theorem wallName_fill (frame : NamedWallFrame scope decls) (label : Nat) :
    wallName (frame.fill label) = some label := by
  cases frame
  rfl

private theorem name_no_identity {label : Nat} {after : CutSource scope decls}
    (step : ContextStep (identityAscriptionRules host) (.name label) after) : False := by
  cases step with
  | root atName =>
    rcases atName with type | code
    · cases type
    · cases code

private theorem identity_erases_to_operand {written : Expr .formation n scope.dimensionCount} {body after : CutSource scope decls}
    (erase : IdentityAscriptionRoot host (.ascribeBuilt written body) after) : after = body := by
  cases erase
  rfl

private def ErasedWallWitness (host : Host) (frame : NamedWallFrame scope decls) (label : Nat) : Prop :=
  match frame with
  | .mk ctx _ wall =>
    ∃ (goal : ExpectedType ctx.old) (reading : SurfaceReading ctx.source)
      (minimum : LeastWrittenAnnotation host ctx.sourceDecls goal),
      Derives host (.name (decls := ctx.sourceDecls) label) reading ∧
        literalReadingType reading = goal ∧ minimum.selected.1 = wall

/-- The actual erased output retains its literal named frame. Its
outer type is least and its outer identity erasure would have
already been possible before the checked wall erasure. -/
structure ErasedNamedFacts (host : Host) (frame : NamedWallFrame scope decls)
    (label : Nat) (target : CutSource scope decls) : Prop where
  literal : target = frame.erasedFill label
  noAlias : ∀ {after}, ¬ CanonicalTypeAliasRoot host target after
  noIdentity : ∀ {after}, ¬ IdentityAscriptionRoot host target after
  wallWitness : ErasedWallWitness host frame label

section Wall

variable {arity : Nat} {family : Expr .formation n (scope.dimensionCount + 1)} {cap : CutSource scope decls}
variable {guards : Fin arity → WrittenFace scope} {walls : ∀ i, WallSource (decls := decls) guards i}
variable {head : CheckedKanHead host family cap guards walls}

theorem KanRootCertificate.erased_named_facts {i : Fin arity} {codes : KanAnnotations scope}
    (cert : KanRootCertificate head i codes) (least : AscriptionGoalTests host)
    (frame : NamedWallFrame scope decls) (label : Nat)
    (sourceEq : (cert.canonicalize least).target = frame.fill label) {target : CutSource scope decls}
    (identity : ContextStep (identityAscriptionRules host) (cert.canonicalize least).target target) :
    ErasedNamedFacts host frame label target := by
  let ctx := upperWallCut decls (guards i) cert.full
  let chosen := cert.canonicalCodes least
  let checkedFrame : NamedWallFrame scope decls := .mk ctx chosen.upper chosen.wall
  have rawNamed : walls i = .name label :=
    innerName_exact ((congrArg wallName sourceEq).trans (wallName_fill frame label))
  have withFrame : (cert.canonicalize least).target = checkedFrame.fill label :=
    congrArg (fun body => fullWallTarget (guards i) cert.full body chosen.wall chosen.upper) rawNamed
  have sameFrame := (NamedWallFrame.fill_inj (withFrame.symm.trans sourceEq)).1
  rcases (cert.canonicalize least).identity_residual_view identity with ⟨wallIdentity, literal⟩ | ⟨_, inside, _⟩
  · have erasedEq : target = checkedFrame.erasedFill label :=
      literal.trans (congrArg (fun body => CutSource.ascribeBuilt chosen.upper (.cut ctx body)) rawNamed)
    refine ⟨erasedEq.trans (congrArg (fun site => site.erasedFill label) sameFrame), ?_, ?_, ?_⟩
    · intro after alias
      rw [literal] at alias
      exact (cert.leastUpper least).no_head_alias alias
    · intro after erase
      rw [literal] at erase
      have only := identity_erases_to_operand erase
      subst after
      have wallEquality : ContextualEquality host (.ascribeBuilt chosen.wall (walls i)) (walls i) :=
        identityAscriptionRules_sound host (.inl wallIdentity)
      have upperEquality : ContextualEquality host (.cut ctx (.ascribeBuilt chosen.wall (walls i))) (.cut ctx (walls i)) :=
        .cut ctx wallEquality
      exact (cert.canonicalize least).no_upper_identity (erase.replayBody upperEquality.symm)
    · obtain ⟨deleted⟩ := wallIdentity.exact
      have checked := Derives.ascribeBuilt (cert.canonicalize least).wallAt.accepts
        (head.wallsAt i) (head.boundary.wallsChecked i)
      have casts :=
        (congrArg SurfaceReading.inferredMember (sameReading checked deleted.sourceAt)).trans deleted.reads
      have rawGoal : literalReadingType deleted.after =
          ⟨_, .pull head.ambient.expected.form (guards i).interpret.includeInterval⟩ :=
        congrArg inferredExpected (casts.symm.trans (head.boundary.walls i).literalReading)
      have named : Derives host (.name label) deleted.after :=
        (congrArg (fun wall : WallSource (decls := decls) guards i => Derives host wall deleted.after) rawNamed).mp deleted.targetAt
      have witness : ErasedWallWitness host checkedFrame label :=
        ⟨_, deleted.after, cert.leastWall least, named, rawGoal, rfl⟩
      exact (congrArg (fun actual => ErasedWallWitness host actual label) sameFrame).mp witness
  · rw [rawNamed] at inside
    exact (name_no_identity inside).elim

end Wall

/-- If the retained typed cut and upper code agree, two actual
certified erasures of one term have the same deleted least wall
spelling. The original exact formation is recovered from the raw name
at the actual source of this cut. -/
theorem ErasedNamedFacts.deletedWall_unique (ctx : SubstitutionContext)
    (upper : Expr .formation ctx.m ctx.target.dimensionCount)
    {firstWall nextWall : Expr .formation ctx.n ctx.source.dimensionCount} {left right : Nat}
    {term : CutSource ctx.target ctx.targetDecls}
    (first : ErasedNamedFacts host (.mk ctx upper firstWall) left term)
    (next : ErasedNamedFacts host (.mk ctx upper nextWall) right term) :
    left = right ∧ firstWall = nextWall := by
  have named := congrArg primitiveLabelSum (first.literal.symm.trans next.literal)
  simp only [NamedWallFrame.erasedFill_labels] at named
  refine ⟨named, ?_⟩
  subst right
  obtain ⟨leftGoal, leftReading, a, leftAt, leftExact, leftSpelling⟩ := first.wallWitness
  obtain ⟨rightGoal, rightReading, b, rightAt, rightExact, rightSpelling⟩ := next.wallWitness
  have same := leftExact.symm.trans ((congrArg literalReadingType (sameReading leftAt rightAt)).trans rightExact)
  cases same
  exact leftSpelling.symm.trans ((a.same_spelling b).trans rightSpelling)

namespace GuardedKanProfile

variable (profile : GuardedKanProfile host) (least : AscriptionGoalTests host)
variable (graphs : NamedWallGraphs (profile.canonicalRoot least))

private def ActualCanonicalResidual (term : CutSource scope decls) : Prop :=
  ∃ (arity : Nat) (family : Expr .formation n (scope.dimensionCount + 1)) (cap : CutSource scope decls)
    (guards : Fin arity → WrittenFace scope) (walls : ∀ i, WallSource (decls := decls) guards i),
    profile.canonicalMoves least (.compose family cap guards walls) term

private theorem firstWalkEdge {edges : List LabelGraph.Edge} {first next : Nat}
    (walk : LabelGraph.Walk edges first next) (distinct : first ≠ next) :
    ∃ neighbor, LabelGraph.Step edges first neighbor := by
  cases walk with
  | refl => exact (distinct rfl).elim
  | more edge _ => exact ⟨_, edge⟩

private theorem actualCanonical_of_component_source {first next : CutSource scope decls}
    (move : (graphs.relation).moves first next) : profile.ActualCanonicalResidual least first := by
  obtain ⟨frame, label, rfl, lowers, _⟩ := move
  obtain ⟨_, edge⟩ := firstWalkEdge (LabelGraph.least (graphs frame).edges label).property (Nat.ne_of_gt lowers)
  obtain ⟨arity, family, cap, guards, walls, origin, _⟩ := ((graphs frame).replay edge).shared
  exact ⟨arity, family, cap, guards, walls, origin⟩

private theorem actualCanonical_of_component_target {first next : CutSource scope decls}
    (move : (graphs.relation).moves first next) : profile.ActualCanonicalResidual least next := by
  obtain ⟨frame, label, _, lowers, literal⟩ := move
  let reversed := LabelGraph.walk_reverse (graphs frame).symmetric (LabelGraph.least (graphs frame).edges label).property
  obtain ⟨_, edge⟩ := firstWalkEdge reversed (Nat.ne_of_lt lowers)
  obtain ⟨arity, family, cap, guards, walls, origin, _⟩ := ((graphs frame).replay edge).shared
  exact literal.symm ▸ (show profile.ActualCanonicalResidual least _ from ⟨arity, family, cap, guards, walls, origin⟩)

private theorem erased_facts_of_actual_canonical {source target : CutSource scope decls}
    (original : profile.ActualCanonicalResidual least source) (frame : NamedWallFrame scope decls)
    (label : Nat) (literal : source = frame.fill label) (erase : ContextStep (identityAscriptionRules host) source target) :
    ErasedNamedFacts host frame label target := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, cert, rfl⟩ := original
  exact cert.erased_named_facts least frame label literal erase

variable (records : ErasureSlideCatalogue (profile.canonicalRoot least))

theorem component_erasureArm_facts (frame : NamedWallFrame scope decls) (label : Nat)
    {prior target : CutSource scope decls}
    (arrival : (graphs.relation).moves prior (frame.fill label))
    (arm : profile.componentErasureArm least graphs records (frame.fill label) target) :
    ∃ erasedLabel, ErasedNamedFacts host frame erasedLabel target := by
  rcases arm with (component | recorded) | identity
  · obtain ⟨previous, move, erase⟩ := component
    have canonical := profile.actualCanonical_of_component_source least graphs move
    obtain ⟨frameBefore, older, equalBefore, _, atHere⟩ := move
    have sameFrame := (NamedWallFrame.fill_inj atHere).1
    have literal := equalBefore.trans (congrArg (fun value => value.fill older) sameFrame.symm)
    exact ⟨older, profile.erased_facts_of_actual_canonical least canonical frame older literal erase⟩
  · obtain ⟨origin, _, erase⟩ := recorded
    obtain ⟨older, _, literal, _, _⟩ := origin.merge.named_frame_erasures profile least frame label
    obtain ⟨arity, family, cap, guards, walls, first, _⟩ := origin.merge.fork.shared
    have canonical : profile.ActualCanonicalResidual least origin.original := ⟨arity, family, cap, guards, walls, first⟩
    exact ⟨older, profile.erased_facts_of_actual_canonical least canonical frame older literal erase⟩
  · exact ⟨label, profile.erased_facts_of_actual_canonical least
      (profile.actualCanonical_of_component_target least graphs arrival) frame label rfl identity⟩

/-- Both ends of a post-component root were obtained by real checked
erasures in the underlying canonical named frame. -/
theorem postComponent_facts {source target : CutSource scope decls}
    (root : (profile.postComponentErasureRules least graphs records).moves source target) :
    ∃ frame leftLabel rightLabel, ErasedNamedFacts host frame leftLabel source ∧ ErasedNamedFacts host frame rightLabel target := by
  obtain ⟨frame, original, _, _, _, _, _, left, right, component⟩ := root
  have predecessor : ∃ before, (graphs.relation).moves before (frame.fill original) := by
    rcases component with previous | previous
    · obtain ⟨_, arrival, _⟩ := previous
      exact ⟨_, arrival⟩
    · obtain ⟨_, arrival, _⟩ := previous
      exact ⟨_, arrival⟩
  obtain ⟨_, arrival⟩ := predecessor
  obtain ⟨leftLabel, before⟩ := profile.component_erasureArm_facts least graphs records frame original arrival left
  obtain ⟨rightLabel, after⟩ := profile.component_erasureArm_facts least graphs records frame original arrival right
  exact ⟨frame, leftLabel, rightLabel, before, after⟩

theorem postComponent_sourceFacts {source target : CutSource scope decls}
    (root : (profile.postComponentErasureRules least graphs records).moves source target) :
    ∃ frame label, ErasedNamedFacts host frame label source := by
  obtain ⟨frame, label, _, facts, _⟩ := profile.postComponent_facts least graphs records root
  exact ⟨frame, label, facts⟩

private def hasReductionHead : CutSource scope decls → Bool
  | .compose _ _ _ _ | .ascribeBuilt _ _ | .ascribeBuiltCode _ _ => true
  | _ => false

private theorem canonical_has_head {source target : CutSource scope decls}
    (canonical : profile.canonicalMoves least source target) : hasReductionHead source = true := by
  cases source <;> first | rfl | exact canonical.elim

private theorem residual_has_head {source : CutSource scope decls}
    (canonical : profile.ActualCanonicalResidual least source) : hasReductionHead source = true := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩ := canonical
  rfl

private theorem erasedHasHead (frame : NamedWallFrame scope decls) (label : Nat) :
    hasReductionHead (frame.erasedFill label) = true := by
  cases frame
  rfl

/-- Every actual root of the enlarged phase has a visible compose or
ascription head. In particular none is available at a cut or name. -/
theorem componentErasureJoins_has_head {source target : CutSource scope decls}
    (move : (profile.selectedWithComponentErasureJoins least graphs records).moves source target) :
    hasReductionHead source = true := by
  rcases move with ((((((selected | alias) | merge) | identity) | recorded) | graph) | erased) | post
  · exact profile.canonical_has_head least (profile.selected_canonical least selected)
  · cases alias
    rfl
  · obtain ⟨arity, family, cap, guards, walls, actual, _⟩ := merge.fork.shared
    exact profile.residual_has_head least ⟨arity, family, cap, guards, walls, actual⟩
  · rcases identity with typed | coded
    · cases typed; rfl
    · cases coded; rfl
  · obtain ⟨origin, _, _⟩ := recorded
    obtain ⟨arity, family, cap, guards, walls, _, actual⟩ := origin.merge.fork.shared
    exact profile.residual_has_head least ⟨arity, family, cap, guards, walls, actual⟩
  · exact profile.residual_has_head least (profile.actualCanonical_of_component_source least graphs graph)
  · obtain ⟨_, arrival, _⟩ := erased
    exact profile.residual_has_head least (profile.actualCanonical_of_component_target least graphs arrival)
  · obtain ⟨frame, _, label, _, rfl, _, _, _, _, _⟩ := post
    exact erasedHasHead frame label

private theorem canonicalResidual_weight {term : CutSource scope decls}
    (canonical : profile.ActualCanonicalResidual least term) : 4 ≤ term.reductionWeight := by
  obtain ⟨_, _, _, guards, walls, _, row, _, _, _, cert, rfl⟩ := canonical
  have positive := reductionWeight_pos (walls row)
  change 4 ≤ (walls row).reductionWeight + 1 + 1 + 1
  omega

private theorem erasedFrame_weight (frame : NamedWallFrame scope decls) (label : Nat) :
    (frame.erasedFill label).reductionWeight = 3 := by
  cases frame
  rfl

private theorem erasedFrame_no_canonical {frame : NamedWallFrame scope decls} {label : Nat} {target : CutSource scope decls}
    (move : profile.canonicalMoves least (frame.erasedFill label) target) : False := by
  cases frame
  exact move

private theorem codeIdentity_not_written {type : Expr .formation n scope.dimensionCount} {body target : CutSource scope decls}
    (move : IdentityCodeAscriptionRoot host (.ascribeBuilt type body) target) : False := by
  cases move

private theorem erasedFrame_no_codeIdentity {frame : NamedWallFrame scope decls} {label : Nat} {target : CutSource scope decls}
    (move : IdentityCodeAscriptionRoot host (frame.erasedFill label) target) : False := by
  cases frame
  exact codeIdentity_not_written move

private theorem erasedFrame_no_earlier_root {frame : NamedWallFrame scope decls} {label : Nat}
    {source target : CutSource scope decls} (facts : ErasedNamedFacts host frame label source)
    (move : (profile.selectedWithComponentErasures least records graphs).moves source target) : False := by
  have weight := (congrArg reductionWeight facts.literal).trans (erasedFrame_weight frame label)
  rcases move with (((((selected | alias) | merge) | identity) | recorded) | graph) | erased
  · have canonical := profile.selected_canonical least selected
    rw [facts.literal] at canonical
    exact profile.erasedFrame_no_canonical least canonical
  · exact facts.noAlias alias
  · obtain ⟨arity, family, cap, guards, walls, actual, _⟩ := merge.fork.shared
    have atLeast := profile.canonicalResidual_weight least ⟨arity, family, cap, guards, walls, actual⟩
    omega
  · rcases identity with typed | coded
    · exact facts.noIdentity typed
    · rw [facts.literal] at coded
      exact erasedFrame_no_codeIdentity coded
  · obtain ⟨origin, _, _⟩ := recorded
    obtain ⟨arity, family, cap, guards, walls, _, actual⟩ := origin.merge.fork.shared
    have atLeast := profile.canonicalResidual_weight least ⟨arity, family, cap, guards, walls, actual⟩
    omega
  · have atLeast := profile.canonicalResidual_weight least (profile.actualCanonical_of_component_source least graphs graph)
    omega
  · obtain ⟨_, arrival, _⟩ := erased
    have atLeast := profile.canonicalResidual_weight least (profile.actualCanonical_of_component_target least graphs arrival)
    omega

private theorem stepAtName {rule : RootRelation} {label : Nat} {target : CutSource scope decls}
    (step : ContextStep rule (.name label) target) : rule.moves (.name label) target := by
  cases step with | root atHead => exact atHead

private theorem ascribedStepView {rule : RootRelation} {type : Expr .formation n scope.dimensionCount}
    {body target : CutSource scope decls} (step : ContextStep rule (.ascribeBuilt type body) target) :
    rule.moves (.ascribeBuilt type body) target ∨ ∃ changed, ContextStep rule body changed := by
  cases step with
  | root atHead => exact .inl atHead
  | ascribeBuilt _ inside => exact .inr ⟨_, inside⟩

private theorem noErasedFrameChild (frame : NamedWallFrame scope decls) (label : Nat)
    {target : CutSource scope decls}
    (step : ContextStep (profile.selectedWithComponentErasureJoins least graphs records) (frame.erasedFill label) target) :
    (profile.selectedWithComponentErasureJoins least graphs records).moves (frame.erasedFill label) target := by
  cases frame with
  | mk ctx upper _ =>
    rcases ascribedStepView step with top | ⟨_, child⟩
    · exact top
    · rcases child.cut_view with atCut | ⟨_, atName, _⟩
      · have impossible := profile.componentErasureJoins_has_head least graphs records atCut
        cases impossible
      · have impossible := profile.componentErasureJoins_has_head least graphs records (stepAtName atName)
        cases impossible

private theorem erasedFacts_only_post {source next : CutSource scope decls}
    {frame : NamedWallFrame scope decls} {label : Nat} (facts : ErasedNamedFacts host frame label source)
    (competing : ContextStep (profile.selectedWithComponentErasureJoins least graphs records) source next) :
    (profile.postComponentErasureRules least graphs records).moves source next := by
  have step := (congrArg (fun term => ContextStep (profile.selectedWithComponentErasureJoins least graphs records) term next)
    facts.literal).mp competing
  have root := (congrArg (fun term => (profile.selectedWithComponentErasureJoins least graphs records).moves term next)
    facts.literal).mpr (profile.noErasedFrameChild least graphs records frame label step)
  rcases root with before | after
  · exact (profile.erasedFrame_no_earlier_root least graphs records facts before).elim
  · exact after

/-- Every step competing with a real post-component root is another
post-component root at that same checked erased frame. -/
theorem postComponent_competing_is_root {source first next : CutSource scope decls}
    (post : (profile.postComponentErasureRules least graphs records).moves source first)
    (competing : ContextStep (profile.selectedWithComponentErasureJoins least graphs records) source next) :
    (profile.postComponentErasureRules least graphs records).moves source next := by
  obtain ⟨_, _, facts⟩ := profile.postComponent_sourceFacts least graphs records post
  exact profile.erasedFacts_only_post least graphs records facts competing

/-- A path that starts at a checked erased frame stays in the
post-component relation, including after each successive merge. -/
theorem postComponent_path_of_erasedFrame {source next : CutSource scope decls}
    (path : ContextSteps (profile.selectedWithComponentErasureJoins least graphs records) source next)
    (atSource : ∃ frame label, ErasedNamedFacts host frame label source) :
    ContextSteps (profile.postComponentErasureRules least graphs records) source next := by
  induction path with
  | refl => exact .refl _
  | more step _ later =>
    obtain ⟨_, _, facts⟩ := atSource
    have post := profile.erasedFacts_only_post least graphs records facts step
    obtain ⟨frame, _, targetLabel, _, reached⟩ := profile.postComponent_facts least graphs records post
    exact .more (.root post) (later ⟨frame, targetLabel, reached⟩)

/-- For roots of the post-component relation, local peaks in the
whole phase reduce exactly to pairs of its own root moves. -/
theorem postComponent_localPeaks_iff_rootPairs :
    (∀ {c : Presheaf.{0}} {k : Nat} {s : Telescope c k} {ds : VariableDeclarations s} {source first next : CutSource s ds},
      (profile.postComponentErasureRules least graphs records).moves source first →
      ContextStep (profile.selectedWithComponentErasureJoins least graphs records) source next →
      ReductionJoin (ContextStep (profile.selectedWithComponentErasureJoins least graphs records)) first next) ↔
    (∀ {c : Presheaf.{0}} {k : Nat} {s : Telescope c k} {ds : VariableDeclarations s} {source first next : CutSource s ds},
      (profile.postComponentErasureRules least graphs records).moves source first →
      (profile.postComponentErasureRules least graphs records).moves source next →
      ReductionJoin (ContextStep (profile.selectedWithComponentErasureJoins least graphs records)) first next) := by
  constructor
  · intro all _ _ _ _ _ _ _ before after
    exact all before (.root (.inr after))
  · intro all _ _ _ _ _ _ _ before after
    exact all before (profile.postComponent_competing_is_root least graphs records before after)

end GuardedKanProfile

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
