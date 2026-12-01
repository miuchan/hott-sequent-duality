import CubicalNativeWrittenContextReplay

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)
open DependentPaths (Ambient endpointSite BoundaryMatches)
open Lexical (checkedEndpoints)
open CutBoundary (GluePremises PathPremises KanPremises KanOperands pathResult)
open NativeCutProof (CompiledReadingConversion ExactNativeComputations writtenReplayComputations ofReading symmetricConversion_underPremise)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n}
variable {host : LexicalHost}

section Premises

variable {system : ExactNativeComputations}

local notation "Replay" => fun first next => CompiledReadingConversion first next system

section Glue

variable {formed : DependentGlue.Formation c}
  {base : SurfaceReading s} {part : SurfaceReading (.face s formed.input.face)}
  (checked : GluePremises host formed base part)

/-- Replay the selected base conversion without changing the Glue
face, the partial proof, or the checked agreement. -/
theorem replay_glue_base {next : SurfaceReading s} (path : Replay base next) :
    ∃ rebuilt : GluePremises host formed next part,
      Replay checked.result rebuilt.result := by
  obtain ⟨moved, formation, offered, lifted⟩ := path.coerce host.conversions formed.base checked.whole checked.baseChecked
  let whole : SurfaceAt s formed.base := ⟨checked.whole.member, moved, formation⟩
  let rebuilt : GluePremises host formed next part :=
    ⟨whole, checked.localPart, offered, checked.partChecked, checked.boundary, checked.offered, checked.fits⟩
  refine ⟨rebuilt, ?_⟩
  exact symmetricConversion_underPremise lifted
    (fun proof => NativeJudgement.glue formed proof checked.localPart.term.read.allowCuts checked.fits)
    (fun move => .glueBase formed checked.localPart.term.read.allowCuts checked.fits move)

/-- Replay the selected partial conversion at its actual face scope. -/
theorem replay_glue_part {next : SurfaceReading (.face s formed.input.face)} (path : Replay part next) :
    ∃ rebuilt : GluePremises host formed base next,
      Replay checked.result rebuilt.result := by
  obtain ⟨moved, formation, offered, lifted⟩ := path.coerce host.conversions formed.part checked.localPart checked.partChecked
  let localPart : SurfaceAt (.face s formed.input.face) formed.part := ⟨checked.localPart.member, moved, formation⟩
  let rebuilt : GluePremises host formed base next :=
    ⟨checked.whole, localPart, checked.baseChecked, offered, checked.boundary, checked.offered, checked.fits⟩
  refine ⟨rebuilt, ?_⟩
  exact symmetricConversion_underPremise lifted
    (fun proof => NativeJudgement.glue formed checked.whole.term.read.allowCuts proof checked.fits)
    (fun move => .gluePart formed checked.whole.term.read.allowCuts checked.fits move)

end Glue

section PathAt

variable {ambient : Ambient c} {form : Derivation _ ambient}
  {lower upper : SurfaceReading s} {line : SurfaceReading s.dimension}
  (checked : PathPremises host form lower upper line)

private def endpointProofs (low : SurfaceAt s (.pull form (endpointSite c false)))
    (high : SurfaceAt s (.pull form (endpointSite c true))) (i : Bool) :
    NativeJudgement true s ((checkedEndpoints form low high) i) :=
  match i with
  | false => low.term.read.allowCuts
  | true => high.term.read.allowCuts

private theorem pathResult_native (low : SurfaceAt s (.pull form (endpointSite c false)))
    (high : SurfaceAt s (.pull form (endpointSite c true))) (body : SurfaceAt s.dimension form)
    (fit : BoundaryMatches body.member (checkedEndpoints form low high)) :
    ofReading (pathResult form low high body fit) =
      ⟨_, _, .pathAt (endpointProofs low high) body.term.read.allowCuts fit⟩ := by
  let decorated : ∀ side, ParameterDecorated s ((checkedEndpoints form low high) side)
    | false => low.term
    | true => high.term
  have table : (fun i => (decorated i).read.allowCuts) = endpointProofs low high := by
    funext i
    cases i <;> rfl
  exact congrArg (fun ends => (⟨_, _, NativeJudgement.pathAt ends body.term.read.allowCuts fit⟩ : NativeCutProof s)) table


/-- Reuse the exact chosen lower endpoint conversion at the zero
pullback. The other endpoint, the line and the fit are kept. -/
theorem replay_path_lower {next : SurfaceReading s} (path : Replay lower next) :
    ∃ rebuilt : PathPremises host form next upper line,
      Replay checked.result rebuilt.result := by
  obtain ⟨moved, formation, offered, lifted⟩ :=
    path.coerce host.conversions (.pull form (endpointSite c false)) checked.low checked.lowChecked
  let low : SurfaceAt s (.pull form (endpointSite c false)) := ⟨checked.low.member, moved, formation⟩
  let rebuilt : PathPremises host form next upper line :=
    ⟨low, checked.high, checked.line, offered, checked.highChecked, checked.lineChecked, checked.boundary,
      checked.offered, checked.fits⟩
  let endpoints (proof : NativeJudgement true s checked.low.member) (i : Bool) :
      NativeJudgement true s ((checkedEndpoints form checked.low checked.high) i) :=
    match i with
    | false => proof
    | true => checked.high.term.read.allowCuts
  let plug (proof : NativeJudgement true s checked.low.member) :=
    NativeJudgement.pathAt (endpoints proof) checked.line.term.read.allowCuts checked.fits
  have inside := symmetricConversion_underPremise lifted plug (fun move =>
    .pathEndpoint checked.line.term.read.allowCuts checked.fits false move (by
      intro i other
      cases i
      · contradiction
      · rfl))
  refine ⟨rebuilt, ?_⟩
  unfold CompiledReadingConversion
  simp only [PathPremises.result, rebuilt, pathResult_native]
  exact inside


/-- Reuse the exact chosen upper endpoint conversion at the one
pullback, without changing its complementary endpoint or the line. -/
theorem replay_path_upper {next : SurfaceReading s} (path : Replay upper next) :
    ∃ rebuilt : PathPremises host form lower next line,
      Replay checked.result rebuilt.result := by
  obtain ⟨moved, formation, offered, lifted⟩ :=
    path.coerce host.conversions (.pull form (endpointSite c true)) checked.high checked.highChecked
  let high : SurfaceAt s (.pull form (endpointSite c true)) := ⟨checked.high.member, moved, formation⟩
  let rebuilt : PathPremises host form lower next line :=
    ⟨checked.low, high, checked.line, checked.lowChecked, offered, checked.lineChecked, checked.boundary,
      checked.offered, checked.fits⟩
  let endpoints (proof : NativeJudgement true s checked.high.member) (i : Bool) :
      NativeJudgement true s ((checkedEndpoints form checked.low checked.high) i) :=
    match i with
    | false => checked.low.term.read.allowCuts
    | true => proof
  let plug (proof : NativeJudgement true s checked.high.member) :=
    NativeJudgement.pathAt (endpoints proof) checked.line.term.read.allowCuts checked.fits
  have inside := symmetricConversion_underPremise lifted plug (fun move =>
    .pathEndpoint checked.line.term.read.allowCuts checked.fits true move (by
      intro i other
      cases i
      · rfl
      · contradiction))
  refine ⟨rebuilt, ?_⟩
  unfold CompiledReadingConversion
  simp only [PathPremises.result, rebuilt, pathResult_native]
  exact inside


/-- Replay the line in its enlarged dimension telescope while keeping
both checked endpoints and the original boundary witness. -/
theorem replay_path_line {next : SurfaceReading s.dimension} (path : Replay line next) :
    ∃ rebuilt : PathPremises host form lower upper next,
      Replay checked.result rebuilt.result := by
  obtain ⟨moved, formation, offered, lifted⟩ := path.coerce host.conversions form checked.line checked.lineChecked
  let line : SurfaceAt s.dimension form := ⟨checked.line.member, moved, formation⟩
  let rebuilt : PathPremises host form lower upper next :=
    ⟨checked.low, checked.high, line, checked.lowChecked, checked.highChecked, offered, checked.boundary,
      checked.offered, checked.fits⟩
  let endpoints := endpointProofs checked.low checked.high
  let plug (proof : NativeJudgement true s.dimension checked.line.member) := NativeJudgement.pathAt endpoints proof checked.fits
  have inside := symmetricConversion_underPremise lifted plug (fun move => .pathBody endpoints checked.fits move)
  refine ⟨rebuilt, ?_⟩
  unfold CompiledReadingConversion
  simp only [PathPremises.result, rebuilt, pathResult_native]
  exact inside


end PathAt

section Kan

open NativeCutProof (replacePremise)

variable {ambient : Lexical.TypeReading (Russell.UATransport.intervalProduct c)}
  {cap : SurfaceReading s} {box : KanOperands s}
  (checked : KanPremises host ambient cap box)

/-- Reapply the exact registered lower conversion and retain every
wall of the original checked Kan box. -/
theorem replay_kan_cap {next : SurfaceReading s} (path : Replay cap next) :
    ∃ rebuilt : KanPremises host ambient next box,
      Replay checked.result rebuilt.result := by
  let capForm := Derivation.pull ambient.expected.form (endpointSite c false)
  obtain ⟨moved, formation, offered, lifted⟩ := path.coerce host.conversions capForm checked.lower checked.capChecked
  let lower : SurfaceAt s capForm := ⟨checked.lower.member, moved, formation⟩
  let rebuilt : KanPremises host ambient next box :=
    ⟨lower, checked.walls, offered, checked.wallsChecked, checked.boundary, checked.offered, checked.fits⟩
  refine ⟨rebuilt, ?_⟩
  let walls := fun i => (checked.walls i).term.read.allowCuts
  exact symmetricConversion_underPremise lifted
    (fun proof => NativeJudgement.kan box.faces ambient.expected.form proof walls checked.fits)
    (fun edge => .kanCap box.faces ambient.expected.form walls checked.fits edge)

private theorem replacePremise_at {I : Type} [DecidableEq I] {P : I → Type u}
    (before : ∀ i, P i) (focus : I) (replacement : P focus) :
    replacePremise before focus replacement focus = replacement := by
  unfold replacePremise
  rw [dite_eq_left (Eq.refl focus)]

private theorem replacePremise_same {I : Type} [DecidableEq I] {P : I → Type u}
    (before : ∀ i, P i) (focus : I) :
    replacePremise before focus (before focus) = before := by
  funext i
  by_cases atFocus : i = focus
  · subst i
    exact replacePremise_at before focus (before focus)
  · simp only [replacePremise, dite_eq_right atFocus]

/-- The focused whole wall retains its face-restricted dimension
scope and its actual registered isomorphism. The ordered guards, all
other checked walls and the cap/wall witness are reused. -/
theorem replay_kan_wall (focus : Fin box.arity)
    {next : SurfaceReading (.dimension (.face s (box.faces focus).face))}
    (path : Replay (box.terms focus) next) :
    let nextBox : KanOperands s := ⟨box.arity, box.guards, replacePremise box.terms focus next⟩
    ∃ rebuilt : KanPremises host ambient cap nextBox,
      Replay checked.result rebuilt.result := by
  intro nextBox
  let wallForm (i : Fin box.arity) := Derivation.pull ambient.expected.form (box.faces i).includeInterval
  have oldQuery : (box.terms focus).coerce host.conversions (wallForm focus) = some (checked.walls focus) :=
    checked.wallsChecked focus
  obtain ⟨moved, formation, offered, lifted⟩ := path.coerce host.conversions (wallForm focus) (checked.walls focus) oldQuery
  let table := replacePremise (fun i => (checked.walls i).term) focus moved
  have wellFormed (i : Fin box.arity) : (table i).read.formation = wallForm i := by
    by_cases selected : i = focus
    · subst i
      simpa only [table, replacePremise_at] using formation
    · simpa only [table, replacePremise, dite_eq_right selected] using (checked.walls i).formation
  let walls (i : Fin box.arity) : box.Checked ambient.expected.form i :=
    ⟨(checked.walls i).member, table i, wellFormed i⟩
  have checkedWalls (i : Fin box.arity) :
      nextBox.checkAt host.conversions ambient.expected.form i = some (walls i) := by
    by_cases selected : i = focus
    · subst i
      simpa only [nextBox, KanOperands.checkAt, walls, table, replacePremise_at] using offered
    · have same : walls i = checked.walls i := by
        simp only [walls, table, replacePremise, dite_eq_right selected]
      rw [same]
      simpa only [nextBox, KanOperands.checkAt, replacePremise, dite_eq_right selected] using checked.wallsChecked i
  let rebuilt : KanPremises host ambient cap nextBox :=
    ⟨checked.lower, walls, checked.capChecked, checkedWalls, checked.boundary, checked.offered, checked.fits⟩
  let original := fun i => (checked.walls i).term.read.allowCuts
  let focusedTable (proof : NativeJudgement true (.dimension (.face s (box.faces focus).face)) (checked.walls focus).member) :=
    replacePremise original focus proof
  let frame (proof : NativeJudgement true (.dimension (.face s (box.faces focus).face)) (checked.walls focus).member) :=
    NativeJudgement.kan box.faces ambient.expected.form checked.lower.term.read.allowCuts (focusedTable proof) checked.fits
  have through := symmetricConversion_underPremise lifted frame (fun {first next} edge => by
    apply NativeJudgement.CompatibleStep.kanWall box.faces ambient.expected.form checked.lower.term.read.allowCuts checked.fits focus
    · change NativeJudgement.CompatibleStep _ (focusedTable first focus) (focusedTable next focus)
      rw [show focusedTable first focus = first from replacePremise_at original focus first,
        show focusedTable next focus = next from replacePremise_at original focus next]
      exact edge
    · intro i off
      simp only [focusedTable, replacePremise, dite_eq_right off])
  have before : focusedTable (checked.walls focus).term.read.allowCuts = original :=
    replacePremise_same original focus
  have after : focusedTable moved.read.allowCuts = fun i => (walls i).term.read.allowCuts := by
    funext i
    by_cases selected : i = focus
    · subst i
      simp only [focusedTable, replacePremise_at, walls, table]
    · simp only [focusedTable, replacePremise, dite_eq_right selected, original, walls, table]
  refine ⟨rebuilt, ?_⟩
  dsimp only [frame, SurfaceReading.ofDecorated] at through
  rw [before, after] at through
  exact through

end Kan

end Premises

section Written

open NativeCutProof (CompletedStep completed replacePremise)
open SimpleFunctions (ReductionJoin ReductionPath)

variable {decls : VariableDeclarations s} {writtenHost : Host}

/-- An actual checked written edge with a replay of its literal
compiler outputs. Further frames use the original checked context
constructors, rather than adding equations to the source calculus. -/
structure CheckedNativeReplay (writtenHost : Host) (first next : CutSource s decls)
    (system : ExactNativeComputations := writtenReplayComputations)
    (admission : RootRelation := checkedScriptComputations writtenHost) : Prop where
  admitted : ContextStep admission first next
  recheck : ∀ {read}, Derives writtenHost first read →
    ∃ result, Derives writtenHost next result ∧ CompiledReadingConversion read result system

namespace CheckedNativeReplay

theorem ofWrittenStep {first next : CutSource s decls} (move : ReplayedWrittenStep writtenHost first next) :
    CheckedNativeReplay writtenHost first next :=
  ⟨move.admitted, move.recheck_native⟩

section Compatible

variable {system : ExactNativeComputations} {admission : RootRelation}

local notation "Rechecks" => fun first next => CheckedNativeReplay writtenHost first next system admission

theorem glueBase {formed : DependentGlue.Formation c}
    (part : CutSource (.face s formed.input.face) (decls.faceExtension formed.input.face))
    {first next : CutSource s decls} (move : Rechecks first next) :
    Rechecks (.glue formed first part) (.glue formed next part) := by
  refine ⟨.glueBase formed part move.admitted, ?_⟩
  intro read accepted
  cases accepted with
  | glue baseAt partAt boundary =>
    obtain ⟨_, checked, native⟩ := move.recheck baseAt
    obtain ⟨rebuilt, independent⟩ := replay_glue_base boundary native
    exact ⟨rebuilt.result, .glue checked partAt rebuilt, independent⟩

theorem gluePart {formed : DependentGlue.Formation c} (base : CutSource s decls)
    {first next : CutSource (.face s formed.input.face) (decls.faceExtension formed.input.face)}
    (move : Rechecks first next) :
    Rechecks (.glue formed base first) (.glue formed base next) := by
  refine ⟨.gluePart formed base move.admitted, ?_⟩
  intro read accepted
  cases accepted with
  | glue baseAt partAt boundary =>
    obtain ⟨_, checked, native⟩ := move.recheck partAt
    obtain ⟨rebuilt, independent⟩ := replay_glue_part boundary native
    exact ⟨rebuilt.result, .glue baseAt checked rebuilt, independent⟩

theorem pathLower (family : Expr .formation n (s.dimensionCount + 1)) (upper : CutSource s decls)
    (body : CutSource s.dimension decls.dimensionExtension) {first next : CutSource s decls}
    (move : Rechecks first next) :
    Rechecks (.pathAt family first upper body) (.pathAt family next upper body) := by
  refine ⟨.pathLower family upper body move.admitted, ?_⟩
  intro read accepted
  cases accepted with
  | pathAt familyAt lowAt highAt lineAt boundary =>
    obtain ⟨_, checked, native⟩ := move.recheck lowAt
    obtain ⟨rebuilt, independent⟩ := replay_path_lower boundary native
    exact ⟨rebuilt.result, .pathAt familyAt checked highAt lineAt rebuilt, independent⟩

theorem pathUpper (family : Expr .formation n (s.dimensionCount + 1)) (lower : CutSource s decls)
    (body : CutSource s.dimension decls.dimensionExtension) {first next : CutSource s decls}
    (move : Rechecks first next) :
    Rechecks (.pathAt family lower first body) (.pathAt family lower next body) := by
  refine ⟨.pathUpper family lower body move.admitted, ?_⟩
  intro read accepted
  cases accepted with
  | pathAt familyAt lowAt highAt lineAt boundary =>
    obtain ⟨_, checked, native⟩ := move.recheck highAt
    obtain ⟨rebuilt, independent⟩ := replay_path_upper boundary native
    exact ⟨rebuilt.result, .pathAt familyAt lowAt checked lineAt rebuilt, independent⟩

theorem pathBody (family : Expr .formation n (s.dimensionCount + 1)) (lower upper : CutSource s decls)
    {first next : CutSource s.dimension decls.dimensionExtension}
    (move : Rechecks first next) :
    Rechecks (.pathAt family lower upper first) (.pathAt family lower upper next) := by
  refine ⟨.pathBody family lower upper move.admitted, ?_⟩
  intro read accepted
  cases accepted with
  | pathAt familyAt lowAt highAt lineAt boundary =>
    obtain ⟨_, checked, native⟩ := move.recheck lineAt
    obtain ⟨rebuilt, independent⟩ := replay_path_line boundary native
    exact ⟨rebuilt.result, .pathAt familyAt lowAt highAt checked rebuilt, independent⟩

theorem composeCap {arity : Nat} (family : Expr .formation n (s.dimensionCount + 1))
    (guards : Fin arity → WrittenFace s) (walls : ∀ i, WallSource (decls := decls) guards i)
    {first next : CutSource s decls} (move : Rechecks first next) :
    Rechecks (.compose family first guards walls) (.compose family next guards walls) := by
  refine ⟨.composeCap family guards walls move.admitted, ?_⟩
  intro read accepted
  cases accepted with
  | compose familyAt capAt wallsAt boundary =>
    obtain ⟨_, checked, native⟩ := move.recheck capAt
    obtain ⟨rebuilt, independent⟩ := replay_kan_cap boundary native
    exact ⟨rebuilt.result, .compose familyAt checked wallsAt rebuilt, independent⟩

theorem composeWall {arity : Nat} (family : Expr .formation n (s.dimensionCount + 1))
    (cap : CutSource s decls) (guards : Fin arity → WrittenFace s)
    {before after : ∀ i, WallSource (decls := decls) guards i} (focus : Fin arity)
    (move : Rechecks (before focus) (after focus))
    (unchanged : ∀ i, i ≠ focus → before i = after i) :
    Rechecks (.compose family cap guards before) (.compose family cap guards after) := by
  refine ⟨.composeWall family cap guards focus move.admitted unchanged, ?_⟩
  intro read accepted
  cases accepted with
  | compose familyAt capAt wallsAt boundary =>
    rename_i ambient lower sides
    obtain ⟨moved, checked, native⟩ := move.recheck (wallsAt focus)
    let terms := replacePremise sides focus moved
    have formed (i : Fin arity) : Derives writtenHost (after i) (terms i) := by
      by_cases selected : i = focus
      · subst i
        simpa only [terms, replacePremise_at] using checked
      · simpa only [terms, replacePremise, dite_eq_right selected, ← unchanged i selected] using wallsAt i
    obtain ⟨rebuilt, independent⟩ := replay_kan_wall boundary focus native
    exact ⟨rebuilt.result, .compose familyAt capAt formed rebuilt, independent⟩

theorem cut (ctx : Lexical.SubstitutionContext) {first next : CutSource ctx.source ctx.sourceDecls}
    (move : Rechecks first next) :
    Rechecks (.cut ctx first) (.cut ctx next) := by
  refine ⟨.cut ctx move.admitted, ?_⟩
  intro read accepted
  have literal := accepted.accepts
  change (eliminate writtenHost first).map (fun body => body.pull ctx.target ctx.geometry.map) = some read at literal
  obtain ⟨before, body, rfl⟩ := Option.map_eq_some_iff.mp literal
  obtain ⟨_, checked, native⟩ := move.recheck (eliminate_reflects writtenHost first before body)
  exact ⟨_, .cut checked, native.pull ctx.target ctx.geometry.code⟩

theorem lambda {domain : Small c} (head : Derivation c domain)
    {first next : CutSource (.term s domain) (decls.termExtension head)}
    (move : Rechecks first next) :
    Rechecks (.lambda head first) (.lambda head next) := by
  refine ⟨.lambda head move.admitted, ?_⟩
  intro read accepted
  cases accepted with
  | lambda body =>
    obtain ⟨_, checked, native⟩ := move.recheck body
    exact ⟨_, .lambda checked, native.lambda head⟩

theorem pathAbstract {first next : CutSource s.dimension decls.dimensionExtension}
    (move : Rechecks first next) :
    Rechecks (.pathAbstract first) (.pathAbstract next) := by
  refine ⟨.pathAbstract move.admitted, ?_⟩
  intro read accepted
  cases accepted with
  | pathAbstract body =>
    obtain ⟨_, checked, native⟩ := move.recheck body
    exact ⟨_, .pathAbstract checked, native.pathAbstract⟩

theorem ascribeBuilt (type : Expr .formation n s.dimensionCount) {first next : CutSource s decls}
    (move : Rechecks first next) :
    Rechecks (.ascribeBuilt type first) (.ascribeBuilt type next) := by
  refine ⟨.ascribeBuilt type move.admitted, ?_⟩
  intro read accepted
  cases accepted with
  | ascribeBuilt formed body selected =>
    obtain ⟨_, checked, native⟩ := move.recheck body
    obtain ⟨_, _, offered, converted⟩ := native.coerce _ _ _ selected
    exact ⟨_, .ascribeBuilt formed checked offered, converted⟩

theorem ascribeBuiltCode (code : Expr .code n s.dimensionCount) {first next : CutSource s decls}
    (move : Rechecks first next) :
    Rechecks (.ascribeBuiltCode code first) (.ascribeBuiltCode code next) := by
  refine ⟨.ascribeBuiltCode code move.admitted, ?_⟩
  intro read accepted
  cases accepted with
  | ascribeBuiltCode formed body selected =>
    obtain ⟨_, checked, native⟩ := move.recheck body
    obtain ⟨_, exact, offered, converted⟩ := native.coerce _ _ _ selected
    exact ⟨_, .ascribeBuiltCode formed checked offered, converted.decode exact⟩

theorem applyArg (fn : CutSource s decls) {first next : CutSource s decls}
    (move : Rechecks first next) :
    Rechecks (.apply fn first) (.apply fn next) := by
  refine ⟨.applyArg fn move.admitted, ?_⟩
  intro read accepted
  cases accepted with
  | apply fnAt seen argAt selected =>
    obtain ⟨_, checked, native⟩ := move.recheck argAt
    obtain ⟨_, _, offered, converted⟩ := native.coerce _ _ _ selected
    exact ⟨_, .apply fnAt seen checked offered, converted.applyArgument _⟩

theorem pairLeft {domain : Small c} {family : Small domain.family.total} (head : Derivation c domain)
    (tail : Derivation _ family) (right : CutSource s decls) {first next : CutSource s decls}
    (move : Rechecks first next) :
    Rechecks (.pair head tail first right) (.pair head tail next right) := by
  refine ⟨.pairLeft head tail right move.admitted, ?_⟩
  intro read accepted
  cases accepted with
  | pair leftAt chosen rightAt selected =>
    obtain ⟨_, checked, native⟩ := move.recheck leftAt
    obtain ⟨_, _, offered, converted⟩ := native.coerce _ _ _ chosen
    exact ⟨_, .pair checked offered rightAt selected, converted.pairLeft tail _⟩

theorem pairRight {domain : Small c} {family : Small domain.family.total} (head : Derivation c domain)
    (tail : Derivation _ family) (left : CutSource s decls) {first next : CutSource s decls}
    (move : Rechecks first next) :
    Rechecks (.pair head tail left first) (.pair head tail left next) := by
  refine ⟨.pairRight head tail left move.admitted, ?_⟩
  intro read accepted
  cases accepted with
  | pair leftAt chosen rightAt selected =>
    obtain ⟨_, checked, native⟩ := move.recheck rightAt
    obtain ⟨_, _, offered, converted⟩ := native.coerce _ _ _ selected
    exact ⟨_, .pair leftAt chosen checked offered, converted.pairRight tail _⟩

end Compatible

theorem completed_join {first next : CutSource s decls} (move : CheckedNativeReplay writtenHost first next)
    {read : SurfaceReading s} (accepted : Derives writtenHost first read) :
    ∃ result, Derives writtenHost next result ∧
      ReductionJoin CompletedStep (completed (ofReading read)) (completed (ofReading result)) ∧
      ∀ (left : ExactNativeTrace read first.explicitCuts) (right : ExactNativeTrace result next.explicitCuts),
        ReductionJoin CompletedStep (completed left.atProof) (completed right.atProof) := by
  obtain ⟨result, checked, native⟩ := move.recheck accepted
  exact ⟨result, checked, native.completed_join, native.completed_join_on_exactTraces⟩

end CheckedNativeReplay

/-- Finite conversion with the replayed checked edges in either
direction and the actual quotient recodings. -/
abbrev CheckedNativeZigzag (writtenHost : Host) (first next : CutSource s decls) : Prop :=
  ReductionPath (fun left right => (CheckedNativeReplay writtenHost left right ∨ CheckedNativeReplay writtenHost right left) ∨
    ScriptEquivalent left right) first next

theorem CheckedNativeZigzag.admitted {first next : CutSource s decls}
    (path : CheckedNativeZigzag writtenHost first next) :
    ScriptClassConversion (checkedScriptComputations writtenHost) (scriptClass first) (scriptClass next) := by
  apply path.lift scriptClass
  intro before after step
  rcases step with (forward | backward) | recoding
  · exact .single (.inl ⟨before, after, forward.admitted, rfl, rfl⟩)
  · exact .single (.inr ⟨after, before, backward.admitted, rfl, rfl⟩)
  · have same : scriptClass before = scriptClass after := Quotient.sound recoding
    rw [same]
    exact .refl _

theorem CheckedNativeZigzag.recheck {first next : CutSource s decls}
    (path : CheckedNativeZigzag writtenHost first next) {read : SurfaceReading s} (accepted : Derives writtenHost first read) :
    ∃ result, Derives writtenHost next result ∧ CompiledReadingConversion read result := by
  induction path generalizing read with
  | refl => exact ⟨_, accepted, .refl _⟩
  | @more first middle last step _ ih =>
    have actual : ∃ middleRead, Derives writtenHost middle middleRead ∧ CompiledReadingConversion read middleRead := by
      rcases step with (forward | backward) | recoding
      · exact forward.recheck accepted
      · obtain ⟨original, originalAt, _⟩ :=
          (backward.admitted.toEquality (checkedScriptComputations_sound writtenHost)).symm.transport accepted
        obtain ⟨final, finalAt, native⟩ := backward.recheck originalAt
        exact ⟨original, originalAt, sameReading finalAt accepted ▸ native.reverse⟩
      · exact ⟨_, recoding.recheck accepted, .refl _⟩
    obtain ⟨_, middleAt, converted⟩ := actual
    obtain ⟨_, done, tail⟩ := ih middleAt
    exact ⟨_, done, converted.trans tail⟩

/-- The actual written completion joins this finite zigzag, and
native completion joins the exact checked traces in the same fibre. -/
theorem CheckedNativeZigzag.completed_joins {first next : CutSource s decls}
    (path : CheckedNativeZigzag writtenHost first next) {read : SurfaceReading s} (accepted : Derives writtenHost first read) :
    ReductionJoin (WrittenCompletedStep writtenHost)
      (completeWritten writtenHost (scriptClass first)) (completeWritten writtenHost (scriptClass next)) ∧
    ∃ result, Derives writtenHost next result ∧
      ReductionJoin CompletedStep (completed (ofReading read)) (completed (ofReading result)) ∧
      ∀ (left : ExactNativeTrace read first.explicitCuts) (right : ExactNativeTrace result next.explicitCuts),
        ReductionJoin CompletedStep (completed left.atProof) (completed right.atProof) := by
  obtain ⟨result, rechecked, native⟩ := path.recheck accepted
  exact ⟨writtenCompleted_join_iff_writtenConversion.mpr path.admitted, result, rechecked,
    native.completed_join, native.completed_join_on_exactTraces⟩

end Written

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
