import CubicalLexicalDirectKanRootComparison
import CubicalLexicalDirectContextScriptRepresentatives

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open CutBoundary (FullWall KanPremises fullWallTarget upperWallCut)
open DependentPaths (endpointSite)
open Russell.UATransport (intervalProduct)
open SimpleFunctions (ReductionJoin ReductionPath)

variable {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}
variable {host : Host}

/-- Both sides take actual directed source steps; only the final
comparison is made modulo substitution scripts. -/
def ScriptJoin (rule : RootRelation) (first next : CutSource scope decls) : Prop :=
  ∃ left right, ContextSteps rule first left ∧ ContextSteps rule next right ∧ ScriptEquivalent left right

theorem ScriptJoin.ofJoin {rule : RootRelation} {first next : CutSource scope decls}
    (joined : ReductionJoin (ContextStep rule) first next) : ScriptJoin rule first next := by
  obtain ⟨common, firstPath, nextPath⟩ := joined
  exact ⟨common, common, firstPath, nextPath, ScriptEquivalent.refl common⟩

/-- One quotient step is backed by a directed source step between
actual representatives. -/
def QuotientScriptStep (rule : RootRelation) (first next : ScriptClass scope decls) : Prop :=
  ∃ left right : CutSource scope decls, ContextStep rule left right ∧
    scriptClass left = first ∧ scriptClass right = next

theorem ScriptJoin.quotient {rule : RootRelation} {first next : CutSource scope decls}
    (joined : ScriptJoin rule first next) :
    ReductionJoin (QuotientScriptStep rule) (scriptClass first) (scriptClass next) := by
  obtain ⟨left, right, leftPath, rightPath, scripts⟩ := joined
  have firstRun : ReductionPath (QuotientScriptStep rule) (scriptClass first) (scriptClass left) :=
    leftPath.lift scriptClass (fun step => ReductionPath.single ⟨_, _, step, rfl, rfl⟩)
  have nextRun : ReductionPath (QuotientScriptStep rule) (scriptClass next) (scriptClass right) :=
    rightPath.lift scriptClass (fun step => ReductionPath.single ⟨_, _, step, rfl, rfl⟩)
  have same : scriptClass left = scriptClass right := Quotient.sound (s := scriptSetoid scope decls) scripts
  exact ⟨scriptClass left, firstRun, same.symm ▸ nextRun⟩

theorem QuotientScriptStep.reading_eq {rule : RootRelation} (sound : RootSound rule host)
    {first next : ScriptClass scope decls} (move : QuotientScriptStep rule first next) (receiver : Conversions) :
    (compileScriptClass host first).bind (ParameterSurface.infer receiver) =
      (compileScriptClass host next).bind (ParameterSurface.infer receiver) := by
  obtain ⟨before, after, checked, rfl, rfl⟩ := move
  change (compile host before).bind (ParameterSurface.infer receiver) =
    (compile host after).bind (ParameterSurface.infer receiver)
  rw [observe_compiled, observe_compiled]
  exact (checked.toEquality sound).observe_eq

section Reflection

variable {rule : RootRelation} (roots : RootScriptReplay rule)
include roots

theorem QuotientScriptStep.atRepresentative (first : CutSource scope decls) (next : ScriptClass scope decls) :
    QuotientScriptStep rule (scriptClass first) next ↔
      ∃ found, ContextStep rule first found ∧ scriptClass found = next := by
  constructor
  · rintro ⟨before, after, move, starts, ends⟩
    have same := Quotient.exact (s := scriptSetoid scope decls) starts
    obtain ⟨found, actual, equivalent⟩ := move.replayScriptRepresentative roots same
    have final : scriptClass after = scriptClass found := Quotient.sound (s := scriptSetoid scope decls) equivalent
    exact ⟨found, actual, final.symm.trans ends⟩
  · rintro ⟨found, actual, ends⟩
    exact ⟨first, found, actual, rfl, ends⟩

theorem QuotientScriptStep.pathAtRepresentative {first next : ScriptClass scope decls}
    (path : ReductionPath (QuotientScriptStep rule) first next) {written : CutSource scope decls}
    (starts : scriptClass written = first) :
    ∃ found, ContextSteps rule written found ∧ scriptClass found = next := by
  induction path generalizing written with
  | refl => exact ⟨written, .refl _, starts⟩
  | more edge _ ih =>
    obtain ⟨middle, moved, middleClass⟩ :=
      (QuotientScriptStep.atRepresentative roots written _).mp (starts.symm ▸ edge)
    obtain ⟨found, actual, ends⟩ := ih middleClass
    exact ⟨found, .more moved actual, ends⟩

theorem ScriptJoin.iff_quotientJoin (first next : CutSource scope decls) :
    ScriptJoin rule first next ↔
      ReductionJoin (QuotientScriptStep rule) (scriptClass first) (scriptClass next) := by
  constructor
  · exact ScriptJoin.quotient
  · rintro ⟨common, fromFirst, fromNext⟩
    obtain ⟨left, leftPath, leftClass⟩ := QuotientScriptStep.pathAtRepresentative roots fromFirst rfl
    obtain ⟨right, rightPath, rightClass⟩ := QuotientScriptStep.pathAtRepresentative roots fromNext rfl
    exact ⟨left, right, leftPath, rightPath, Quotient.exact (s := scriptSetoid scope decls) (leftClass.trans rightClass.symm)⟩

end Reflection

section ScriptStutter

variable {base extended : RootRelation}

/-- Replacing each root by a retained move or a script equation gives
the same alternatives at every compatible position. -/
theorem ContextStep.compareOrScript
    (compare : ∀ {localContext : Presheaf.{0}} {localCount : Nat} {localScope : Telescope localContext localCount}
      {localDecls : VariableDeclarations localScope} {before after : CutSource localScope localDecls},
      extended.moves before after → base.moves before after ∨ ScriptEquivalent before after)
    {first next : CutSource scope decls} (move : ContextStep extended first next) :
    ContextStep base first next ∨ ScriptEquivalent first next := by
  induction move with
  | root edge => exact (compare edge).imp ContextStep.root id
  | ascribeBuilt code _ ih => exact ih.imp (ContextStep.ascribeBuilt code) (ScriptEquivalent.ascribeBuilt code)
  | ascribeBuiltCode code _ ih => exact ih.imp (ContextStep.ascribeBuiltCode code) (ScriptEquivalent.ascribeBuiltCode code)
  | cut ctx _ ih => exact ih.imp (ContextStep.cut ctx) (ScriptEquivalent.fixedCut ctx)
  | lambda head _ ih => exact ih.imp (ContextStep.lambda head) (ScriptEquivalent.lambda head)
  | applyFn arg _ ih => exact ih.imp (ContextStep.applyFn arg) (fun scripts => .apply scripts (.refl arg))
  | applyArg fn _ ih => exact ih.imp (ContextStep.applyArg fn) (fun scripts => .apply (.refl fn) scripts)
  | pairLeft head tail rhs _ ih =>
    exact ih.imp (ContextStep.pairLeft head tail rhs) (fun scripts => .pair head tail scripts (.refl rhs))
  | pairRight head tail lhs _ ih =>
    exact ih.imp (ContextStep.pairRight head tail lhs) (fun scripts => .pair head tail (.refl lhs) scripts)
  | first _ ih => exact ih.imp ContextStep.first ScriptEquivalent.first
  | second _ ih => exact ih.imp ContextStep.second ScriptEquivalent.second
  | pathAbstract _ ih => exact ih.imp ContextStep.pathAbstract ScriptEquivalent.pathAbstract
  | pathLower family upper body _ ih =>
    exact ih.imp (ContextStep.pathLower family upper body) (fun scripts => .pathAt family scripts (.refl upper) (.refl body))
  | pathUpper family lower body _ ih =>
    exact ih.imp (ContextStep.pathUpper family lower body) (fun scripts => .pathAt family (.refl lower) scripts (.refl body))
  | pathBody family lower upper _ ih =>
    exact ih.imp (ContextStep.pathBody family lower upper) (fun scripts => .pathAt family (.refl lower) (.refl upper) scripts)
  | pathApply position _ ih => exact ih.imp (ContextStep.pathApply position) (ScriptEquivalent.pathApply position)
  | glueBase formed part _ ih => exact ih.imp (ContextStep.glueBase formed part) (fun scripts => .glue formed scripts (.refl part))
  | gluePart formed main _ ih => exact ih.imp (ContextStep.gluePart formed main) (fun scripts => .glue formed (.refl main) scripts)
  | unglue _ ih => exact ih.imp ContextStep.unglue ScriptEquivalent.unglue
  | composeCap family guards walls _ ih =>
    exact ih.imp (ContextStep.composeCap family guards walls) (fun scripts => .compose family guards scripts (fun _ => .refl _))
  | composeWall family cap guards index _ untouched ih =>
    refine ih.imp (fun step => .composeWall family cap guards index step untouched) (fun scripts => .compose family guards (.refl cap) ?_)
    intro row
    by_cases picked : row = index
    · subst row
      exact scripts
    · rw [untouched row picked]
      exact .refl _

/-- Adding certified root-level script changes contributes only
equality steps in the quotient, even inside a dependent Kan row. -/
theorem QuotientScriptStep.mapPathDroppingScripts
    (compare : ∀ {localContext : Presheaf.{0}} {localCount : Nat} {localScope : Telescope localContext localCount}
      {localDecls : VariableDeclarations localScope} {before after : CutSource localScope localDecls},
      extended.moves before after → base.moves before after ∨ ScriptEquivalent before after)
    {first next : ScriptClass scope decls} (path : ReductionPath (QuotientScriptStep extended) first next) :
    ReductionPath (QuotientScriptStep base) first next := by
  apply path.lift id
  rintro _ _ ⟨left, right, move, rfl, rfl⟩
  rcases ContextStep.compareOrScript compare move with sameStep | stutter
  · exact .single ⟨left, right, sameStep, rfl, rfl⟩
  · have eq : scriptClass left = scriptClass right := Quotient.sound (s := scriptSetoid scope decls) stutter
    exact eq ▸ .refl (scriptClass left)

theorem QuotientScriptStep.deleteScriptStutters
    (keep : ∀ {localContext : Presheaf.{0}} {localCount : Nat} {localScope : Telescope localContext localCount}
      {localDecls : VariableDeclarations localScope} {before after : CutSource localScope localDecls},
      base.moves before after → extended.moves before after)
    (compare : ∀ {localContext : Presheaf.{0}} {localCount : Nat} {localScope : Telescope localContext localCount}
      {localDecls : VariableDeclarations localScope} {before after : CutSource localScope localDecls},
      extended.moves before after → base.moves before after ∨ ScriptEquivalent before after)
    (first next : ScriptClass scope decls) :
    ReductionPath (QuotientScriptStep extended) first next ↔
      ReductionPath (QuotientScriptStep base) first next := by
  constructor
  · exact QuotientScriptStep.mapPathDroppingScripts compare
  · intro path
    apply path.lift id
    rintro _ _ ⟨left, right, move, rfl, rfl⟩
    exact .single ⟨left, right, ContextStep.weakenRoots keep move, rfl, rfl⟩

theorem QuotientScriptStep.withCanonicalBetaScripts_iff (base : RootRelation) (host : Host)
    (first next : ScriptClass scope decls) :
    ReductionPath (QuotientScriptStep (withCanonicalBetaScripts base host)) first next ↔
      ReductionPath (QuotientScriptStep base) first next :=
  QuotientScriptStep.deleteScriptStutters (base := base) (extended := withCanonicalBetaScripts base host)
    (fun move => Or.inl move) (fun edge => edge.imp id CanonicalBetaScriptRoot.scriptEquivalent) first next

end ScriptStutter

local notation "canonical" => canonicalWithEmptyEquations host

/-- Choose one common checked annotation when the two operands have
the same script class. Each needed change is an actual alias step. -/
theorem checkedAscriptions_scriptJoin {rule : RootRelation}
    (includeAlias : ∀ {before after : CutSource scope decls},
      AscriptionAliasRoot host writtenFormationRank before after → rule.moves before after)
    {leftCode rightCode : Expr .formation count scope.dimensionCount} {goal : ExpectedType context}
    {leftMetadata rightMetadata : Option (ExpectedType.StandardPathHead goal)}
    (leftAt : Forms host scope decls leftCode ⟨goal, leftMetadata⟩)
    (rightAt : Forms host scope decls rightCode ⟨goal, rightMetadata⟩)
    {body recoded : CutSource scope decls} {read : SurfaceReading scope} {selected : SurfaceAt scope goal.form}
    (checked : Derives host body read) (chosen : read.coerce host.lexical.conversions goal.form = some selected)
    (same : ScriptEquivalent body recoded) :
    ScriptJoin rule (.ascribeBuilt leftCode body) (.ascribeBuilt rightCode recoded) := by
  rcases Nat.lt_trichotomy (writtenFormationRank leftCode) (writtenFormationRank rightCode) with smaller | equal | greater
  · have replace : AscriptionAliasRoot host writtenFormationRank (.ascribeBuilt rightCode recoded)
        (.ascribeBuilt leftCode recoded) :=
      .changeType rightAt leftAt (same.recheck checked) chosen smaller
    exact ⟨_, _, .refl _, .single (.root (includeAlias replace)), .ascribeBuilt leftCode same⟩
  · cases writtenFormationRank_inj equal
    exact ⟨_, _, .refl _, .refl _, .ascribeBuilt leftCode same⟩
  · have replace : AscriptionAliasRoot host writtenFormationRank (.ascribeBuilt leftCode body)
        (.ascribeBuilt rightCode body) :=
      .changeType leftAt rightAt checked chosen greater
    exact ⟨_, _, .single (.root (includeAlias replace)), .refl _, .ascribeBuilt rightCode same⟩

/-- A directed wall join modulo scripts lifts to a directed join
modulo scripts at the upper Kan result. The last change of spelling
of an upper annotation is itself a checked source reduction. -/
theorem fullWallTargets_scriptJoin_of_lines_using {rule : RootRelation}
    (sound : RootSound rule host)
    (includeAlias : ∀ {before after : CutSource scope decls},
      AscriptionAliasRoot host writtenFormationRank before after → rule.moves before after)
    {leftFace rightFace : WrittenFace scope} (fullLeft : FullWall leftFace) (fullRight : FullWall rightFace)
    {leftWall : CutSource (.dimension (.face scope leftFace.interpret.face))
      (decls.faceExtension leftFace.interpret.face).dimensionExtension}
    {rightWall : CutSource (.dimension (.face scope rightFace.interpret.face))
      (decls.faceExtension rightFace.interpret.face).dimensionExtension}
    {leftCode rightCode : Expr .formation count (scope.dimensionCount + 1)}
    {leftUpper rightUpper : Expr .formation count scope.dimensionCount}
    {goal : ExpectedType context} {leftPath rightPath : Option (ExpectedType.StandardPathHead goal)}
    (leftAt : Forms host scope decls leftUpper ⟨goal, leftPath⟩)
    (rightAt : Forms host scope decls rightUpper ⟨goal, rightPath⟩)
    {read : SurfaceReading scope}
    (accepted : Derives host (fullWallTarget leftFace fullLeft leftWall leftCode leftUpper) read)
    (wallJoin : ∀ face : rightFace = leftFace, ScriptJoin rule
      (.ascribeBuilt leftCode leftWall)
      (face ▸ (.ascribeBuilt rightCode rightWall : CutSource (.dimension (.face scope rightFace.interpret.face))
        (decls.faceExtension rightFace.interpret.face).dimensionExtension))) :
    ScriptJoin rule (fullWallTarget leftFace fullLeft leftWall leftCode leftUpper)
      (fullWallTarget rightFace fullRight rightWall rightCode rightUpper) := by
  have sameFace := fullWall_guards_eq fullLeft fullRight
  subst rightFace
  obtain ⟨wall, recoded, toWallLeft, toWallRight, wallScripts⟩ := wallJoin rfl
  let cut := upperWallCut decls leftFace fullLeft
  have firstMove : ContextSteps rule
      (fullWallTarget leftFace fullLeft leftWall leftCode leftUpper) (.ascribeBuilt leftUpper (.cut cut wall)) :=
    toWallLeft.lift (fun term => CutSource.ascribeBuilt leftUpper (.cut cut term))
      (fun move => .single (.ascribeBuilt leftUpper (.cut cut move)))
  have nextMove : ContextSteps rule
      (fullWallTarget leftFace fullRight rightWall rightCode rightUpper) (.ascribeBuilt rightUpper (.cut cut recoded)) :=
    toWallRight.lift (fun term => CutSource.ascribeBuilt rightUpper (.cut cut term))
      (fun move => .single (.ascribeBuilt rightUpper (.cut cut move)))
  obtain ⟨_, moved, _⟩ := (firstMove.toEquality sound).transport accepted
  obtain ⟨_, _, operand, chosen⟩ := Derives.ascribed_operand leftAt moved
  obtain ⟨first, next, leftMoves, rightMoves, same⟩ :=
    checkedAscriptions_scriptJoin includeAlias leftAt rightAt operand chosen (wallScripts.fixedCut cut)
  exact ⟨first, next, firstMove.trans leftMoves, nextMove.trans rightMoves, same⟩

theorem fullWallTargets_scriptJoin_of_lines
    {leftFace rightFace : WrittenFace scope} (fullLeft : FullWall leftFace) (fullRight : FullWall rightFace)
    {leftWall : CutSource (.dimension (.face scope leftFace.interpret.face))
      (decls.faceExtension leftFace.interpret.face).dimensionExtension}
    {rightWall : CutSource (.dimension (.face scope rightFace.interpret.face))
      (decls.faceExtension rightFace.interpret.face).dimensionExtension}
    {leftCode rightCode : Expr .formation count (scope.dimensionCount + 1)}
    {leftUpper rightUpper : Expr .formation count scope.dimensionCount}
    {goal : ExpectedType context} {leftPath rightPath : Option (ExpectedType.StandardPathHead goal)}
    (leftAt : Forms host scope decls leftUpper ⟨goal, leftPath⟩)
    (rightAt : Forms host scope decls rightUpper ⟨goal, rightPath⟩)
    {read : SurfaceReading scope}
    (accepted : Derives host (fullWallTarget leftFace fullLeft leftWall leftCode leftUpper) read)
    (wallJoin : ∀ face : rightFace = leftFace, ScriptJoin canonical
      (.ascribeBuilt leftCode leftWall)
      (face ▸ (.ascribeBuilt rightCode rightWall : CutSource (.dimension (.face scope rightFace.interpret.face))
        (decls.faceExtension rightFace.interpret.face).dimensionExtension))) :
    ScriptJoin canonical (fullWallTarget leftFace fullLeft leftWall leftCode leftUpper)
      (fullWallTarget rightFace fullRight rightWall rightCode rightUpper) :=
  fullWallTargets_scriptJoin_of_lines_using (canonicalWithEmptyEquations_sound host)
    (fun move => .inl (.inl (.inr move))) fullLeft fullRight leftAt rightAt accepted wallJoin

private theorem wall_ascription_script_join {line : Lexical.TypeReading (intervalProduct context)}
    {leftFace rightFace : WrittenFace scope}
    {leftWall : CutSource (.dimension (.face scope leftFace.interpret.face))
      (decls.faceExtension leftFace.interpret.face).dimensionExtension}
    {rightWall : CutSource (.dimension (.face scope rightFace.interpret.face))
      (decls.faceExtension rightFace.interpret.face).dimensionExtension}
    {leftCode rightCode : Expr .formation count (scope.dimensionCount + 1)}
    {leftMetadata : Option (ExpectedType.StandardPathHead
      ⟨_, .pull line.expected.form leftFace.interpret.includeInterval⟩)}
    {rightMetadata : Option (ExpectedType.StandardPathHead
      ⟨_, .pull line.expected.form rightFace.interpret.includeInterval⟩)}
    (leftAt : Forms host (.dimension (.face scope leftFace.interpret.face))
      (decls.faceExtension leftFace.interpret.face).dimensionExtension leftCode
      ⟨⟨_, .pull line.expected.form leftFace.interpret.includeInterval⟩, leftMetadata⟩)
    (rightAt : Forms host (.dimension (.face scope rightFace.interpret.face))
      (decls.faceExtension rightFace.interpret.face).dimensionExtension rightCode
      ⟨⟨_, .pull line.expected.form rightFace.interpret.includeInterval⟩, rightMetadata⟩)
    {read : SurfaceReading (.dimension (.face scope leftFace.interpret.face))}
    {selected : SurfaceAt (.dimension (.face scope leftFace.interpret.face))
      (.pull line.expected.form leftFace.interpret.includeInterval)}
    (checked : Derives host leftWall read)
    (chosen : read.coerce host.lexical.conversions
      (.pull line.expected.form leftFace.interpret.includeInterval) = some selected)
    (face : rightFace = leftFace) (same : ScriptEquivalent leftWall (face ▸ rightWall)) :
    ScriptJoin canonical (.ascribeBuilt leftCode leftWall)
      (face ▸ (.ascribeBuilt rightCode rightWall : CutSource (.dimension (.face scope rightFace.interpret.face))
        (decls.faceExtension rightFace.interpret.face).dimensionExtension)) := by
  subst rightFace
  exact checkedAscriptions_scriptJoin (rule := canonicalWithEmptyEquations host)
    (fun move => .inl (.inl (.inr move))) leftAt rightAt checked chosen same

section Kan

variable {arity : Nat} {family : Expr .formation count (scope.dimensionCount + 1)}
variable {cap : CutSource scope decls} {guards : Fin arity → WrittenFace scope}
variable {walls : ∀ i, WallSource (decls := decls) guards i}

private def formedSyntax {kind : Kind} {written : Expr kind count scope.dimensionCount}
    {reading : kind.Result context} (_ : Forms host scope decls written reading) : Expr kind count scope.dimensionCount :=
  written

/-- A remaining pair of Kan principal choices at distinct script
classes. Its checked line sections agree, and a join of the ascribed
walls in their common face would suffice. -/
def DistinctFullWallScriptPeak (host : Host) (family : Expr .formation count (scope.dimensionCount + 1))
    (cap : CutSource scope decls) (guards : Fin arity → WrittenFace scope)
    (walls : ∀ i, WallSource (decls := decls) guards i) (left right : CutSource scope decls) : Prop :=
  ∃ (i j : Fin arity) (fullI : FullWall (guards i)) (fullJ : FullWall (guards j))
    (line : Lexical.TypeReading (intervalProduct context)) (capRead : SurfaceReading scope)
    (sides : ∀ n, SurfaceReading (.dimension (.face scope (guards n).interpret.face)))
    (condition : KanPremises host.lexical line capRead ⟨arity, guards, sides⟩)
    (leftCode rightCode : Expr .formation count (scope.dimensionCount + 1))
    (leftUpper rightUpper : Expr .formation count scope.dimensionCount),
    i ≠ j ∧
    (¬ ScriptEquivalent (walls i) ((fullWall_guards_eq fullJ fullI) ▸ walls j)) ∧
    Forms host scope.dimension decls.dimensionExtension family line ∧ Derives host cap capRead ∧
    (∀ n, Derives host (walls n) (sides n)) ∧
    HEq (condition.walls i).member (condition.walls j).member ∧
    left = fullWallTarget (guards i) fullI (walls i) leftCode leftUpper ∧
    right = fullWallTarget (guards j) fullJ (walls j) rightCode rightUpper ∧
    ((∀ face : guards j = guards i, ScriptJoin (canonicalWithEmptyEquations host)
      (.ascribeBuilt leftCode (walls i))
      (face ▸ (.ascribeBuilt rightCode (walls j) : WallSource (decls := decls) guards j))) →
      ScriptJoin (canonicalWithEmptyEquations host) left right)

theorem kanFull_principal_scriptJoin_or_distinct
    {left right : CutSource scope decls}
    (first : PrincipalRoot host (.compose family cap guards walls) left)
    (next : PrincipalRoot host (.compose family cap guards walls) right) :
    ScriptJoin canonical left right ∨ DistinctFullWallScriptPeak host family cap guards walls left right := by
  classical
  cases first with
  | kanFull firstFamily capAt wallsAt condition i fullI wallI upperI offeredI =>
    cases next with
    | kanFull nextFamily _ _ _ j fullJ wallJ upperJ _ =>
      have sameLine := Option.some.inj (firstFamily.accepts.symm.trans nextFamily.accepts)
      cases sameLine
      obtain ⟨accepted⟩ := (PrincipalRoot.kanFull firstFamily capAt wallsAt condition i fullI wallI upperI offeredI).exact
      have lifts := fullWallTargets_scriptJoin_of_lines (rightWall := walls j) (rightCode := formedSyntax wallJ)
        fullI fullJ upperI upperJ accepted.targetAt
      by_cases same : ScriptEquivalent (walls i) ((fullWall_guards_eq fullJ fullI) ▸ walls j)
      · refine .inl (lifts ?_)
        intro face
        exact wall_ascription_script_join wallI wallJ (wallsAt i) (condition.wallsChecked i) face same
      · have indices : i ≠ j := by
          intro equal
          subst j
          exact same (ScriptEquivalent.refl (walls i))
        exact .inr ⟨i, j, fullI, fullJ, _, _, _, condition, _, _, _, _, indices, same,
          firstFamily, capAt, wallsAt, fullWall_sections_heq condition i j fullI fullJ, rfl, rfl, lifts⟩

/-- Agreement of all full walls up to scripts suffices for a join
in the script quotient, even if the selected annotations differ. -/
theorem kanFull_principal_scriptJoin
    (agreement : ∀ i j, (fullI : FullWall (guards i)) → (fullJ : FullWall (guards j)) →
      ScriptEquivalent (walls i) ((fullWall_guards_eq fullJ fullI) ▸ walls j))
    {left right : CutSource scope decls}
    (first : PrincipalRoot host (.compose family cap guards walls) left)
    (next : PrincipalRoot host (.compose family cap guards walls) right) :
    ScriptJoin canonical left right := by
  rcases kanFull_principal_scriptJoin_or_distinct first next with joined | pending
  · exact joined
  · obtain ⟨i, j, fullI, fullJ, _, _, _, _, _, _, _, _, _, different, _⟩ := pending
    exact (different (agreement i j fullI fullJ)).elim

end Kan

def DistinctKanScriptPeak (host : Host) (source left right : CutSource scope decls) : Prop :=
  match source with
  | .compose family cap guards walls => DistinctFullWallScriptPeak host family cap guards walls left right
  | _ => False

/-- The residual principal root pairs after script comparison must
choose two different full Kan walls in different script classes. -/
theorem PrincipalRoot.join_mod_scripts_or_distinctKan {source left right : CutSource scope decls}
    (first : PrincipalRoot host source left) (next : PrincipalRoot host source right) :
    ScriptJoin canonical left right ∨ DistinctKanScriptPeak host source left right := by
  rcases first.join_or_distinctKan next with joined | pending
  · exact .inl (ScriptJoin.ofJoin joined)
  cases source with
  | compose family cap guards walls => exact kanFull_principal_scriptJoin_or_distinct first next
  | _ => simp [DistinctKanPeak] at pending

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
