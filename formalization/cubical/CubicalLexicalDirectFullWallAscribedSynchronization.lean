import CubicalLexicalDirectFullWallNameSynchronization
import CubicalLexicalDirectGuardQuotientSelection
import CubicalLexicalDirectCanonicalAscriptionAliases

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open CutBoundary (FullWall upperWallCut)
open DependentPaths (endpointSite)
open SimpleFunctions (ReductionJoin ReductionPath)

variable {context : Presheaf.{0}} {scope : Telescope context n} {decls : VariableDeclarations scope}
variable {host : Host} {rule : RootRelation}

/-- Two checked ascriptions at one exact formation can choose the same
written type while leaving each actual operand in place. The operands
may be arbitrary terms and may use different substitution scripts. -/
theorem checkedAscriptions_choose_scriptWall
    {goal : ExpectedType context} {leftMeta rightMeta : Option (ExpectedType.StandardPathHead goal)}
    {leftType rightType : Expr .formation n scope.dimensionCount} {leftBody rightBody : CutSource scope decls}
    {leftRead rightRead : SurfaceReading scope} {leftSelected rightSelected : SurfaceAt scope goal.form}
    (aliases : IncludesWrittenAscriptionAliases rule host)
    (leftAt : Forms host scope decls leftType ⟨goal, leftMeta⟩)
    (rightAt : Forms host scope decls rightType ⟨goal, rightMeta⟩)
    (leftAccepted : Derives host leftBody leftRead) (rightAccepted : Derives host rightBody rightRead)
    (leftQuery : leftRead.coerce host.lexical.conversions goal.form = some leftSelected)
    (rightQuery : rightRead.coerce host.lexical.conversions goal.form = some rightSelected)
    (scripts : ScriptEquivalent leftBody rightBody) :
    ScriptJoin rule (.ascribeBuilt leftType leftBody) (.ascribeBuilt rightType rightBody) := by
  rcases Nat.lt_trichotomy (writtenFormationRank leftType) (writtenFormationRank rightType) with left | same | right
  · have retype := aliases (.changeType rightAt leftAt rightAccepted rightQuery left)
    exact ⟨_, _, .refl _, .single (.root retype), .ascribeBuilt leftType scripts⟩
  · cases writtenFormationRank_inj same
    exact ⟨_, _, .refl _, .refl _, .ascribeBuilt leftType scripts⟩
  · have retype := aliases (.changeType leftAt rightAt leftAccepted leftQuery right)
    exact ⟨_, _, .single (.root retype), .refl _, .ascribeBuilt rightType scripts⟩

/-- Exact checked readings identify the common goal before the written
ascription alias is replayed. -/
theorem checkedAscriptions_same_read_scriptJoin
    {leftType rightType : Expr .formation n scope.dimensionCount} {leftBody rightBody : CutSource scope decls}
    {leftRead rightRead : SurfaceReading scope}
    (aliases : IncludesWrittenAscriptionAliases rule host)
    (leftAt : Derives host (.ascribeBuilt leftType leftBody) leftRead)
    (rightAt : Derives host (.ascribeBuilt rightType rightBody) rightRead)
    (same : leftRead.inferredMember = rightRead.inferredMember) (scripts : ScriptEquivalent leftBody rightBody) :
    ScriptJoin rule (.ascribeBuilt leftType leftBody) (.ascribeBuilt rightType rightBody) := by
  cases leftAt with
  | ascribeBuilt leftForm leftAccepted leftQuery =>
    rename_i firstExpectation leftRaw leftSelected
    cases rightAt with
    | ascribeBuilt rightForm rightAccepted rightQuery =>
      rename_i secondExpectation rightRaw rightSelected
      cases firstExpectation with
      | mk firstGoal firstMeta =>
        cases secondExpectation with
        | mk nextGoal nextMeta =>
          have compared := (leftSelected.literalReading).symm.trans
            ((SurfaceReading.ofDecorated_inferredMember _ ▸ same).trans rightSelected.literalReading)
          have goalEq : firstGoal = nextGoal := congrArg inferredExpected compared
          subst nextGoal
          exact checkedAscriptions_choose_scriptWall aliases leftForm rightForm leftAccepted rightAccepted
            leftQuery rightQuery scripts

private structure VisibleBuiltAscription (term : CutSource scope decls) where
  code : Expr .formation n scope.dimensionCount
  operand : CutSource scope decls
  exposes : term = .ascribeBuilt code operand

private def readBuiltAscription : (term : CutSource scope decls) → Option (VisibleBuiltAscription term)
  | .ascribeBuilt code operand => some ⟨code, operand, rfl⟩
  | _ => none

private theorem readBuiltAscription_exact {term body : CutSource scope decls}
    {code : Expr .formation n scope.dimensionCount} (known : term = .ascribeBuilt code body) :
    readBuiltAscription term = some ⟨code, body, known⟩ := by
  subst term
  rfl

section Walls

variable {arity : Nat} {family : Expr .formation n (scope.dimensionCount + 1)} {cap : CutSource scope decls}
variable {guards : Fin arity → WrittenFace scope} {walls : ∀ i, WallSource (decls := decls) guards i}
variable {head : CheckedKanHead host family cap guards walls}

private abbrev WallTerm (decls : VariableDeclarations scope) (guard : WrittenFace scope) :=
  CutSource (.dimension (.face scope guard.interpret.face)) (decls.faceExtension guard.interpret.face).dimensionExtension

private theorem moveWallDerives {left right : WrittenFace scope} (face : right = left)
    {value : WallTerm decls right} {read : SurfaceReading (.dimension (.face scope right.interpret.face))}
    (checked : Derives host value read) : Derives host (face ▸ value) (face ▸ read) := by
  subst right
  exact checked

private theorem moveWallPath {left right : WrittenFace scope} (face : right = left)
    {first next : WallTerm decls right} (path : ContextSteps rule first next) :
    ContextSteps rule (face ▸ first : WallTerm decls left) (face ▸ next) := by
  subst right
  exact path

private theorem moveWallAscription {left right : WrittenFace scope} (face : right = left)
    (code : Expr .formation n (scope.dimensionCount + 1)) (body : WallTerm decls right) :
    (face ▸ (.ascribeBuilt code body : WallTerm decls right) : WallTerm decls left) =
      .ascribeBuilt code (face ▸ body) := by
  subst right
  rfl

/-- Paths from the actual raw walls to independently checked type
ascriptions. Only their bodies have to agree modulo substitution
scripts. Whole wall readings are compared in the actual common face. -/
structure FullWallAscribedWitnesses (rule : RootRelation) (head : CheckedKanHead host family cap guards walls)
    {first next : Fin arity} (firstFull : FullWall (guards first)) (nextFull : FullWall (guards next)) where
  firstCode : Expr .formation n (scope.dimensionCount + 1)
  nextCode : Expr .formation n (scope.dimensionCount + 1)
  firstBody : WallSource (decls := decls) guards first
  nextBody : WallSource (decls := decls) guards next
  firstPath : ContextSteps rule (walls first) (.ascribeBuilt firstCode firstBody)
  nextPath : ContextSteps rule (walls next) (.ascribeBuilt nextCode nextBody)
  sameFormation : literalReadingType (head.sides first) =
    literalReadingType ((fullWall_guards_eq nextFull firstFull) ▸ head.sides next)
  sameBody : ScriptEquivalent firstBody ((fullWall_guards_eq nextFull firstFull) ▸ nextBody)

/-- Literal boundary compatibility and the exact shared raw formation
recover the same reading even if independently scheduled wall bodies
are open terms that never reduce to names. -/
theorem FullWallAscribedWitnesses.join {first next : Fin arity} {firstFull : FullWall (guards first)}
    {nextFull : FullWall (guards next)} (operands : FullWallAscribedWitnesses rule head firstFull nextFull)
    (sound : RootSound rule host) (aliases : IncludesWrittenAscriptionAliases rule host) :
    ScriptJoin rule (walls first) ((fullWall_guards_eq nextFull firstFull) ▸ walls next) := by
  let face := fullWall_guards_eq nextFull firstFull
  have nextPath := moveWallPath face operands.nextPath
  rw [moveWallAscription face] at nextPath
  obtain ⟨firstRead, firstAt, firstExact⟩ := (operands.firstPath.toEquality sound).transport (head.wallsAt first)
  obtain ⟨nextRead, nextAt, nextExact⟩ := (ContextSteps.toEquality nextPath sound).transport
    (moveWallDerives face (head.wallsAt next))
  have same := firstExact.symm.trans ((head.fullWall_same_inferredMember firstFull nextFull operands.sameFormation).trans nextExact)
  obtain ⟨left, right, firstSteps, nextSteps, scripts⟩ :=
    checkedAscriptions_same_read_scriptJoin aliases firstAt nextAt same operands.sameBody
  exact ⟨left, right, operands.firstPath.trans firstSteps, nextPath.trans nextSteps, scripts⟩

/-- Check the actual normal outputs in their two dependent wall
scopes. The only supplied comparisons are literal formation and the
two exposed bodies' substitution scripts. -/
def FullWallAscribedWitnesses.checkFinished {first next : Fin arity} (firstFull : FullWall (guards first))
    (nextFull : FullWall (guards next)) (tests : KanRootTests host)
    (before : FinishedReduction rule (walls first)) (after : FinishedReduction rule (walls next))
    (compare : (left : WallTerm decls (guards first)) → (right : WallTerm decls (guards next)) →
      Decidable (ScriptEquivalent left ((fullWall_guards_eq nextFull firstFull) ▸ right))) :
    Option (FullWallAscribedWitnesses rule head firstFull nextFull) := do
  let left ← readBuiltAscription before.normal
  let right ← readBuiltAscription after.normal
  let leftGoal := literalReadingType (head.sides first)
  let rightGoal := literalReadingType ((fullWall_guards_eq nextFull firstFull) ▸ head.sides next)
  @dite _ _ (tests.matchFormation leftGoal rightGoal)
    (fun formed => @dite _ _ (compare left.operand right.operand) (fun equivalent =>
      some ⟨left.code, right.code, left.operand, right.operand,
        left.exposes ▸ before.path, right.exposes ▸ after.path, formed, equivalent⟩) (fun _ => none))
    (fun _ => none)

theorem FullWallAscribedWitnesses.checkFinished_present {first next : Fin arity}
    (firstFull : FullWall (guards first)) (nextFull : FullWall (guards next))
    (tests : KanRootTests host) (before : FinishedReduction rule (walls first)) (after : FinishedReduction rule (walls next))
    (compare : (left : WallTerm decls (guards first)) → (right : WallTerm decls (guards next)) →
      Decidable (ScriptEquivalent left ((fullWall_guards_eq nextFull firstFull) ▸ right)))
    {leftCode rightCode : Expr .formation n (scope.dimensionCount + 1)}
    {leftBody : WallTerm decls (guards first)} {rightBody : WallTerm decls (guards next)}
    (leftForm : before.normal = .ascribeBuilt leftCode leftBody)
    (rightForm : after.normal = .ascribeBuilt rightCode rightBody)
    (same : literalReadingType (head.sides first) = literalReadingType ((fullWall_guards_eq nextFull firstFull) ▸ head.sides next))
    (equivalent : ScriptEquivalent leftBody ((fullWall_guards_eq nextFull firstFull) ▸ rightBody)) :
    (FullWallAscribedWitnesses.checkFinished (head := head) firstFull nextFull tests before after compare).isSome = true := by
  simp only [FullWallAscribedWitnesses.checkFinished, readBuiltAscription_exact leftForm,
    readBuiltAscription_exact rightForm, Option.bind_eq_bind, Option.bind_some]
  split
  · rfl
  · rename_i rejected
    exact (rejected same).elim

/-- Use the actual dependent wall coercions and upper cuts after the
independent non-name operand paths are synchronized. -/
theorem KanRootCertificate.join_of_ascribed_operands
    {first next : Fin arity} {leftCodes rightCodes : KanAnnotations scope}
    (left : KanRootCertificate head first leftCodes) (right : KanRootCertificate head next rightCodes)
    (operands : FullWallAscribedWitnesses rule head left.full right.full)
    (sound : RootSound rule host) (aliases : IncludesWrittenAscriptionAliases rule host) :
    ScriptJoin rule left.target right.target :=
  left.join_of_annotatedWalls right sound (fun step => aliases step)
    (left.annotatedWallJoin_of_operandJoin right sound aliases (operands.join sound aliases))

namespace KanRootCertificate

variable {index : Fin arity} {codes : KanAnnotations scope}

/-- Compute the least actual written spelling of the line in the
selected row's own restricted interval context. -/
def leastWall (cert : KanRootCertificate head index codes) (tests : AscriptionGoalTests host) :
    LeastWrittenAnnotation host (decls.faceExtension (guards index).interpret.face).dimensionExtension
      ⟨_, .pull head.ambient.expected.form (guards index).interpret.includeInterval⟩ :=
  leastWrittenAnnotation ⟨codes.wall, cert.wallAt⟩ (tests _ _)

def leastUpper (cert : KanRootCertificate head index codes) (tests : AscriptionGoalTests host) :
    LeastWrittenAnnotation host decls ⟨_, .pull head.ambient.expected.form (endpointSite context true)⟩ :=
  leastWrittenAnnotation ⟨codes.upper, cert.upperAt⟩ (tests _ _)

def canonicalCodes (cert : KanRootCertificate head index codes) (tests : AscriptionGoalTests host) : KanAnnotations scope :=
  ⟨(cert.leastWall tests).selected.1, (cert.leastUpper tests).selected.1⟩

/-- Both least spellings give an actual original principal choice.
The upper conversion is the original query at the same literal goal. -/
def canonicalize (cert : KanRootCertificate head index codes) (tests : AscriptionGoalTests host) :
    KanRootCertificate head index (cert.canonicalCodes tests) :=
  ⟨cert.full, (cert.leastWall tests).selected.2, (cert.leastUpper tests).selected.2, cert.offered⟩

theorem canonicalCodes_sameRow {other : KanAnnotations scope}
    (cert : KanRootCertificate head index codes) (next : KanRootCertificate head index other)
    (firstTests nextTests : AscriptionGoalTests host) :
    cert.canonicalCodes firstTests = next.canonicalCodes nextTests := by
  have lines := (cert.leastWall firstTests).same_spelling (next.leastWall nextTests)
  have upper := (cert.leastUpper firstTests).same_spelling (next.leastUpper nextTests)
  change KanAnnotations.mk _ _ = KanAnnotations.mk _ _
  exact (congrArg (fun code => KanAnnotations.mk (scope := scope) code ((cert.leastUpper firstTests).selected.1)) lines).trans
    (congrArg (KanAnnotations.mk (scope := scope) ((next.leastWall nextTests).selected.1)) upper)

theorem canonicalTarget_sameRow {other : KanAnnotations scope}
    (cert : KanRootCertificate head index codes) (next : KanRootCertificate head index other)
    (firstTests nextTests : AscriptionGoalTests host) :
    (cert.canonicalize firstTests).target = (next.canonicalize nextTests).target := by
  exact congrArg (fun pair : KanAnnotations scope =>
    CutBoundary.fullWallTarget (guards index) cert.full (walls index) pair.wall pair.upper)
      (cert.canonicalCodes_sameRow next firstTests nextTests)

/-- An original checked residual reduces to its canonical residual.
First replace the wall spelling under its actual upper cut, then
recheck that cut with the new wall before replacing the outer type. -/
theorem reachesCanonical (cert : KanRootCertificate head index codes) (tests : AscriptionGoalTests host) :
    ContextSteps (canonicalTypeAliasRules host) cert.target (cert.canonicalize tests).target := by
  let wall := cert.leastWall tests
  let upper := cert.leastUpper tests
  let cut := upperWallCut decls (guards index) cert.full
  let intermediateCodes : KanAnnotations scope := ⟨wall.selected.1, codes.upper⟩
  let intermediate : KanRootCertificate head index intermediateCodes :=
    ⟨cert.full, wall.selected.2, cert.upperAt, cert.offered⟩
  have linePath : ContextSteps (canonicalTypeAliasRules host)
      cert.target intermediate.target :=
    (wall.alias_from cert.wallAt (head.wallsAt index) (head.boundary.wallsChecked index)).lift
      (fun line => CutSource.ascribeBuilt codes.upper (.cut cut line))
      (fun edge => .single (.ascribeBuilt codes.upper (.cut cut edge)))
  obtain ⟨rechecked⟩ := intermediate.principal.exact
  obtain ⟨_, _, cutAt, converted⟩ := Derives.ascribed_operand cert.upperAt.accepts rechecked.targetAt
  have upperPath : ContextSteps (canonicalTypeAliasRules host) intermediate.target (cert.canonicalize tests).target :=
    upper.alias_from cert.upperAt cutAt converted
  exact linePath.trans upperPath

/-- The wall and upper bounds do not increase under canonicalization,
so the replacement is still admitted by the same syntax budgets. -/
theorem canonicalCodes_bounded {wallLimit upperLimit : Nat}
    (cert : KanRootCertificate head index codes) (tests : AscriptionGoalTests host)
    (wall : (SyntaxKey.exprTree codes.wall).number < wallLimit)
    (upper : (SyntaxKey.exprTree codes.upper).number < upperLimit) :
    cert.canonicalCodes tests ∈ boundedKanAnnotations scope wallLimit upperLimit := by
  have smallWall := (cert.leastWall tests).least ⟨codes.wall, cert.wallAt⟩
  have smallUpper := (cert.leastUpper tests).least ⟨codes.upper, cert.upperAt⟩
  have wallBound : (SyntaxKey.exprTree (cert.canonicalCodes tests).wall).number ≤ (SyntaxKey.exprTree codes.wall).number :=
    Nat.le_of_not_gt (fun above =>
      (Nat.not_lt_of_ge smallWall) ((SyntaxKey.exprNumber_lt_iff_body_lt _ _).mpr above))
  have upperBound : (SyntaxKey.exprTree (cert.canonicalCodes tests).upper).number ≤ (SyntaxKey.exprTree codes.upper).number :=
    Nat.le_of_not_gt (fun above =>
      (Nat.not_lt_of_ge smallUpper) ((SyntaxKey.exprNumber_lt_iff_body_lt _ _).mpr above))
  exact boundedKanAnnotations_complete (Nat.lt_of_le_of_lt wallBound wall) (Nat.lt_of_le_of_lt upperBound upper)

theorem sameRow_join {other : KanAnnotations scope}
    (cert : KanRootCertificate head index codes) (next : KanRootCertificate head index other)
    (firstTests nextTests : AscriptionGoalTests host) :
    ReductionJoin (ContextStep (canonicalTypeAliasRules host)) cert.target next.target := by
  have same := cert.canonicalTarget_sameRow next firstTests nextTests
  exact ⟨_, cert.reachesCanonical firstTests, same.symm ▸ next.reachesCanonical nextTests⟩

end KanRootCertificate

/-- Recheck a finite candidate and compute the canonical residual
from its actual certificate. This pass does not guess another wall. -/
def checkCanonicalKanByGuard (tests : KanRootTests host) (least : AscriptionGoalTests host)
    (head : CheckedKanHead host family cap guards walls) (index : Fin arity) (choice : KanAnnotations scope)
    (decides : Decidable (FullWall (guards index))) :
    Option ((selected : KanAnnotations scope) × KanRootCertificate head index selected) :=
  (checkKanByGuard tests head index choice decides).map fun found => ⟨found.canonicalCodes least, found.canonicalize least⟩

theorem checkCanonicalKanByGuard_complete (tests : KanRootTests host) (least : AscriptionGoalTests host)
    {index : Fin arity} {choice : KanAnnotations scope} (decides : Decidable (FullWall (guards index)))
    (checked : KanRootCertificate head index choice) :
    checkCanonicalKanByGuard tests least head index choice decides =
      some ⟨checked.canonicalCodes least, checked.canonicalize least⟩ := by
  simp only [checkCanonicalKanByGuard, checkKanByGuard_complete tests decides checked, Option.map_some]

end Walls

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
