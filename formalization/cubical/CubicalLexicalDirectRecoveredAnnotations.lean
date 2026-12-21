import CubicalLexicalDirectFinitePrincipalRoots
import CubicalLexicalDirectMixedConversion

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open BoundSides (Dimension)
open FormationCompiler (Derivation)
open CutBoundary (FullWall upperWallCut upperWallFrame fullWallTarget)
open ScheduledRussellProducts (Small)
open DependentPaths (endpointSite)

variable {context : Presheaf.{0}} {scope : Telescope context count}
variable {decls : VariableDeclarations scope} {host : Host}

/-- A visible type annotation can be reused, and a visible Russell
code already provides a written expression for its decoded formation. -/
def sourceAnnotation (term : CutSource scope decls) : Option (Expr .formation count scope.dimensionCount) :=
  match term with
  | .ascribe type _ | .ascribeBuilt type _ => some type
  | .ascribeCode code _ | .ascribeBuiltCode code _ => some (.decode code)
  | _ => none

def literalReadingType (reading : SurfaceReading scope) : ExpectedType context :=
  ⟨reading.type, reading.formation⟩

private theorem literalReadingType_checked {goal : ExpectedType context} (checked : SurfaceAt scope goal.form) :
    literalReadingType (.ofDecorated checked.term) = goal :=
  congrArg (fun (read : InferredMember context) => (⟨read.type, read.formation⟩ : ExpectedType context))
    (SurfaceAt.literalReading checked)

/-- The candidate reads the exact formation already recorded in the
accepted operand, including the native decoded formation for code
ascription. Its proof comes from ordinary checking of that operand. -/
theorem sourceAnnotation_exact {term : CutSource scope decls} {read : SurfaceReading scope}
    (checked : Derives host term read) {written : Expr .formation count scope.dimensionCount}
    (found : term.sourceAnnotation = some written) :
    Nonempty (AnnotationAt host scope decls written (literalReadingType read)) := by
  cases checked with
  | ascribe formation body =>
    simp only [sourceAnnotation, Option.some.injEq] at found
    subst written
    rw [literalReadingType_checked _]
    exact ⟨⟨_, formation⟩⟩
  | ascribeBuilt formation bodyAt selected =>
    simp only [sourceAnnotation, Option.some.injEq] at found
    subst written
    rw [literalReadingType_checked _]
    exact ⟨⟨_, formation⟩⟩
  | ascribeCode formation body =>
    simp only [sourceAnnotation, Option.some.injEq] at found
    subst written
    rw [literalReadingType_checked _]
    exact ⟨⟨none, .decode formation⟩⟩
  | ascribeBuiltCode formation bodyAt selected =>
    simp only [sourceAnnotation, Option.some.injEq] at found
    subst written
    rw [literalReadingType_checked _]
    exact ⟨⟨none, .decode formation⟩⟩
  | _ => cases found

structure RecoveredAnnotation (host : Host) (term : CutSource scope decls) (goal : ExpectedType context) where
  code : Expr .formation count scope.dimensionCount
  visible : term.sourceAnnotation = some code
  typed : AnnotationAt host scope decls code goal

/-- Try the unique visible candidate and recheck it at the requested
formation. There is no catalogue supplied to this search. -/
def recoverAnnotation (tests : KanRootTests host) (term : CutSource scope decls) (goal : ExpectedType context) :
    Option (RecoveredAnnotation host term goal) :=
  match term.sourceAnnotation.attach with
  | none => none
  | some found =>
    (tests.checkAnnotation scope decls found.val goal).map fun typed => ⟨found.val, found.property, typed⟩

theorem recoverAnnotation_replays (tests : KanRootTests host) {term : CutSource scope decls} {goal : ExpectedType context}
    (expected : RecoveredAnnotation host term goal) :
    recoverAnnotation tests term goal = some expected := by
  unfold recoverAnnotation
  rw [Option.attach_eq_some _ ⟨expected.code, expected.visible⟩]
  change (tests.checkAnnotation scope decls expected.code goal).map _ = some expected
  rw [tests.checkAnnotation_complete expected.typed]
  cases expected
  rfl

theorem recoverAnnotation_available (tests : KanRootTests host) {term : CutSource scope decls}
    {read : SurfaceReading scope} (accepted : Derives host term read)
    {goal : ExpectedType context} (same : literalReadingType read = goal)
    (visible : term.sourceAnnotation.isSome = true) :
    ∃ result, recoverAnnotation tests term goal = some result := by
  obtain ⟨code, actual⟩ := Option.isSome_iff_exists.mp visible
  obtain ⟨typed⟩ := sourceAnnotation_exact accepted actual
  exact ⟨⟨code, actual, same ▸ typed⟩, recoverAnnotation_replays tests _⟩

/-- The singleton is computed from the source constructor. Failure
means that this particular recovery contributes no candidate. -/
def recoveredAnnotations (tests : KanRootTests host) (term : CutSource scope decls) (goal : ExpectedType context) :
    List (Expr .formation count scope.dimensionCount) :=
  (recoverAnnotation tests term goal).toList.map RecoveredAnnotation.code

theorem recoveredAnnotations_singleton (tests : KanRootTests host) {term : CutSource scope decls}
    {goal : ExpectedType context} {recovered : RecoveredAnnotation host term goal}
    (actual : recoverAnnotation tests term goal = some recovered) :
    recoveredAnnotations tests term goal = [recovered.code] := by
  simp [recoveredAnnotations, actual]

/-- The old spelling and the recovered spelling of the same checked
goal differ by at most one certified annotation move in either
direction. This stays within the original canonical rule relation. -/
theorem RecoveredAnnotation.aliasConversion {term : CutSource scope decls} {read : SurfaceReading scope}
    {goal : ExpectedType context}
    (recovered : RecoveredAnnotation host term goal) {old : Expr .formation count scope.dimensionCount}
    (previous : AnnotationAt host scope decls old goal)
    (accepted : Derives host term read) {chosen : SurfaceAt scope goal.form}
    (selected : read.coerce host.lexical.conversions goal.form = some chosen) :
    SourceConversion (canonicalSourceRules host) (.ascribeBuilt old term) (.ascribeBuilt recovered.code term) := by
  rcases Nat.lt_trichotomy (writtenFormationRank old) (writtenFormationRank recovered.code) with before | same | after
  · exact .single (.inr (.root (.inl (.inr (.changeType recovered.typed.accepts previous.accepts accepted selected before)))))
  · rw [writtenFormationRank_inj same]
    exact .refl _
  · exact .single (.inl (.root (.inl (.inr (.changeType previous.accepts recovered.typed.accepts accepted selected after)))))

structure RecoveredPrincipal (host : Host) (source operand : CutSource scope decls) where
  goal : ExpectedType context
  annotation : RecoveredAnnotation host operand goal
  principal : PrincipalRoot host source (.ascribeBuilt annotation.code operand)

/-- The recovered target is an actual original principal choice.
Other checked spellings convert to it even in the original
principal relation, by the zigzag through their shared source. -/
theorem RecoveredPrincipal.originalConversion {source operand : CutSource scope decls}
    (recovered : RecoveredPrincipal host source operand) {previous : Expr .formation count scope.dimensionCount}
    (old : PrincipalRoot host source (.ascribeBuilt previous operand)) :
    SourceConversion (principalRules host) (.ascribeBuilt previous operand)
      (.ascribeBuilt recovered.annotation.code operand) :=
  .more (.inr (.root old)) (.single (.inl (.root recovered.principal)))

/-- The same replacement can instead be witnessed entirely after the
principal step, using the certified alias relation at fixed operand. -/
theorem RecoveredPrincipal.aliasConversion {source operand : CutSource scope decls}
    (recovered : RecoveredPrincipal host source operand) {previous : Expr .formation count scope.dimensionCount}
    (old : PrincipalRoot host source (.ascribeBuilt previous operand)) :
    SourceConversion (canonicalSourceRules host) (.ascribeBuilt previous operand)
      (.ascribeBuilt recovered.annotation.code operand) := by
  obtain ⟨common, before, after⟩ := old.sameBodyAscriptions_join writtenFormationRank recovered.principal
    writtenFormationRank_inj
  have first : SourceConversion (canonicalSourceRules host) (.ascribeBuilt previous operand) common :=
    before.lift id (fun edge => .single (.inl edge.withCanonicalScripts))
  have next : SourceConversion (canonicalSourceRules host) (.ascribeBuilt recovered.annotation.code operand) common :=
    after.lift id (fun edge => .single (.inl edge.withCanonicalScripts))
  exact first.trans next.reverse

section Pair

variable {domain : Small context} {family : Small domain.family.total}
variable {head : Derivation context domain} {tail : Derivation _ family} {left right : CutSource scope decls}

def recoverFirstRoot (tests : KanRootTests host) (head : Derivation context domain)
    (tail : Derivation _ family) (left right : CutSource scope decls) :
    Option (RecoveredPrincipal host (.first (.pair head tail left right)) left) := do
  let checked ← checkPairPremises host head tail left right
  let annotation ← recoverAnnotation tests left ⟨domain, head⟩
  return ⟨_, annotation, .first checked annotation.typed.accepts⟩

theorem recoverFirstRoot_available (tests : KanRootTests host) (checked : PairPremises host head tail left right)
    (same : literalReadingType checked.firstReading = ⟨domain, head⟩) (visible : left.sourceAnnotation.isSome = true) :
    (recoverFirstRoot tests head tail left right).isSome = true := by
  obtain ⟨annotation, found⟩ := recoverAnnotation_available tests checked.firstAccepted same visible
  simp [recoverFirstRoot, checkPairPremises_complete checked, found]

def recoverSecondRoot (tests : KanRootTests host) (head : Derivation context domain)
    (tail : Derivation _ family) (left right : CutSource scope decls) :
    Option (RecoveredPrincipal host (.second (.pair head tail left right)) right) := do
  let checked ← checkPairPremises host head tail left right
  let annotation ← recoverAnnotation tests right ⟨_, .pull tail checked.left.member.member⟩
  return ⟨_, annotation, .second checked annotation.typed.accepts⟩

/-- The recovered right annotation must present the literal fibre
selected by the converted left member, not just a related type. -/
theorem recoverSecondRoot_available (tests : KanRootTests host) (checked : PairPremises host head tail left right)
    (same : literalReadingType checked.secondReading = ⟨_, .pull tail checked.left.member.member⟩)
    (visible : right.sourceAnnotation.isSome = true) :
    (recoverSecondRoot tests head tail left right).isSome = true := by
  obtain ⟨annotation, found⟩ := recoverAnnotation_available tests checked.secondAccepted same visible
  simp [recoverSecondRoot, checkPairPremises_complete checked, found]

end Pair

section Unglue

variable {formed : DependentGlue.Formation context} {base : CutSource scope decls}
variable {part : CutSource (.face scope formed.input.face) (decls.faceExtension formed.input.face)}

def recoverUnglueRoot (tests : KanRootTests host) (formed : DependentGlue.Formation context)
    (base : CutSource scope decls)
    (part : CutSource (.face scope formed.input.face) (decls.faceExtension formed.input.face)) :
    Option (RecoveredPrincipal host (.unglue (.glue formed base part)) base) := do
  let checked ← checkGlueHead host formed base part
  let annotation ← recoverAnnotation tests base ⟨formed.input.base, formed.base⟩
  return ⟨_, annotation, .unglue checked.boundary annotation.typed.accepts checked.baseAt checked.partAt⟩

theorem recoverUnglueRoot_available (tests : KanRootTests host)
    (checked : CheckedGlueHead host formed base part)
    (same : literalReadingType checked.whole = ⟨formed.input.base, formed.base⟩)
    (visible : base.sourceAnnotation.isSome = true) :
    (recoverUnglueRoot tests formed base part).isSome = true := by
  obtain ⟨annotation, found⟩ := recoverAnnotation_available tests checked.baseAt same visible
  simp [recoverUnglueRoot, checkGlueHead_complete checked, found]

end Unglue

/-- Candidate discovery for the principal heads whose retained
operand already supplies the literal annotation. Both the goal and
actual principal step are reconstructed by executable checks. -/
def recoverOrdinaryRoot (tests : KanRootTests host) (source : CutSource scope decls) :
    Option {target : CutSource scope decls // PrincipalRoot host source target} :=
  match source with
  | .first (.pair head tail left right) =>
    (recoverFirstRoot tests head tail left right).map fun picked => ⟨_, picked.principal⟩
  | .second (.pair head tail left right) =>
    (recoverSecondRoot tests head tail left right).map fun picked => ⟨_, picked.principal⟩
  | .unglue (.glue formed base part) =>
    (recoverUnglueRoot tests formed base part).map fun picked => ⟨_, picked.principal⟩
  | _ => none

/-- Named types and decoded codes carry the endpoint metadata
required by the native endpoint rule. -/
inductive EndpointAnnotationSyntax : Expr .formation n d → Prop
  | name (label : Nat) : EndpointAnnotationSyntax (.name label)
  | decode (code : Expr .code n d) : EndpointAnnotationSyntax (.decode code)

theorem EndpointAnnotationSyntax.pathAbsent {code : Expr .formation count scope.dimensionCount}
    {read : Lexical.TypeReading context} (shape : EndpointAnnotationSyntax code)
    (formed : Forms host scope decls code read) : read.canonicalPath = none := by
  cases shape <;> cases formed <;> rfl

section Path

variable {family : Expr .formation count (scope.dimensionCount + 1)} {lower upper : CutSource scope decls}
variable {body : CutSource scope.dimension decls.dimensionExtension}

def recoverEndpointRoot (generators : FiniteGenerators context) (tests : KanRootTests host)
    (family : Expr .formation count (scope.dimensionCount + 1))
    (lower upper : CutSource scope decls) (body : CutSource scope.dimension decls.dimensionExtension)
    (position : Dimension scope.dimensionCount) (side : Bool) :
    Option (RecoveredPrincipal host (.pathApply (.pathAt family lower upper body) position)
      (if side then upper else lower)) :=
  if exact : endpointTest generators (WrittenPosition.ofScoped scope position) side = true then
    do
      let checked ← checkDeclaredPath host family lower upper body
      let annotation ← recoverAnnotation tests (if side then upper else lower)
        ⟨_, .pull checked.ambient.expected.form (endpointSite context side)⟩
      if absent : annotation.typed.metadata.isNone = true then
        let shaped := Option.isNone_iff_eq_none.mp absent ▸ annotation.typed.accepts
        return ⟨_, annotation, .endpoint checked.familyAt checked.lowAt checked.highAt checked.bodyAt
          checked.boundary position side ((endpointTest_exact generators _ side).mp exact) shaped⟩
      else none
  else none

theorem recoverEndpointRoot_available (generators : FiniteGenerators context) (tests : KanRootTests host)
    (checked : CheckedDeclaredPath host family lower upper body) (position : Dimension scope.dimensionCount) (side : Bool)
    (atEnd : Geometry.AtEndpoint (WrittenPosition.ofScoped scope position) side)
    (same : literalReadingType (if side then checked.high else checked.low) =
      ⟨_, .pull checked.ambient.expected.form (endpointSite context side)⟩)
    {code : Expr .formation count scope.dimensionCount} (found : (if side then upper else lower).sourceAnnotation = some code)
    (shape : EndpointAnnotationSyntax code) :
    (recoverEndpointRoot generators tests family lower upper body position side).isSome = true := by
  have accepted : Derives host (if side then upper else lower) (if side then checked.high else checked.low) := by
    cases side
    · exact checked.lowAt
    · exact checked.highAt
  obtain ⟨typed⟩ := sourceAnnotation_exact accepted found
  let recovered : RecoveredAnnotation host (if side then upper else lower)
      ⟨_, .pull checked.ambient.expected.form (endpointSite context side)⟩ :=
    ⟨code, found, same ▸ typed⟩
  have available := recoverAnnotation_replays tests recovered
  have absent : recovered.typed.metadata.isNone = true :=
    Option.isNone_iff_eq_none.mpr (shape.pathAbsent recovered.typed.accepts)
  unfold recoverEndpointRoot
  rw [dite_eq_left ((endpointTest_exact generators _ side).mpr atEnd)]
  simp only [checkDeclaredPath_complete checked, Option.bind_eq_bind, Option.bind_some, available, dite_eq_left absent]
  rfl

end Path

section Kan

variable {arity : Nat} {family : Expr .formation count (scope.dimensionCount + 1)}
variable {cap : CutSource scope decls} {guards : Fin arity → WrittenFace scope}
variable {walls : ∀ i, WallSource (decls := decls) guards i}

/-- Recover the wall spelling in its actual face-interval scope. A
separate upper spelling may still come from the finite catalogue. -/
def recoverWallAnnotation (tests : KanRootTests host) (head : CheckedKanHead host family cap guards walls)
    (index : Fin arity) :=
  recoverAnnotation tests (walls index) ⟨_, .pull head.ambient.expected.form (guards index).interpret.includeInterval⟩

theorem recoverWallAnnotation_available (tests : KanRootTests host) (head : CheckedKanHead host family cap guards walls)
    (index : Fin arity)
    (same : literalReadingType (head.sides index) = ⟨_, .pull head.ambient.expected.form (guards index).interpret.includeInterval⟩)
    (visible : (walls index).sourceAnnotation.isSome = true) :
    ∃ picked, recoverWallAnnotation tests head index = some picked :=
  recoverAnnotation_available tests (head.wallsAt index) same visible

structure RecoveredKanAlternative (head : CheckedKanHead host family cap guards walls) (index : Fin arity) where
  wall : RecoveredAnnotation host (walls index) ⟨_, .pull head.ambient.expected.form (guards index).interpret.includeInterval⟩
  upper : RecoveredAnnotation host cap ⟨_, .pull head.ambient.expected.form (endpointSite context true)⟩
  certificate : KanRootCertificate head index ⟨wall.code, upper.code⟩

/-- A cap with an explicit annotation at the literal upper formation
can also supply the upper spelling. The compiler still validates the
lower cap and all walls before this rule is called. -/
def recoverKanAlternative (generators : FiniteGenerators context) (tests : KanRootTests host)
    (head : CheckedKanHead host family cap guards walls) (index : Fin arity) :
    Option (RecoveredKanAlternative head index) := do
  let wall ← recoverWallAnnotation tests head index
  let upper ← recoverAnnotation tests cap ⟨_, .pull head.ambient.expected.form (endpointSite context true)⟩
  let certificate ← checkKanAlternative generators tests head index ⟨wall.code, upper.code⟩
  return ⟨wall, upper, certificate⟩

theorem recoverKanAlternative_available (generators : FiniteGenerators context) (tests : KanRootTests host)
    (head : CheckedKanHead host family cap guards walls) (index : Fin arity)
    (wallSame : literalReadingType (head.sides index) = ⟨_, .pull head.ambient.expected.form (guards index).interpret.includeInterval⟩)
    (wallVisible : (walls index).sourceAnnotation.isSome = true)
    (capSame : literalReadingType head.lower = ⟨_, .pull head.ambient.expected.form (endpointSite context true)⟩)
    (capVisible : cap.sourceAnnotation.isSome = true)
    (full : FullWall (guards index))
    (offered : host.lexical.conversions.query
      (.pull (.pull head.ambient.expected.form (guards index).interpret.includeInterval)
        (upperWallCut decls (guards index) full).geometry.map)
      (.pull head.ambient.expected.form (endpointSite context true)) =
        some (upperWallFrame decls (guards index) full head.ambient.expected.type).identityIso) :
    (recoverKanAlternative generators tests head index).isSome = true := by
  obtain ⟨wall, wallFound⟩ := recoverWallAnnotation_available tests head index wallSame wallVisible
  obtain ⟨upper, upperFound⟩ := recoverAnnotation_available tests head.capAt capSame capVisible
  let certificate : KanRootCertificate head index ⟨wall.code, upper.code⟩ :=
    ⟨full, wall.typed, upper.typed, offered⟩
  simp [recoverKanAlternative, wallFound, upperFound, checkKanAlternative_complete generators tests certificate]

theorem RecoveredKanAlternative.originalConversion {head : CheckedKanHead host family cap guards walls} {index : Fin arity}
    (picked : RecoveredKanAlternative head index) {old : CutSource scope decls}
    (prior : PrincipalRoot host (.compose family cap guards walls) old) :
    SourceConversion (principalRules host) old picked.certificate.target :=
  .more (.inr (.root prior)) (.single (.inl (.root picked.certificate.principal)))

end Kan

namespace RecoveredAnnotationExample

open PresheafNat (terminal fibrantNat)
open PathConfluenceObstruction (eqIso registry)

private abbrev root := Telescope.empty terminal
private def declarations := VariableDeclarations.default root
private def terminalMap (context : Presheaf.{0}) : Map context terminal := ⟨fun _ => (), fun _ _ => rfl⟩
private def natAt (context : Presheaf.{0}) : Small context := fibrantNat.reindex (terminalMap context)
private def coded (context : Presheaf.{0}) := Reading.fromCode (natAt context).classify
private abbrev baseHead := (coded terminal).asType.form
private def tail : Derivation (coded terminal).asType.type.family.total
    (natAt (coded terminal).asType.type.family.total) := .given _

private theorem natAlong {before after : Presheaf.{0}} (change : Map after before) :
    natAt after = (natAt before).reindex change := by
  symm
  change (fibrantNat.reindex (terminalMap before)).reindex change = fibrantNat.reindex (terminalMap after)
  rw [fibrantNat.reindex_compose]
  exact congrArg fibrantNat.reindex (Map.equal_of_apply_eq fun _ => rfl)

private def numeral (scope : Telescope context count) (label : Nat) : SurfaceReading scope :=
  let member : Section (natAt context) :=
    ⟨⟨fun site => ⟨site, label⟩, fun _ _ => rfl⟩, fun _ => rfl⟩
  .ofDecorated (.given (.given (natAt context)) member)

private noncomputable def fixtureHost : Host where
  lexical := {
    conversions := registry
    typeName {context} {_} _ label := if label = 8 then some (coded context).asType else none
    termName scope label := some (numeral scope label)
    pathHead _ := none
    pathBoundary _ := none
    glueBoundary _ := none
    kanBoundary _ _ := none }
  name {context} {_} _ label := if label = 5 then some (coded context).code else none
  meaning _ _ _ := none
  extension {_} {_} _ {_} {_} _ _ := none

private noncomputable def tests : KanRootTests fixtureHost where
  matchFormation _ _ := Classical.propDecidable _
  matchOffer _ _ _ := Classical.propDecidable _

private def oldLeft : CutSource root declarations := .ascribeCode (.name 5) (.name 7)
private def oldRight : CutSource root declarations := .name 9
private def nativePair : CutSource root declarations := .first (.pair baseHead tail oldLeft oldRight)
private def recoveredCode : Expr .formation 0 root.dimensionCount := .decode (.name 5)

#guard (oldLeft.sourceAnnotation.map SyntaxKey.exprNumber) == some (SyntaxKey.exprNumber recoveredCode)

private theorem offered (reading : SurfaceReading scope) {type : Small context}
    (form : Derivation context type) (same : reading.type = type) :
    registry.query reading.formation form = some (eqIso same) := by
  classical
  change (if agree : reading.type = type then some (eqIso agree) else none) = _
  rw [dite_eq_left same]

private theorem codedType : Forms fixtureHost root declarations (.name (kind := .code) 5) (coded terminal) :=
  .codeName rfl

private theorem decodedSame : (natAt terminal) = (coded terminal).formed.expected.type :=
  (Russell.decodeFibrant_classify (natAt terminal)).symm

private def checkedCode : SurfaceAt root (coded terminal).formed.expected.form :=
  ⟨_, .convert (coded terminal).formed.expected.form (eqIso decodedSame) (numeral root 7).term, rfl⟩
private def originalLeft : SurfaceReading root := .ofDecorated ((coded terminal).atDecodedFormation checkedCode).term

private theorem leftAt : Derives fixtureHost oldLeft originalLeft := by
  have named : Lexical.Synthesizes fixtureHost.lexical root declarations (.name 7) (numeral root 7) := .name rfl
  have checked : Lexical.Checks fixtureHost.lexical root declarations (.name 7) (coded terminal).formed checkedCode :=
    .convert named (offered (numeral root 7) (coded terminal).formed.expected.form decodedSame)
  exact .ascribeCode codedType checked

private def usedLeft : SurfaceAt root baseHead :=
  ⟨_, .convert baseHead (eqIso rfl) originalLeft.term, rfl⟩
private def usedRight : SurfaceAt root (.pull tail usedLeft.member.member) :=
  ⟨_, .convert (.pull tail usedLeft.member.member) (eqIso (natAlong usedLeft.member.member)) (numeral root 9).term, rfl⟩

private def pair : PairPremises fixtureHost baseHead tail oldLeft oldRight where
  firstReading := originalLeft
  secondReading := numeral root 9
  left := usedLeft
  right := usedRight
  firstAccepted := leftAt
  secondAccepted := .name rfl
  leftSelected := (originalLeft.coerce_exact registry baseHead usedLeft).mpr
    ⟨eqIso rfl, offered originalLeft baseHead rfl, rfl⟩
  rightSelected := ((numeral root 9).coerce_exact registry _ usedRight).mpr
    ⟨eqIso (natAlong usedLeft.member.member), offered (numeral root 9) _ (natAlong usedLeft.member.member), rfl⟩

private def recovered : RecoveredAnnotation fixtureHost oldLeft (coded terminal).asType :=
  ⟨recoveredCode, rfl, ⟨none, .decode codedType⟩⟩

/-- Code 5 itself supplies the replacement when a projection's
literal domain is that decoded formation. Name 8 is an independently
checked old spelling; both the original and alias paths are available. -/
theorem recovered_decoded_projection :
    (recoverFirstRoot tests baseHead tail oldLeft oldRight).map (fun result => result.annotation.code) = some recoveredCode ∧
    SourceConversion (principalRules fixtureHost) (.ascribeBuilt (.name 8) oldLeft) (.ascribeBuilt recoveredCode oldLeft) ∧
    SourceConversion (canonicalSourceRules fixtureHost) (.ascribeBuilt (.name 8) oldLeft) (.ascribeBuilt recoveredCode oldLeft) := by
  have oldType : Forms fixtureHost root declarations (.name (kind := .formation) 8) ⟨(coded terminal).asType, none⟩ :=
    .typeName rfl
  let alternative : RecoveredPrincipal fixtureHost nativePair oldLeft :=
    ⟨(coded terminal).asType, recovered, .first pair recovered.typed.accepts⟩
  refine ⟨?_, alternative.originalConversion (.first pair oldType), alternative.aliasConversion (.first pair oldType)⟩
  simp only [recoverFirstRoot, checkPairPremises_complete pair, Option.bind_eq_bind, Option.bind_some]
  rw [recoverAnnotation_replays tests recovered]
  rfl

end RecoveredAnnotationExample

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
