import CubicalLexicalDirectPrincipalBoundary
import CubicalLexicalCheckedBeta
import CubicalParameterDecoratedPath

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct

open BoundSides (Dimension)
open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)
open DependentPaths (Ambient Endpoints computedEndpoints line scopedPosition siteMap endpointSite)
open Lexical (SubstitutionContext)
open CutBoundary (PrincipalComputation)

variable {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
variable {host : Host} {decls : VariableDeclarations scope}

theorem CutSource.sameReading {term : CutSource scope decls} {first second : SurfaceReading scope}
    (left : CutSource.Derives host term first) (right : CutSource.Derives host term second) : first = second :=
  Option.some.inj (left.accepts.symm.trans right.accepts)

namespace CutBoundary.PrincipalComputation

def thenRead {first middle last : CutSource scope decls}
    (left : PrincipalComputation host first middle) (right : PrincipalComputation host middle last) :
    PrincipalComputation host first last :=
  ⟨left.before, right.after, left.sourceAt, right.targetAt,
    left.reads.trans ((congrArg SurfaceReading.inferredMember
      (CutSource.sameReading left.targetAt right.sourceAt)).trans right.reads)⟩

def joinReadings {first left right : CutSource scope decls}
    (firstMove : PrincipalComputation host first left) (secondMove : PrincipalComputation host first right) :
    PrincipalComputation host left right :=
  ⟨firstMove.after, secondMove.after, firstMove.targetAt, secondMove.targetAt,
    firstMove.reads.symm.trans ((congrArg SurfaceReading.inferredMember
      (CutSource.sameReading firstMove.sourceAt secondMove.sourceAt)).trans secondMove.reads)⟩

def underCut (ctx : SubstitutionContext) {first next : CutSource ctx.source ctx.sourceDecls}
    (move : PrincipalComputation host first next) :
    PrincipalComputation host (.cut ctx first) (.cut ctx next) := by
  refine ⟨move.before.pull ctx.target ctx.geometry.map, move.after.pull ctx.target ctx.geometry.map,
    .cut move.sourceAt, .cut move.targetAt, ?_⟩
  rw [SurfaceReading.pull_reading, SurfaceReading.pull_reading]
  exact congrArg (fun read : InferredMember ctx.old =>
    InferredMember.mk (read.type.reindex ctx.geometry.map) (read.member.pull ctx.geometry.map)
      (.pull read.formation ctx.geometry.map)) move.reads

def underLambda {domain : Small context} (head : Derivation context domain)
    {first next : CutSource (.term scope domain) (decls.termExtension head)}
    (move : PrincipalComputation host first next) :
    PrincipalComputation host (.lambda head first) (.lambda head next) :=
  ⟨.ofDecorated (.lambda head move.before.term), .ofDecorated (.lambda head move.after.term),
    .lambda move.sourceAt, .lambda move.targetAt,
    congrArg (fun read : InferredMember domain.family.total =>
      InferredMember.mk (domain.pi read.type) (DependentPiSigma.lambda read.member) (.pi head read.formation)) move.reads⟩

end CutBoundary.PrincipalComputation

private def conversionObservation {type : Small context} (registry : Conversions)
    (goal : Derivation context type) (source : InferredMember context) : Option (InferredMember context) :=
  (registry.query source.formation goal).map (fun iso => ⟨type, convert iso source.member, goal⟩)

private theorem coerce_observation {type : Small context} (registry : Conversions)
    (goal : Derivation context type) (term : SurfaceReading scope) :
    (term.coerce registry goal).map (fun result => result.term.inferredMember) =
      conversionObservation registry goal term.inferredMember := by
  unfold SurfaceReading.coerce conversionObservation
  dsimp only [SurfaceReading.inferredMember]
  cases registry.query term.formation goal <;> rfl

private theorem recheck_coercion {type : Small context} (registry : Conversions)
    (goal : Derivation context type) {before after : SurfaceReading scope}
    (sameRead : before.inferredMember = after.inferredMember) {operand : SurfaceAt scope goal}
    (accepted : before.coerce registry goal = some operand) :
    ∃ result : SurfaceAt scope goal, after.coerce registry goal = some result ∧ operand.member = result.member := by
  have same :=
    (coerce_observation registry goal before).trans
      ((congrArg (conversionObservation registry goal) sameRead).trans
        (coerce_observation registry goal after).symm)
  rw [accepted] at same
  cases found : after.coerce registry goal with
  | none =>
    rw [found] at same
    contradiction
  | some result =>
    rw [found] at same
    have equality := Option.some.inj same
    change InferredMember.mk type operand.member operand.term.read.formation =
      InferredMember.mk type result.member result.term.read.formation at equality
    injection equality with _ members _
    exact ⟨result, rfl, members⟩

namespace CutBoundary.PrincipalComputation

/-- An enclosing written type ascription queries the same conversion
on both sides of a checked computation and keeps the native result. -/
theorem underAscription {first next : CutSource scope decls} (move : PrincipalComputation host first next)
    {typeCode : Expr .formation count scope.dimensionCount} {expected : Lexical.TypeReading context}
    (formation : Forms host scope decls typeCode expected)
    {operand : SurfaceAt scope expected.expected.form}
    (accepted : move.before.coerce host.lexical.conversions expected.expected.form = some operand) :
    Nonempty (PrincipalComputation host (.ascribeBuilt typeCode first) (.ascribeBuilt typeCode next)) := by
  obtain ⟨result, found, agrees⟩ := recheck_coercion host.lexical.conversions expected.expected.form move.reads accepted
  refine ⟨⟨.ofDecorated operand.term, .ofDecorated result.term,
    .ascribeBuilt formation move.sourceAt accepted, .ascribeBuilt formation move.targetAt found, ?_⟩⟩
  change InferredMember.mk _ operand.member operand.term.read.formation =
    InferredMember.mk _ result.member result.term.read.formation
  rw [operand.formation, result.formation, agrees]

/-- After checking the same conversion in the constructor presentation,
a code ascription gives equal sections at the literal decoded type. -/
theorem underCodeAscription {first next : CutSource scope decls} (move : PrincipalComputation host first next)
    {code : Expr .code count scope.dimensionCount} {expected : Reading context}
    (formation : Forms host scope decls code expected)
    {operand : SurfaceAt scope expected.formed.expected.form}
    (accepted : move.before.coerce host.lexical.conversions expected.formed.expected.form = some operand) :
    Nonempty (PrincipalComputation host (.ascribeBuiltCode code first) (.ascribeBuiltCode code next)) := by
  obtain ⟨result, found, agrees⟩ :=
    recheck_coercion host.lexical.conversions expected.formed.expected.form move.reads accepted
  let left := expected.atDecodedFormation operand
  let right := expected.atDecodedFormation result
  refine ⟨⟨.ofDecorated left.term, .ofDecorated right.term,
    .ascribeBuiltCode formation move.sourceAt accepted, .ascribeBuiltCode formation move.targetAt found, ?_⟩⟩
  change InferredMember.mk _ left.member left.term.read.formation =
    InferredMember.mk _ right.member right.term.read.formation
  rw [left.formation, right.formation, expected.atDecodedFormation_member operand,
    expected.atDecodedFormation_member result, agrees]

end CutBoundary.PrincipalComputation

/-- The checked argument supplies the newest component of the actual
principal cut. Both the application and the cut through the original
body compile with the exact type selected by that component. -/
def CutSource.principalLambda {domain : Small context} {head : Derivation context domain}
    {body : CutSource (.term scope domain) (decls.termExtension head)}
    {arg : CutSource scope decls} {bodyRead : SurfaceReading (.term scope domain)}
    {argRead : SurfaceReading scope} {used : SurfaceAt scope head}
    (bodyAt : Derives host body bodyRead) (argAt : Derives host arg argRead)
    (chosen : argRead.coerce host.lexical.conversions head = some used)
    (argumentCode : LexicalTerm count scope.dimensionCount) :
    PrincipalComputation host (.apply (.lambda head body) arg)
      (.cut (SubstitutionContext.singleTerm decls head argumentCode used.member) body) := by
  let ctx := SubstitutionContext.singleTerm decls head argumentCode used.member
  let introduction : SurfaceReading scope := .ofDecorated (.lambda head bodyRead.term)
  let selected : SurfaceReading.ProductHead scope :=
    ⟨_, _, head, bodyRead.formation, introduction.member, introduction.term, rfl⟩
  let before := selected.applyExact used.term
  let after := bodyRead.pull ctx.target ctx.geometry.map
  refine ⟨before, after, .apply (.lambda bodyAt) rfl argAt chosen, .cut bodyAt, ?_⟩
  have afterExact := bodyRead.pull_reading ctx.target ctx.geometry.map
  change InferredMember.mk _ (application (DependentPiSigma.lambda bodyRead.member) used.member)
    (.pull bodyRead.formation used.member.member) = after.inferredMember
  rw [afterExact]
  exact congrArg (fun member => InferredMember.mk _ member (.pull bodyRead.formation used.member.member))
    (section_eq_of_member (pi_beta bodyRead.member used.member))

/-- The introduction with computed endpoints cuts the original
dimension body at the actual written coordinate. -/
def CutSource.principalPath {body : CutSource scope.dimension decls.dimensionExtension}
    {bodyRead : SurfaceReading scope.dimension} (bodyAt : Derives host body bodyRead)
    (position : Dimension scope.dimensionCount) :
    PrincipalComputation host (.pathApply (.pathAbstract body) position)
      (.cut (SubstitutionContext.singleDimension decls position) body) := by
  let written := WrittenPosition.ofScoped scope position
  let ctx := SubstitutionContext.singleDimension decls position
  let before := SurfaceReading.ofDecorated (bodyRead.term.inferredPathRedex written)
  let after := bodyRead.pull ctx.target ctx.geometry.map
  have selected := SurfaceReading.pathApply_visible bodyRead.formation (line (computedEndpoints bodyRead.member))
    (ParameterDecorated.pathAbstract bodyRead.term) rfl written
  refine ⟨before, after, .pathApply (.pathAbstract bodyAt) selected, .cut bodyAt, ?_⟩
  change (bodyRead.term.inferredPathRedex written).inferredMember =
    (bodyRead.term.pull scope (siteMap (scopedPosition scope position))).inferredMember
  rw [← WrittenPosition.interpret_scoped scope position]
  exact (bodyRead.term.inferredPathBeta_exact written).symm

section DeclaredPath

variable {family : Expr .formation count (scope.dimensionCount + 1)}
variable {lower upper : CutSource scope decls} {body : CutSource scope.dimension decls.dimensionExtension}
variable {ambient : Lexical.TypeReading (Russell.UATransport.intervalProduct context)}
variable {low high : SurfaceReading scope} {lineRead : SurfaceReading scope.dimension}
variable (boundary : CutBoundary.PathPremises host.lexical ambient.expected.form low high lineRead)

private def declaredEndpoints : ∀ side,
    ParameterDecorated scope ((Lexical.checkedEndpoints ambient.expected.form boundary.low boundary.high) side)
  | false => boundary.low.term
  | true => boundary.high.term

private def declaredRedex (position : Dimension scope.dimensionCount) : SurfaceReading scope :=
  .ofDecorated (ParameterDecorated.declaredPathRedex (declaredEndpoints boundary) boundary.line.term
    boundary.fits (WrittenPosition.ofScoped scope position))

private theorem declaredRedex_selected (position : Dimension scope.dimensionCount) :
    boundary.result.pathApplyScoped position = some (declaredRedex boundary position) :=
  SurfaceReading.pathApply_visible boundary.line.term.read.formation
    (line (Lexical.checkedEndpoints ambient.expected.form boundary.low boundary.high)) _ rfl
    (WrittenPosition.ofScoped scope position)

/-- The declared Path computation first uses the actual conversion
of the body. The reduct re-ascribes that same body and then cuts at
the written dimension, retaining the selected formation. -/
def CutSource.principalDeclaredPath
    (familyAt : Forms host scope.dimension decls.dimensionExtension family ambient)
    (lowerAt : Derives host lower low) (upperAt : Derives host upper high)
    (bodyAt : Derives host body lineRead)
    (position : Dimension scope.dimensionCount) :
    PrincipalComputation host (.pathApply (.pathAt family lower upper body) position)
      (.cut (SubstitutionContext.singleDimension decls position) (.ascribeBuilt family body)) := by
  let ctx := SubstitutionContext.singleDimension decls position
  let after := (SurfaceReading.ofDecorated boundary.line.term).pull ctx.target ctx.geometry.map
  refine ⟨declaredRedex boundary position, after,
    .pathApply (.pathAt familyAt lowerAt upperAt bodyAt boundary) (declaredRedex_selected boundary position),
    .cut (.ascribeBuilt familyAt bodyAt boundary.lineChecked), ?_⟩
  let written := WrittenPosition.ofScoped scope position
  change (ParameterDecorated.declaredPathRedex (declaredEndpoints boundary) boundary.line.term
    boundary.fits written).inferredMember =
    (boundary.line.term.pull scope (siteMap (scopedPosition scope position))).inferredMember
  rw [← WrittenPosition.interpret_scoped scope position]
  exact (ParameterDecorated.declaredPathBeta_exact (declaredEndpoints boundary) boundary.line.term
    boundary.fits written).symm

private def declaredEndpoint (side : Bool) :
    SurfaceAt scope (.pull ambient.expected.form (endpointSite context side)) :=
  match side with
  | false => boundary.low
  | true => boundary.high

private theorem declaredEndpoint_exact (side : Bool) :
    (ParameterDecorated.selectPathEndpoint (declaredEndpoints boundary) boundary.line.term side).inferredMember =
      (SurfaceReading.ofDecorated (declaredEndpoint boundary side).term).inferredMember := by
  cases side
  · change InferredMember.mk _ _ (.pull boundary.line.term.read.formation (endpointSite context false)) =
      InferredMember.mk _ boundary.low.member boundary.low.term.read.formation
    rw [boundary.line.formation, boundary.low.formation]
    rfl
  · change InferredMember.mk _ _ (.pull boundary.line.term.read.formation (endpointSite context true)) =
      InferredMember.mk _ boundary.high.member boundary.high.term.read.formation
    rw [boundary.line.formation, boundary.high.formation]
    rfl

/-- At a written endpoint the same application compiles to the
independently re-ascribed endpoint term. Its conversion is the one
already selected by the boundary check. -/
def CutSource.principalDeclaredEndpoint
    (familyAt : Forms host scope.dimension decls.dimensionExtension family ambient)
    (lowerAt : Derives host lower low) (upperAt : Derives host upper high)
    (bodyAt : Derives host body lineRead)
    (position : Dimension scope.dimensionCount) (side : Bool)
    (atEnd : Geometry.AtEndpoint (WrittenPosition.ofScoped scope position) side)
    {endpointCode : Expr .formation count scope.dimensionCount}
    (endpointAt : Forms host scope decls endpointCode
      ⟨⟨_, .pull ambient.expected.form (endpointSite context side)⟩, none⟩) :
    PrincipalComputation host (.pathApply (.pathAt family lower upper body) position)
      (.ascribeBuilt endpointCode (if side then upper else lower)) := by
  let after := SurfaceReading.ofDecorated (declaredEndpoint boundary side).term
  have target : Derives host (.ascribeBuilt endpointCode (if side then upper else lower)) after := by
    cases side
    · exact .ascribeBuilt endpointAt lowerAt boundary.lowChecked
    · exact .ascribeBuilt endpointAt upperAt boundary.highChecked
  refine ⟨declaredRedex boundary position, after,
    .pathApply (.pathAt familyAt lowerAt upperAt bodyAt boundary) (declaredRedex_selected boundary position),
    target, ?_⟩
  exact (ParameterDecorated.declaredPathEndpoint_exact (declaredEndpoints boundary) boundary.line.term
    boundary.fits (WrittenPosition.ofScoped scope position) side atEnd).symm.trans
      (declaredEndpoint_exact boundary side)

/-- The two real reducts of a Path beta/endpoint fork have the same
cut-free native reading, even when their rule trees differ. -/
def CutSource.joinDeclaredPathEndpoint
    (familyAt : Forms host scope.dimension decls.dimensionExtension family ambient)
    (lowerAt : Derives host lower low) (upperAt : Derives host upper high)
    (bodyAt : Derives host body lineRead)
    (position : Dimension scope.dimensionCount) (side : Bool)
    (atEnd : Geometry.AtEndpoint (WrittenPosition.ofScoped scope position) side)
    {endpointCode : Expr .formation count scope.dimensionCount}
    (endpointAt : Forms host scope decls endpointCode
      ⟨⟨_, .pull ambient.expected.form (endpointSite context side)⟩, none⟩) :
    PrincipalComputation host
      (.cut (SubstitutionContext.singleDimension decls position) (.ascribeBuilt family body))
      (.ascribeBuilt endpointCode (if side then upper else lower)) :=
  CutBoundary.PrincipalComputation.joinReadings
    (principalDeclaredPath boundary familyAt lowerAt upperAt bodyAt position)
    (principalDeclaredEndpoint boundary familyAt lowerAt upperAt bodyAt position side atEnd endpointAt)

end DeclaredPath

namespace PrincipalPathExample

open PresheafNat (terminal fibrantNat)
open Russell.UATransport (intervalEndpoint)

private abbrev exampleScope := Telescope.dimension (Telescope.empty terminal)
private def declarations := VariableDeclarations.default exampleScope

private def numeralAt (context : Presheaf.{0}) : Small context :=
  (fibrantNat.reindex ⟨fun _ => (), fun _ _ => rfl⟩)

private def readNumeral (scope : Telescope context count) (n : Nat) : SurfaceReading scope :=
  let numeral : Section fibrantNat := ⟨⟨fun site => ⟨site, n⟩, fun _ _ => rfl⟩, fun _ => rfl⟩
  let value : Section (numeralAt context) := numeral.pull ⟨fun _ => (), fun _ _ => rfl⟩
  .ofDecorated (.given (.given (numeralAt context)) value)

private def exampleHost : Host where
  lexical := {
    conversions := ⟨fun _ _ => none⟩
    typeName _ _ := none
    termName scope label := some (readNumeral scope label)
    pathHead _ := none
    pathBoundary _ := none
    glueBoundary _ := none
    kanBoundary _ _ := none
  }
  name _ _ := none
  meaning _ _ _ := none
  extension {_} {_} _ {_} {_} _ _ := none

private def position : Dimension exampleScope.dimensionCount := .literal (0 : Fin 1) false
private def body : CutSource exampleScope.dimension declarations.dimensionExtension := .name 7
private def redex : CutSource exampleScope declarations := .pathApply (.pathAbstract body) position
private def reduct : CutSource exampleScope declarations :=
  .cut (SubstitutionContext.singleDimension declarations position) body

private def chosen : PrincipalComputation exampleHost redex reduct :=
  CutSource.principalPath (body := body) (bodyRead := readNumeral exampleScope.dimension 7) (CutSource.Derives.name rfl) position

theorem signedPosition :
    (scopedPosition exampleScope position).apply (d := 0) ((), intervalEndpoint false) = intervalEndpoint true := by
  apply Quot.sound
  intro index value
  rfl

/-- The actual application and explicit dimension cut both compile.
The source coordinate is reversed and the target reads the numeral 7. -/
theorem signedPathCompiles :
    (∃ first next : ParameterSurface exampleScope,
      CutSource.compile exampleHost redex = some first ∧ CutSource.compile exampleHost reduct = some next ∧
      first.CutFreeSyntax ∧ next.CutFreeSyntax ∧
      ∀ receiver, first.infer receiver = some chosen.after.inferredMember ∧
        next.infer receiver = some chosen.after.inferredMember) ∧
    (chosen.after.member.member.apply (d := 0) ((), intervalEndpoint false)).2 = (7 : Nat) := by
  obtain ⟨first, next, sourceAt, targetAt, firstFree, nextFree, same, _, _⟩ := chosen.compiles
  exact ⟨⟨first, next, sourceAt, targetAt, firstFree, nextFree, same⟩, rfl⟩

end PrincipalPathExample

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct
