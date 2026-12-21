import CubicalLexicalDirectReductionContexts
import CubicalLexicalDirectPrincipalPairs

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open BoundSides (Dimension)
open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)
open DependentPaths (endpointSite)
open Lexical (SubstitutionContext)
open CutBoundary (PrincipalComputation PathPremises GluePremises KanOperands KanPremises FullWall
  upperWallCut upperWallFrame fullWallTarget)

/-- The oriented principal rules of the written sequent calculus.
Each rule records the actual accepted operands, selected conversions
and boundary data that determine its reduct. -/
inductive PrincipalRoot (host : Host) : {context : Presheaf.{0}} → {count : Nat} →
    {scope : Telescope context count} → {decls : VariableDeclarations scope} →
    CutSource scope decls → CutSource scope decls → Prop
  | lambda {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} {domain : Small context} {head : Derivation context domain}
      {body : CutSource (.term scope domain) (decls.termExtension head)} {arg : CutSource scope decls}
      {bodyRead : SurfaceReading (.term scope domain)} {argRead : SurfaceReading scope} {used : SurfaceAt scope head}
      (bodyAt : Derives host body bodyRead) (argAt : Derives host arg argRead)
      (chosen : argRead.coerce host.lexical.conversions head = some used)
      (argumentCode : LexicalTerm count scope.dimensionCount) :
      PrincipalRoot host (.apply (.lambda head body) arg)
        (.cut (SubstitutionContext.singleTerm decls head argumentCode used.member) body)
  | path {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} {body : CutSource scope.dimension decls.dimensionExtension}
      {bodyRead : SurfaceReading scope.dimension} (bodyAt : Derives host body bodyRead)
      (position : Dimension scope.dimensionCount) :
      PrincipalRoot host (decls := decls) (.pathApply (.pathAbstract body) position)
        (.cut (SubstitutionContext.singleDimension decls position) body)
  | declaredPath {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} {family : Expr .formation count (scope.dimensionCount + 1)}
      {lower upper : CutSource scope decls} {body : CutSource scope.dimension decls.dimensionExtension}
      {ambient : Lexical.TypeReading (Russell.UATransport.intervalProduct context)}
      {low high : SurfaceReading scope} {lineRead : SurfaceReading scope.dimension}
      (familyAt : Forms host scope.dimension decls.dimensionExtension family ambient)
      (lowAt : Derives host lower low) (highAt : Derives host upper high) (bodyAt : Derives host body lineRead)
      (boundary : PathPremises host.lexical ambient.expected.form low high lineRead)
      (position : Dimension scope.dimensionCount) :
      PrincipalRoot host (.pathApply (.pathAt family lower upper body) position)
        (.cut (SubstitutionContext.singleDimension decls position) (.ascribeBuilt family body))
  | endpoint {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} {family : Expr .formation count (scope.dimensionCount + 1)}
      {lower upper : CutSource scope decls} {body : CutSource scope.dimension decls.dimensionExtension}
      {ambient : Lexical.TypeReading (Russell.UATransport.intervalProduct context)}
      {low high : SurfaceReading scope} {lineRead : SurfaceReading scope.dimension}
      (familyAt : Forms host scope.dimension decls.dimensionExtension family ambient)
      (lowAt : Derives host lower low) (highAt : Derives host upper high) (bodyAt : Derives host body lineRead)
      (boundary : PathPremises host.lexical ambient.expected.form low high lineRead)
      (position : Dimension scope.dimensionCount) (side : Bool)
      (atEnd : Geometry.AtEndpoint (WrittenPosition.ofScoped scope position) side)
      {endpointCode : Expr .formation count scope.dimensionCount}
      (endpointAt : Forms host scope decls endpointCode
        ⟨⟨_, .pull ambient.expected.form (endpointSite context side)⟩, none⟩) :
      PrincipalRoot host (.pathApply (.pathAt family lower upper body) position)
        (.ascribeBuilt endpointCode (if side then upper else lower))
  | first {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} {domain : Small context} {family : Small domain.family.total}
      {head : Derivation context domain} {tail : Derivation _ family} {lhs rhs : CutSource scope decls}
      (chosen : PairPremises host head tail lhs rhs) {written : Expr .formation count scope.dimensionCount}
      {metadata : Option (ExpectedType.StandardPathHead ⟨domain, head⟩)}
      (formed : Forms host scope decls written ⟨⟨domain, head⟩, metadata⟩) :
      PrincipalRoot host (.first (.pair head tail lhs rhs)) (.ascribeBuilt written lhs)
  | second {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} {domain : Small context} {family : Small domain.family.total}
      {head : Derivation context domain} {tail : Derivation _ family} {lhs rhs : CutSource scope decls}
      (chosen : PairPremises host head tail lhs rhs) {written : Expr .formation count scope.dimensionCount}
      {metadata : Option (ExpectedType.StandardPathHead ⟨_, .pull tail chosen.left.member.member⟩)}
      (formed : Forms host scope decls written ⟨⟨_, .pull tail chosen.left.member.member⟩, metadata⟩) :
      PrincipalRoot host (.second (.pair head tail lhs rhs)) (.ascribeBuilt written rhs)
  | unglue {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} {formed : DependentGlue.Formation context}
      {base : CutSource scope decls}
      {part : CutSource (.face scope formed.input.face) (decls.faceExtension formed.input.face)}
      {whole : SurfaceReading scope} {localPart : SurfaceReading (.face scope formed.input.face)}
      (boundary : GluePremises host.lexical formed whole localPart)
      {baseCode : Expr .formation count scope.dimensionCount}
      {metadata : Option (ExpectedType.StandardPathHead ⟨formed.input.base, formed.base⟩)}
      (baseType : Forms host scope decls baseCode ⟨⟨formed.input.base, formed.base⟩, metadata⟩)
      (baseAt : Derives host base whole) (partAt : Derives host part localPart) :
      PrincipalRoot host (.unglue (.glue formed base part)) (.ascribeBuilt baseCode base)
  | unglueIdentity {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} {formed : DependentGlue.Formation context}
      {base : CutSource scope decls}
      {part : CutSource (.face scope formed.input.face) (decls.faceExtension formed.input.face)}
      {whole : SurfaceAt scope formed.base} {localPart : SurfaceReading (.face scope formed.input.face)}
      (boundary : GluePremises host.lexical formed (.ofDecorated whole.term) localPart)
      (baseAt : Derives host base (.ofDecorated whole.term)) (partAt : Derives host part localPart)
      (identity : host.lexical.conversions.query whole.term.read.formation formed.base =
        some (FibrantIso.identity formed.input.base)) :
      PrincipalRoot host (.unglue (.glue formed base part)) base
  | kanFull {context : Presheaf.{0}} {count arity : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} {family : Expr .formation count (scope.dimensionCount + 1)}
      {ambient : Lexical.TypeReading (Russell.UATransport.intervalProduct context)}
      {cap : SurfaceReading scope} {capCode : CutSource scope decls} {guards : Fin arity → WrittenFace scope}
      {walls : (i : Fin arity) → CutSource (.dimension (.face scope (guards i).interpret.face))
        (decls.faceExtension (guards i).interpret.face).dimensionExtension}
      {sides : (i : Fin arity) → SurfaceReading (.dimension (.face scope (guards i).interpret.face))}
      (familyAt : Forms host scope.dimension decls.dimensionExtension family ambient)
      (capAt : Derives host capCode cap) (wallsAt : ∀ i, Derives host (walls i) (sides i))
      (boundary : KanPremises host.lexical ambient cap ⟨arity, guards, sides⟩)
      (index : Fin arity) (full : FullWall (guards index))
      {wallType : Expr .formation count (scope.dimensionCount + 1)}
      {upperType : Expr .formation count scope.dimensionCount}
      {wallMetadata : Option (ExpectedType.StandardPathHead ⟨_, .pull ambient.expected.form
        (guards index).interpret.includeInterval⟩)}
      {upperMetadata : Option (ExpectedType.StandardPathHead ⟨_, .pull ambient.expected.form (endpointSite context true)⟩)}
      (wallTypeAt : Forms host (.dimension (.face scope (guards index).interpret.face))
        (decls.faceExtension (guards index).interpret.face).dimensionExtension wallType
        ⟨⟨_, .pull ambient.expected.form (guards index).interpret.includeInterval⟩, wallMetadata⟩)
      (upperTypeAt : Forms host scope decls upperType
        ⟨⟨_, .pull ambient.expected.form (endpointSite context true)⟩, upperMetadata⟩)
      (offered : host.lexical.conversions.query
        (.pull (.pull ambient.expected.form (guards index).interpret.includeInterval)
          (upperWallCut decls (guards index) full).geometry.map)
        (.pull ambient.expected.form (endpointSite context true)) =
        some (upperWallFrame decls (guards index) full ambient.expected.type).identityIso) :
      PrincipalRoot host (.compose family capCode guards walls)
        (fullWallTarget (guards index) full (walls index) wallType upperType)

theorem PrincipalRoot.exact {host : Host} {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {first next : CutSource scope decls}
    (move : PrincipalRoot host first next) : Nonempty (PrincipalComputation host first next) := by
  cases move with
  | lambda body arg chosen argumentCode => exact ⟨principalLambda body arg chosen argumentCode⟩
  | path body position => exact ⟨principalPath body position⟩
  | declaredPath family low high body checked position =>
    exact ⟨principalDeclaredPath checked family low high body position⟩
  | endpoint family low high body checked position side atEnd endpoint =>
    exact ⟨principalDeclaredEndpoint checked family low high body position side atEnd endpoint⟩
  | first chosen formed =>
    exact ⟨⟨chosen.firstReadingOfPair, .ofDecorated chosen.left.term, chosen.derivesFirst,
      .ascribeBuilt formed chosen.firstAccepted chosen.leftSelected,
      chosen.first_exact_reading.trans (SurfaceAt.literalReading chosen.left).symm⟩⟩
  | second chosen formed =>
    exact ⟨⟨chosen.secondReadingOfPair, .ofDecorated chosen.right.term, chosen.derivesSecond,
      .ascribeBuilt formed chosen.secondAccepted chosen.rightSelected,
      chosen.second_exact_reading.trans (SurfaceAt.literalReading chosen.right).symm⟩⟩
  | unglue boundary baseType baseAt partAt => exact ⟨CutBoundary.unglueGlue boundary baseType baseAt partAt⟩
  | unglueIdentity boundary baseAt partAt identity =>
    exact ⟨CutBoundary.unglueGlueIdentity boundary baseAt partAt identity⟩
  | kanFull family cap walls checked index full wallType upperType offered =>
    exact ⟨CutBoundary.kanFullFace family cap walls checked index full wallType upperType offered⟩

theorem PrincipalRoot.toEquality {host : Host} {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {first next : CutSource scope decls}
    (move : PrincipalRoot host first next) : ContextualEquality host first next := by
  obtain ⟨checked⟩ := move.exact
  exact .principal checked

def principalRules (host : Host) : RootRelation :=
  ⟨PrincipalRoot host⟩

theorem principalRules_sound (host : Host) : RootSound (principalRules host) host := fun move =>
  PrincipalRoot.toEquality move

private theorem endpoint_reductionWeight {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} (family : Expr .formation count (scope.dimensionCount + 1))
    (lower upper : CutSource scope decls) (body : CutSource scope.dimension decls.dimensionExtension)
    (position : Dimension scope.dimensionCount) (side : Bool) (endpointCode : Expr .formation count scope.dimensionCount) :
    (ascribeBuilt endpointCode (if side then upper else lower)).reductionWeight <
      ((pathAt family lower upper body).pathApply position).reductionWeight := by
  cases side <;> simp [reductionWeight] <;> omega

theorem principalRules_decrease (host : Host) : RootDecreasing (principalRules host) := by
  intro context count scope decls first next move
  change PrincipalRoot host first next at move
  cases move
  case lambda =>
    rename_i body arg _ _
    change body.reductionWeight + 1 < body.reductionWeight + 1 + arg.reductionWeight + 1
    omega
  case path =>
    rename_i body _
    change body.reductionWeight + 1 < body.reductionWeight + 1 + 1
    omega
  case declaredPath =>
    rename_i lower upper body _ _ _ _
    have positive := reductionWeight_pos lower
    change body.reductionWeight + 1 + 1 <
      lower.reductionWeight + upper.reductionWeight + body.reductionWeight + 1 + 1
    omega
  case endpoint =>
    exact endpoint_reductionWeight _ _ _ _ _ _ _
  case kanFull =>
    exact wall_reductionWeight_add_three_lt _ _ _ _ _
  all_goals simp only [reductionWeight] <;> omega

abbrev PrincipalStep (host : Host) {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} :=
  ContextStep (principalRules host) (decls := decls)

abbrev PrincipalSteps (host : Host) {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} :=
  ContextSteps (principalRules host) (decls := decls)

theorem principalSteps_stronglyNormalizing (host : Host) {context : Presheaf.{0}}
    {scope : Telescope context count} {decls : VariableDeclarations scope} :
    WellFounded (fun next first : CutSource scope decls => PrincipalStep host first next) :=
  ContextStep.stronglyNormalizing (principalRules_decrease host)

def PrincipalNormal (host : Host) {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} (written : CutSource scope decls) : Prop :=
  ∀ next, ¬ PrincipalStep host written next

theorem principal_normal_form_exists (host : Host) {context : Presheaf.{0}}
    {scope : Telescope context count} {decls : VariableDeclarations scope} (written : CutSource scope decls) :
    ∃ result, PrincipalSteps host written result ∧ PrincipalNormal host result := by
  classical
  apply (principalSteps_stronglyNormalizing host (decls := decls)).induction written
  intro current shorter
  by_cases found : ∃ next, PrincipalStep host current next
  · obtain ⟨next, step⟩ := found
    obtain ⟨result, path, normal⟩ := shorter next step
    exact ⟨result, .more step path, normal⟩
  · exact ⟨current, .refl current, fun next step => found ⟨next, step⟩⟩

/-- Each accepted sequent reaches a principal normal form which is
still accepted and reads exactly the original native triple. -/
theorem normalize_principal_preserves {host : Host} {context : Presheaf.{0}}
    {scope : Telescope context count} {decls : VariableDeclarations scope} {written : CutSource scope decls}
    {output : ParameterSurface scope} (accepted : compile host written = some output) :
    ∃ (term : CutSource scope decls) (result : ParameterSurface scope),
      PrincipalSteps host written term ∧ PrincipalNormal host term ∧
      compile host term = some result ∧ result.CutFreeSyntax ∧
      ∀ receiver, output.infer receiver = result.infer receiver := by
  obtain ⟨term, path, normal⟩ := principal_normal_form_exists host written
  obtain ⟨result, compiles, cutFree, reads⟩ :=
    (path.toEquality (principalRules_sound host)).compile_preserves accepted
  exact ⟨term, result, path, normal, compiles, cutFree, reads⟩

/-- The exact native observation is shared by all reduction schedules. -/
theorem principalPaths_same_reading {host : Host} {context : Presheaf.{0}}
    {scope : Telescope context count} {decls : VariableDeclarations scope}
    {written first next : CutSource scope decls}
    (left : PrincipalSteps host written first) (right : PrincipalSteps host written next) :
    observe host first = observe host next :=
  (left.toEquality (principalRules_sound host)).observe_eq.symm.trans
    (right.toEquality (principalRules_sound host)).observe_eq

theorem PrincipalNormal.stuck_path {host : Host} {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {first next : CutSource scope decls}
    (normal : PrincipalNormal host first) (moves : PrincipalSteps host first next) : first = next := by
  cases moves with
  | refl => rfl
  | more move _ => exact (normal _ move).elim

namespace PrincipalScriptExample

open PresheafNat (terminal fibrantNat)
open PathConfluenceObstruction (registry eqIso)

private abbrev scope := Telescope.empty terminal
private def declarations := VariableDeclarations.default scope
private def head : Derivation terminal fibrantNat := .given fibrantNat
private abbrev typedScope := Telescope.term scope fibrantNat

private def number7 (context : Presheaf.{0}) : SurfaceReading (.empty context) :=
  let native : Section fibrantNat :=
    ⟨⟨fun point => ⟨point, (7 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩
  .ofDecorated (.given (.pull head ⟨fun _ => (), fun _ _ => rfl⟩) (native.pull ⟨fun _ => (), fun _ _ => rfl⟩))

private def value (scope : Telescope context count) : SurfaceReading scope :=
  .ofDecorated (.given (number7 context).formation (number7 context).member)

private noncomputable def host : Host where
  lexical := {
    conversions := registry
    typeName _ _ := none
    termName scope _ := some (value scope)
    pathHead _ := none
    pathBoundary _ := none
    glueBoundary _ := none
    kanBoundary _ _ := none
  }
  name _ _ := none
  meaning _ _ _ := none
  extension {_} {_} _ {_} {_} _ _ := none

private def body : CutSource typedScope (declarations.termExtension head) := .variable (0 : Fin 1)
private def argument : CutSource scope declarations := .name 7
private def source : CutSource scope declarations := .apply (.lambda head body) argument

private theorem numberType : (value scope).type = fibrantNat := by
  apply Fibrant.reindex_identity

private def used : SurfaceAt scope head :=
  ⟨_, .convert head (eqIso numberType) (value scope).term, rfl⟩

private theorem chosen : (value scope).coerce registry head = some used := by
  apply ((value scope).coerce_exact registry head used).mpr
  refine ⟨eqIso numberType, ?_, rfl⟩
  classical
  change (if equality : (value scope).type = fibrantNat then some (eqIso equality) else none) = _
  rw [dite_eq_left numberType]

private def cutAt (code : Nat) : SubstitutionContext :=
  SubstitutionContext.singleTerm declarations head (.name code) used.member

private def target (code : Nat) : CutSource scope declarations :=
  .cut (cutAt code) body

private theorem reduce (code : Nat) : PrincipalStep host source (target code) :=
  .root (PrincipalRoot.lambda (Derives.variable _ (0 : Fin 1)) (.name rfl) chosen (.name code))

private theorem text_witness (code : Nat) :
    Lexical.Checks host.lexical scope declarations (.name code) ⟨⟨_, head⟩, none⟩ used := by
  obtain ⟨iso, selected, same⟩ := ((value scope).coerce_exact registry head used).mp chosen
  rw [same]
  exact .convert (.name rfl) selected

private def VariableCutSpine : {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    {decls : VariableDeclarations scope} → CutSource scope decls → Prop
  | _, _, _, _, .variable _ => True
  | _, _, _, _, .cut _ body => VariableCutSpine body
  | _, _, _, _, _ => False

private theorem variableCutSpine_stuck {host : Host} {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {first next : CutSource scope decls}
    (move : PrincipalStep host first next) : VariableCutSpine first → False := by
  induction move with
  | root root => cases root <;> exact id
  | cut _ _ inside => exact inside
  | _ => exact id

private theorem target_normal (code : Nat) : PrincipalNormal host (target code) := by
  intro next move
  exact variableCutSpine_stuck move True.intro

private def recordedWord {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} : CutSource scope decls → Option Nat
  | .cut ctx _ =>
    if existsVariable : 0 < ctx.n then
      match ctx.written.variable ⟨0, existsVariable⟩ with
      | .name called => some called
      | _ => none
    else none
  | _ => none

/-- Two valid names for the very same argument leave different written
cut scripts. The resulting terms are terminal, and their full native
readings nevertheless agree. -/
theorem distinct_terminal_scripts :
    PrincipalStep host source (target 7) ∧ PrincipalStep host source (target 8) ∧
      PrincipalNormal host (target 7) ∧ PrincipalNormal host (target 8) ∧
      target 7 ≠ target 8 ∧ observe host (target 7) = observe host (target 8) ∧
      Lexical.Checks host.lexical scope declarations (.name 7) ⟨⟨_, head⟩, none⟩ used ∧
      Lexical.Checks host.lexical scope declarations (.name 8) ⟨⟨_, head⟩, none⟩ used := by
  refine ⟨reduce 7, reduce 8, target_normal 7, target_normal 8, ?_,
    principalPaths_same_reading (.single (reduce 7)) (.single (reduce 8)), text_witness 7, text_witness 8⟩
  intro impossible
  have words := congrArg recordedWord impossible
  change some 7 = some 8 at words
  contradiction

theorem no_literal_common_reduct :
    ¬ ∃ joined, PrincipalSteps host (target 7) joined ∧ PrincipalSteps host (target 8) joined := by
  rintro ⟨joined, left, right⟩
  exact distinct_terminal_scripts.2.2.2.2.1
    ((target_normal 7).stuck_path left |>.trans ((target_normal 8).stuck_path right).symm)

end PrincipalScriptExample

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
