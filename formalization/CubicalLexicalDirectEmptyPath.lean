import CubicalLexicalDirectCanonicalSource

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open ScheduledRussellProducts (Small)
open CutBoundary (PrincipalComputation)
open SimpleFunctions (ReductionJoin ReductionPath)

abbrev EmptyCubeContext (context : Presheaf.{0}) : Prop :=
  ∀ {d}, context.At d → False

variable {context : Presheaf.{0}} {scope : Telescope context count}
variable {decls : VariableDeclarations scope} {host : Host}

/-- The empty system is a section of any fixed formed native type over a
pointwise empty context. Its construction needs no registry entry. -/
def emptySystem {type : Small context} (empty : EmptyCubeContext context) : Section type :=
  ⟨⟨fun site => (empty site).elim, fun site _ => (empty site).elim⟩, fun site => (empty site).elim⟩

theorem empty_sections_equal {type : Small context} (empty : EmptyCubeContext context)
    (left right : Section type) : left = right :=
  section_eq_of_member (Map.equal_of_apply_eq (fun site => (empty site).elim))

def inferredExpected (read : InferredMember context) : ExpectedType context :=
  ⟨read.type, read.formation⟩

/-- Exact formation is retained: a host may distinguish different
formation trees even when both turn into singleton section spaces. -/
theorem inferredMembers_equal_of_empty {first next : InferredMember context}
    (empty : EmptyCubeContext context) (same : inferredExpected first = inferredExpected next) : first = next := by
  cases first with
  | mk firstType firstSection firstFormation =>
    cases next with
    | mk nextType nextSection nextFormation =>
      cases same
      exact congrArg (fun member => InferredMember.mk _ member firstFormation)
        (empty_sections_equal empty firstSection nextSection)

def empty_face_computation {first next : CutSource scope decls} {left right : SurfaceReading scope}
    (empty : EmptyCubeContext context) (firstAt : Derives host first left) (nextAt : Derives host next right)
    (same : inferredExpected left.inferredMember = inferredExpected right.inferredMember) :
    PrincipalComputation host first next :=
  ⟨left, right, firstAt, nextAt, inferredMembers_equal_of_empty empty same⟩

/-- The empty-face equation is valid under every existing term context
through checked contextual equality. -/
theorem ContextualEquality.empty_face {first next : CutSource scope decls} {left right : SurfaceReading scope}
    (empty : EmptyCubeContext context) (firstAt : Derives host first left) (nextAt : Derives host next right)
    (same : inferredExpected left.inferredMember = inferredExpected right.inferredMember) :
    ContextualEquality host first next :=
  .principal (empty_face_computation empty firstAt nextAt same)

/-- Add just the typed empty-face equations to the original canonical
roots. Formations and both checking derivations belong to the rule. -/
inductive EmptyFaceRoot (host : Host) : {context : Presheaf.{0}} → {count : Nat} →
    {scope : Telescope context count} → {decls : VariableDeclarations scope} →
    CutSource scope decls → CutSource scope decls → Prop
  | equation {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} {first next : CutSource scope decls}
      {left right : SurfaceReading scope} (empty : EmptyCubeContext context)
      (firstAt : Derives host first left) (nextAt : Derives host next right)
      (same : inferredExpected left.inferredMember = inferredExpected right.inferredMember) :
      EmptyFaceRoot host first next

def canonicalWithEmptyEquations (host : Host) : RootRelation :=
  ⟨fun first next => (canonicalSourceRules host).moves first next ∨ EmptyFaceRoot host first next⟩

theorem canonicalWithEmptyEquations_sound (host : Host) : RootSound (canonicalWithEmptyEquations host) host := by
  intro _ _ _ _ _ _ step
  rcases step with prior | equation
  · exact canonicalOrdinaryRules_sound host writtenFormationRank prior
  · cases equation with
    | equation empty firstAt nextAt same => exact ContextualEquality.empty_face empty firstAt nextAt same

/-- Finite zigzags of the canonical steps and the checked empty-face
rule, closed under the existing actual typed term contexts. -/
def EmptyFaceConversion (host : Host) (first next : CutSource scope decls) : Prop :=
  ReductionPath (fun before after =>
    ContextStep (canonicalWithEmptyEquations host) before after ∨
      ContextStep (canonicalWithEmptyEquations host) after before) first next

theorem EmptyFaceConversion.symm {first next : CutSource scope decls}
    (equal : EmptyFaceConversion host first next) : EmptyFaceConversion host next first := by
  induction equal with
  | refl written => exact .refl written
  | more edge _ ih =>
    exact ih.trans (ReductionPath.single (Or.symm edge))

theorem EmptyFaceConversion.toEquality {first next : CutSource scope decls}
    (equal : EmptyFaceConversion host first next) : ContextualEquality host first next := by
  induction equal with
  | refl written => exact .refl written
  | more edge _ ih =>
    rcases edge with forward | backward
    · exact .trans (forward.toEquality (canonicalWithEmptyEquations_sound host)) ih
    · exact .trans (.symm (backward.toEquality (canonicalWithEmptyEquations_sound host))) ih

/-- The quotient is by the generated written rules rather than by all
pairs that the host happens to interpret alike. -/
def checkedSourceSetoid (host : Host) (scope : Telescope context count) (decls : VariableDeclarations scope) :
    Setoid (CutSource scope decls) where
  r := EmptyFaceConversion host
  iseqv := ⟨fun written => .refl written, fun equal => equal.symm, fun first next => first.trans next⟩

def checkedSourceObserve (host : Host) :
    Quotient (checkedSourceSetoid host scope decls) → Option (InferredMember context) :=
  Quotient.lift (observe host) (fun _ _ equality => equality.toEquality.observe_eq)

theorem checkedSource_empty_face {first next : CutSource scope decls} {left right : SurfaceReading scope}
    (empty : EmptyCubeContext context) (firstAt : Derives host first left) (nextAt : Derives host next right)
    (same : inferredExpected left.inferredMember = inferredExpected right.inferredMember) :
    Quotient.mk (checkedSourceSetoid host scope decls) first =
      Quotient.mk (checkedSourceSetoid host scope decls) next :=
  Quotient.sound (.single (.inl (.root (.inr (.equation empty firstAt nextAt same)))))

theorem EmptyFaceConversion.lift {newContext : Presheaf.{0}} {newCount : Nat}
    {newScope : Telescope newContext newCount} {newDecls : VariableDeclarations newScope}
    {first next : CutSource scope decls}
    (fill : CutSource scope decls → CutSource newScope newDecls)
    (lifts : ∀ {old next}, ContextStep (canonicalWithEmptyEquations host) old next →
      ContextStep (canonicalWithEmptyEquations host) (fill old) (fill next))
    (equal : EmptyFaceConversion host first next) :
    EmptyFaceConversion host (fill first) (fill next) :=
  ReductionPath.lift fill (fun step => .single (step.imp lifts lifts)) equal

def checkedSourceContext {newContext : Presheaf.{0}} {newCount : Nat}
    {newScope : Telescope newContext newCount} {newDecls : VariableDeclarations newScope}
    (fill : CutSource scope decls → CutSource newScope newDecls)
    (lifts : ∀ {old next}, ContextStep (canonicalWithEmptyEquations host) old next →
      ContextStep (canonicalWithEmptyEquations host) (fill old) (fill next)) :
    Quotient (checkedSourceSetoid host scope decls) → Quotient (checkedSourceSetoid host newScope newDecls) :=
  Quotient.lift (fun written => Quotient.mk (checkedSourceSetoid host newScope newDecls) (fill written))
    (fun _ _ equal => Quotient.sound (equal.lift fill lifts))

private theorem ContextStep.intoEmptyFaceEquations {before after : CutSource scope decls}
    (step : ContextStep (canonicalSourceRules host) before after) :
    ContextStep (canonicalWithEmptyEquations host) before after := by
  induction step with
  | root move => exact .root (.inl move)
  | ascribeBuilt type _ ih => exact .ascribeBuilt type ih
  | ascribeBuiltCode code _ ih => exact .ascribeBuiltCode code ih
  | cut ctx _ ih => exact .cut ctx ih
  | lambda head _ ih => exact .lambda head ih
  | applyFn arg _ ih => exact .applyFn arg ih
  | applyArg fn _ ih => exact .applyArg fn ih
  | pairLeft head tail right _ ih => exact .pairLeft head tail right ih
  | pairRight head tail left _ ih => exact .pairRight head tail left ih
  | first _ ih => exact .first ih
  | second _ ih => exact .second ih
  | pathAbstract _ ih => exact .pathAbstract ih
  | pathLower family upper body _ ih => exact .pathLower family upper body ih
  | pathUpper family lower body _ ih => exact .pathUpper family lower body ih
  | pathBody family lower upper _ ih => exact .pathBody family lower upper ih
  | pathApply position _ ih => exact .pathApply position ih
  | glueBase formed part _ ih => exact .glueBase formed part ih
  | gluePart formed base _ ih => exact .gluePart formed base ih
  | unglue _ ih => exact .unglue ih
  | composeCap family guards walls _ ih => exact .composeCap family guards walls ih
  | composeWall family cap guards index _ others ih => exact .composeWall family cap guards index ih others

private theorem principalFork_exact {source first next : CutSource scope decls}
    (step : PrincipalRoot host source first) (other : PrincipalRoot host source next) :
    Nonempty (PrincipalComputation host first next) := by
  obtain ⟨left⟩ := step.exact
  obtain ⟨right⟩ := other.exact
  exact ⟨left.joinReadings right⟩

section DeclaredPath

open BoundSides (Dimension)

variable {family : Expr .formation count (scope.dimensionCount + 1)}
variable {lower upper : CutSource scope decls}
variable {body : CutSource scope.dimension decls.dimensionExtension}
variable {position : Dimension scope.dimensionCount}
variable {left right : CutSource scope decls}

/-- In the only residual declared-Path peak, the zero-branch face rule
itself equates the two choices at their common exact formation. -/
theorem declaredPath_root_join_or_emptyEquation
    (first : PrincipalRoot host (.pathApply (.pathAt family lower upper body) position) left)
    (next : PrincipalRoot host (.pathApply (.pathAt family lower upper body) position) right) :
    ReductionJoin (ContextStep (canonicalSourceRules host)) left right ∨ EmptyFaceRoot host left right := by
  rcases first.canonicalSource_sameRoot_cases next with joined | pending
  · exact .inl joined
  · change OppositeEndpointPeak scope position lower upper left right at pending
    obtain ⟨fork⟩ := principalFork_exact first next
    exact .inr (.equation pending.pointwiseEmpty fork.sourceAt fork.targetAt (congrArg inferredExpected fork.reads))

/-- All declared-Path principal root pairs join allowing the source
empty-face equation, including its occurrence in typed contexts. -/
theorem declaredPath_root_join_with_emptyEquations
    (first : PrincipalRoot host (.pathApply (.pathAt family lower upper body) position) left)
    (next : PrincipalRoot host (.pathApply (.pathAt family lower upper body) position) right) :
    ReductionJoin (ContextStep (canonicalWithEmptyEquations host)) left right := by
  rcases declaredPath_root_join_or_emptyEquation first next with joined | zero
  · exact joined.map id (fun move => move.intoEmptyFaceEquations)
  · exact ⟨right, .single (.root (.inr zero)), .refl right⟩

theorem declaredPath_root_quotient_eq
    (first : PrincipalRoot host (.pathApply (.pathAt family lower upper body) position) left)
    (next : PrincipalRoot host (.pathApply (.pathAt family lower upper body) position) right) :
    Quotient.mk (checkedSourceSetoid host scope decls) left =
      Quotient.mk (checkedSourceSetoid host scope decls) right := by
  obtain ⟨common, toCommon, fromRight⟩ := declaredPath_root_join_with_emptyEquations first next
  have quotientLeft : EmptyFaceConversion host left common :=
    toCommon.lift id (fun edge => .single (.inl edge))
  have quotientRight : EmptyFaceConversion host right common :=
    fromRight.lift id (fun edge => .single (.inl edge))
  exact Quotient.sound (quotientLeft.trans quotientRight.symm)

end DeclaredPath

/-- Add the typed zero-branch system as a terminal *result* form.
The original written term grammar and its checker are embedded unchanged. -/
inductive EmptySystemResult (scope : Telescope context count) (decls : VariableDeclarations scope) where
  | written (term : CutSource scope decls)
  | zero (formed : ExpectedType context) (empty : EmptyCubeContext context)

def EmptySystemResult.observe (host : Host) :
    EmptySystemResult scope decls → Option (InferredMember context)
  | .written term => CutSource.observe host term
  | .zero formed empty => some ⟨formed.type, emptySystem empty, formed.form⟩

def EmptySystemResult.compile (host : Host) :
    EmptySystemResult scope decls → Option (ParameterSurface scope)
  | .written term => CutSource.compile host term
  | .zero formed empty => some (.decorated (.given formed.form (emptySystem empty)))

/-- The zero-branch form produces a cut-free certificate with literal
formation under every receiving registry. -/
theorem EmptySystemResult.compile_exact (host : Host) (result : EmptySystemResult scope decls)
    (registry : Conversions) :
    (result.compile host).bind (ParameterSurface.infer registry) = result.observe host := by
  cases result with
  | written term =>
    change (CutSource.compile host term).bind (ParameterSurface.infer registry) = CutSource.observe host term
    rw [← observe_exact]
    unfold CutSource.compile
    cases eliminate host term <;> rfl
  | zero formed empty => rfl

/-- This directed presentation closes a whole checked result with []. As
with the CCHM empty system, the result retains its stated formation. -/
inductive EmptySystemResult.Step (host : Host) : EmptySystemResult scope decls → EmptySystemResult scope decls → Prop
  | written {first next : CutSource scope decls} :
      ContextStep (canonicalSourceRules host) first next → Step host (.written first) (.written next)
  | discharge {term : CutSource scope decls} {read : SurfaceReading scope} :
      (empty : EmptyCubeContext context) → Derives host term read →
        Step host (.written term) (.zero (inferredExpected read.inferredMember) empty)

theorem EmptySystemResult.Step.observe_eq {first next : EmptySystemResult scope decls}
    (step : Step host first next) : first.observe host = next.observe host := by
  cases step with
  | written edge =>
    exact (edge.toEquality (canonicalOrdinaryRules_sound host writtenFormationRank)).observe_eq
  | discharge empty checked =>
    rw [EmptySystemResult.observe, ← observe_exact, checked.accepts, Option.map_some, EmptySystemResult.observe]
    exact congrArg some (inferredMembers_equal_of_empty empty rfl)

private theorem EmptySystemResult.zero_accessible (host : Host) (formed : ExpectedType context)
    (empty : EmptyCubeContext context) :
    Acc (fun next before : EmptySystemResult scope decls => Step host before next) (.zero formed empty) :=
  .intro _ (fun _ step => nomatch step)

private theorem EmptySystemResult.written_accessible (host : Host) {term : CutSource scope decls}
    (acc : Acc (fun next before : CutSource scope decls => ContextStep (canonicalSourceRules host) before next) term) :
    Acc (fun next before : EmptySystemResult scope decls => Step host before next) (.written term) := by
  induction acc with
  | intro source _ ih =>
    refine .intro _ (fun next step => ?_)
    cases step with
    | written step => exact ih _ step
    | discharge empty _ => exact zero_accessible host _ empty

/-- The known four-component order handles written steps. A zero-branch
result has no steps, so the discharge cannot restart the reduction. -/
theorem EmptySystemResult.stronglyNormalizing (host : Host) :
    WellFounded (fun next before : EmptySystemResult scope decls => Step host before next) := by
  constructor
  intro result
  cases result with
  | written term =>
    exact written_accessible host ((canonicalOrdinaryRules_stronglyNormalizing host writtenFormationRank).apply term)
  | zero formed empty => exact zero_accessible host formed empty

/-- A declared-Path peak now has a literal common result, over any
context. In the empty-context case it is [] at the checked formation. -/
theorem declaredPath_root_join_with_emptyResult
    {family : Expr .formation count (scope.dimensionCount + 1)}
    {lower upper : CutSource scope decls}
    {body : CutSource scope.dimension decls.dimensionExtension}
    {position : BoundSides.Dimension scope.dimensionCount} {left right : CutSource scope decls}
    (first : PrincipalRoot host (.pathApply (.pathAt family lower upper body) position) left)
    (next : PrincipalRoot host (.pathApply (.pathAt family lower upper body) position) right) :
    ReductionJoin (EmptySystemResult.Step host) (.written left) (.written right) := by
  rcases declaredPath_root_join_or_emptyEquation first next with joined | zero
  · exact joined.map EmptySystemResult.written (fun move => .written move)
  · cases zero with
    | equation empty firstAt nextAt same =>
      refine ⟨.zero _ empty, .single (.discharge empty firstAt), ?_⟩
      rw [same]
      exact .single (.discharge empty nextAt)

section Passive

/-- The written name is observable even when the entire context is
empty; annotations can change but cannot change the name they wrap. -/
inductive PassiveName (label : Nat) : CutSource scope decls → Prop
  | name : PassiveName label (.name label)
  | ascribe (code) : PassiveName label (.ascribeBuilt code (.name label))

private theorem name_canonical_terminal (label : Nat) (term : CutSource scope decls)
    (step : ContextStep (canonicalSourceRules host) (.name label) term) : False := by
  cases step with
  | root source =>
    rcases source with (((principal | repair) | identity) | alias) | script
    · rcases principal with step | fusion
      · cases step
      · cases fusion
    · cases repair with
      | toEndpoint fork _ => cases fork.betaShape
      | toBeta fork _ =>
        obtain ⟨_, _, shape⟩ := fork.endpointShape
        cases shape
    · cases identity
    · cases alias
    · cases script

private theorem ascribed_name_canonical_descendant (label : Nat) (type : Expr .formation count scope.dimensionCount)
    {term : CutSource scope decls}
    (step : ContextStep (canonicalSourceRules host) (.ascribeBuilt type (.name label)) term) :
    PassiveName label term := by
  cases step with
  | root source =>
    rcases source with (((principal | repair) | identity) | alias) | script
    · rcases principal with step | fusion
      · cases step
      · cases fusion
    · cases repair with
      | toEndpoint fork _ => cases fork.betaShape
      | toBeta fork strict =>
        have weight := reductionWeight_pos (.ascribeBuilt fork.family fork.line)
        rw [fork.betaShape] at strict
        simp only [reductionWeight] at weight strict
        have line := reductionWeight_pos fork.line
        omega
    · cases identity
      exact .name
    · cases alias
      exact .ascribe _
    · cases script
  | ascribeBuilt _ inner => exact (name_canonical_terminal label _ inner).elim

theorem PassiveName.preserved {before after : CutSource scope decls}
    (initial : PassiveName label before) (path : ContextSteps (canonicalSourceRules host) before after) :
    PassiveName label after := by
  induction path with
  | refl => exact initial
  | more edge _ later =>
    cases initial with
    | name => exact (name_canonical_terminal label _ edge).elim
    | ascribe type => exact later (ascribed_name_canonical_descendant label type edge)

theorem PassiveName.label_unique {term : CutSource scope decls}
    (first : PassiveName left term) (next : PassiveName right term) : left = right := by
  cases first <;> cases next <;> rfl

theorem ascribed_names_do_not_join (distinct : left ≠ right)
    (leftType rightType : Expr .formation count scope.dimensionCount) :
    ¬ ReductionJoin (ContextStep (canonicalSourceRules host))
      (CutSource.ascribeBuilt (decls := decls) leftType (.name left)) (.ascribeBuilt rightType (.name right)) := by
  rintro ⟨common, fromLeft, fromRight⟩
  exact distinct ((PassiveName.ascribe leftType).preserved fromLeft |>.label_unique
    ((PassiveName.ascribe rightType).preserved fromRight))

end Passive

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.EmptyPathExample

open BoundSides (Dimension)
open CutSource (EmptyCubeContext canonicalSourceRules emptySystem endpointSite_eq_of_pointwiseEmpty PrincipalRoot)
open DependentPaths (BoundaryMatches endpointSite)
open PresheafNat (terminal fibrantNat)
open Russell.UATransport (intervalProduct)
open PathConfluenceObstruction (classicalBoundary eqIso registry)
open SimpleFunctions (ReductionJoin)

private def falseFace : Face terminal where
  holds _ := False
  stable impossible _ := impossible.elim

private abbrev base := falseFace.context
private abbrev root := Telescope.face (Telescope.empty terminal) falseFace
private def declarations := VariableDeclarations.default root
private theorem noSite : EmptyCubeContext base := fun site => site.property

private def terminalMap (context : Presheaf.{0}) : Map context terminal :=
  ⟨fun _ => (), fun _ _ => rfl⟩

private def natAt (context : Presheaf.{0}) : ExpectedType context :=
  ⟨fibrantNat.reindex (terminalMap context), .pull (.given fibrantNat) (terminalMap context)⟩

private abbrev lineType := natAt (intervalProduct base)
private def lineInfo : Lexical.TypeReading (intervalProduct base) := ⟨lineType, none⟩
private def endType (side : Bool) : ExpectedType base :=
  ⟨_, .pull lineType.form (endpointSite base side)⟩

private theorem sameEnd (side : Bool) : endType false = endType side :=
  congrArg (fun map => (⟨_, .pull lineType.form map⟩ : ExpectedType base)) (endpointSite_eq_of_pointwiseEmpty noSite false side)

private def endpointRead : SurfaceReading root :=
  .ofDecorated (.given (endType false).form (emptySystem noSite))

private def numeral (context : Presheaf.{0}) (label : Nat) : Section (natAt context).type :=
  ⟨⟨fun site => ⟨site, label⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

private def lineRead : SurfaceReading root.dimension :=
  .ofDecorated (.given lineType.form (numeral (intervalProduct base) 9))

private noncomputable def typeName {context : Presheaf.{0}} {count : Nat}
    (_ : Telescope context count) (label : Nat) : Option (ExpectedType context) := by
  classical
  exact if label = 0 then some (natAt context)
    else if same : context = base then
      if label = 1 then some (same.symm ▸ endType false) else none
    else none

private noncomputable def termName {context : Presheaf.{0}} {count : Nat}
    (scope : Telescope context count) (label : Nat) : Option (SurfaceReading scope) := by
  classical
  exact if label = 9 then some (.ofDecorated (.given (natAt context).form (numeral context label)))
    else if same : context = base then
      let goal : ExpectedType context := same.symm ▸ endType false
      let empty : EmptyCubeContext context := same.symm ▸ noSite
      some (.ofDecorated (.given goal.form (emptySystem empty)))
    else none

private noncomputable def host : Host where
  lexical := {
    conversions := registry
    typeName := typeName
    termName := termName
    pathHead _ := none
    pathBoundary family := some (classicalBoundary family)
    glueBoundary _ := none
    kanBoundary _ _ := none }
  name _ _ := none
  meaning _ _ _ := none
  extension {_} {_} _ {_} {_} _ _ := none

private def checked {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
    (reading : SurfaceReading scope) (expected : ExpectedType context) (same : reading.type = expected.type) :
    SurfaceAt scope expected.form :=
  ⟨_, .convert expected.form (eqIso same) reading.term, rfl⟩

private theorem checked_exact {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
    (reading : SurfaceReading scope) (expected : ExpectedType context) (same : reading.type = expected.type) :
    reading.coerce registry expected.form = some (checked reading expected same) := by
  apply (reading.coerce_exact registry expected.form _).mpr
  refine ⟨eqIso same, ?_, rfl⟩
  classical
  change (if equal : reading.type = expected.type then some (eqIso equal) else none) = _
  rw [dite_eq_left same]

private def endpoint (side : Bool) : SurfaceAt root (endType side).form :=
  checked endpointRead (endType side) (congrArg ExpectedType.type (sameEnd side))

private def checkedLine : SurfaceAt root.dimension lineType.form := checked lineRead lineType rfl

private noncomputable def boundary :
    CutBoundary.PathPremises host.lexical lineType.form endpointRead endpointRead lineRead := by
  refine ⟨endpoint false, endpoint true, checkedLine,
    checked_exact endpointRead (endType false) (congrArg ExpectedType.type (sameEnd false)),
    checked_exact endpointRead (endType true) (congrArg ExpectedType.type (sameEnd true)),
    checked_exact lineRead lineType rfl, classicalBoundary lineType.type, rfl, ?_⟩
  intro side
  apply Map.equal_of_apply_eq
  intro d site
  exact (noSite site).elim

private def lineCode : Expr .formation 0 root.dimension.dimensionCount := .name 0
private def endCode : Expr .formation 0 root.dimensionCount := .name 1
private def position : Dimension root.dimensionCount := .bottom
private def written : CutSource root declarations :=
  .pathApply (.pathAt lineCode (.name 7) (.name 8) (.name 9)) position
private def lower : CutSource root declarations := .ascribeBuilt endCode (.name 7)
private def upper : CutSource root declarations := .ascribeBuilt endCode (.name 8)

private theorem lineAt : Forms host root.dimension declarations.dimensionExtension lineCode lineInfo := .typeName rfl

private theorem endAt (side : Bool) : Forms host root declarations endCode ⟨endType side, none⟩ := by
  apply Forms.typeName
  change typeName root 1 = some (endType side)
  simpa [typeName] using congrArg some (sameEnd side)

private theorem lowAt : CutSource.Derives host (scope := root) (decls := declarations) (.name 7) endpointRead := by
  apply CutSource.Derives.name
  change termName root 7 = some endpointRead
  simp [termName, endpointRead]

private theorem highAt : CutSource.Derives host (scope := root) (decls := declarations) (.name 8) endpointRead := by
  apply CutSource.Derives.name
  change termName root 8 = some endpointRead
  simp [termName, endpointRead]

private theorem bothEnds (side : Bool) : Geometry.AtEndpoint (WrittenPosition.ofScoped root position) side :=
  ParameterRaw.EndpointGeometry.at_both_in_empty_context noSite _ side

private theorem lowerStep : PrincipalRoot host written lower :=
  .endpoint lineAt lowAt highAt (.name rfl) boundary position false (bothEnds false) (endAt false)

private theorem upperStep : PrincipalRoot host written upper :=
  .endpoint lineAt lowAt highAt (.name rfl) boundary position true (bothEnds true) (endAt true)

/-- Both opposite endpoint branches check over the literal false face.
Exact reading (and hence checked contextual equality) already holds,
while the canonical directed relation cannot change either name. -/
theorem checked_empty_face_nonjoin :
    PrincipalRoot host written lower ∧ PrincipalRoot host written upper ∧
      CutSource.observe host lower = CutSource.observe host upper ∧
      ¬ ReductionJoin (CutSource.ContextStep (canonicalSourceRules host)) lower upper := by
  refine ⟨lowerStep, upperStep, lowerStep.toEquality.observe_eq.symm.trans upperStep.toEquality.observe_eq, ?_⟩
  exact CutSource.ascribed_names_do_not_join (by decide) endCode endCode

theorem checked_empty_face_zero_join :
    ReductionJoin (CutSource.EmptySystemResult.Step host) (.written lower) (.written upper) :=
  CutSource.declaredPath_root_join_with_emptyResult lowerStep upperStep

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.EmptyPathExample
