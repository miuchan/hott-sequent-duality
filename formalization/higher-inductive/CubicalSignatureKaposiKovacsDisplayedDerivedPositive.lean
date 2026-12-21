import CubicalSignatureKaposiKovacsDisplayedDerivedApplication

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedDerivedPositive

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term MemberAt)
open SignatureLargeFormations (Formed)
open SignatureLargeApplication (Over decodedArgument decodedArgument_at)
open SignatureLexicalTypeClosure (TypeAt TypeForm Value)
open SignatureKaposiKovacsSyntax
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe Rules fieldValue)
open SignatureKaposiKovacsDisplayedTelescope (FieldContext baseProjection fieldPrefix fieldErase field_commutes)
open SignatureKaposiKovacsDisplayedLocalCompiler (OtherCodes CodeIdentities Step evaluatedCode compileField)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode CodeWitness Locals)
open SignatureKaposiKovacsDisplayedPositive (ContextualData PositiveData)
open SignatureKaposiKovacsDisplayedRules (predicatesFor)
open SignatureKaposiKovacsDisplayedExternal (liftMap)

universe u

noncomputable section

variable {host : Host.{u}} {scope : Scope.{u}} {P : Context.{u}} (over : Map P scope.total)
  (code : Term scope.total russellUniverse.{u})

abbrev formation := TypeForm.inductiveProduct code .universeType
abbrev boundScope := scope.bind (formation code)
abbrev Origin := FieldContext (formation code) over
abbrev baseFn : Term (Origin over code) (formation code).formed.total := Term.named (fieldValue (formation code) over).value
abbrev ordinary := (PositiveData.ordinary (baseFn over code)).family
abbrev domainCoordinate := Rules.ordinaryArgument (fieldValue (formation code) over)

private def universeCode {X : Context.{u}} : Map (TypeForm.universeType (Γ := X)).formed.total russellUniverse.{u} :=
  ⟨fun point => point.2, fun _ _ => rfl⟩

variable (witness : CodeWitness (over.thenMap code.name))

private def domainElement : Map (ordinary over code).total Russell.decoded.{u}.total :=
  (domainCoordinate over code).value.thenMap (Russell.decoded.reindexFamilyMap code.name).value

private theorem domain_element_at : (domainElement over code).thenMap Russell.decoded.projection =
    (domainCoordinate over code).prior.thenMap (over.thenMap code.name) :=
  congrArg (fun map => map.thenMap code.name) (domainCoordinate over code).agrees

/-- The previous code's actual predicate determines the displayed
    argument type. The context includes the original argument, not a
    freshly supplied shape for the function's domain. -/
def domainCode : Map (ordinary over code).total russellUniverse.{u} :=
  witness.apply (domainCoordinate over code).prior (domainElement over code) (domain_element_at over code)

abbrev argumentDisplay : Formed (ordinary over code).total := .small (Russell.decodeFibrant (domainCode over code witness))

abbrev liftedBody : TypeForm (scope.decoded code).total := .universeType

abbrev BodySite := (liftedBody code).formed.projection.pullback
  ((argumentDisplay over code witness).projection.thenMap (domainCoordinate over code).value)

def bodyCodes : Map (BodySite over code witness) russellUniverse.{u} :=
  ((liftedBody code).formed.projection.pullbackForget
    ((argumentDisplay over code witness).projection.thenMap (domainCoordinate over code).value)).thenMap universeCode

abbrev bodyPredicates := predicatesFor (bodyCodes over code witness)

/-- Both the domain and codomain here are the particular values chosen
    by the original recursive displayed type compiler. -/
def data : ContextualData (baseFn over code) :=
  ⟨argumentDisplay over code witness, .large (bodyPredicates over code witness)⟩

def generated : Formed (Origin over code) := .large (data over code witness).displayed

def recipe {token : RawTerm} (read : RawTerm.code host scope token = some code) :
    Recipe host scope (.positiveProduct token .typeUniverse) (formation code) :=
  .positive read (.universeType _)

variable (other : OtherCodes host) (identities : CodeIdentities host) (locals : Locals host over)
  {token : RawTerm} (read : RawTerm.code host scope token = some code)

/-- Re-express the actual recursive positive field compilation in terms
    of the single atomic code lookup at its checked original domain. -/
theorem compile_field_exact :
    compileField other identities locals (recipe code read) =
      (evaluatedCode other locals read).map
        (fun selected => ⟨generated over code selected, locals.bind (generated over code selected) none⟩) := by
  cases found : evaluatedCode other locals read with
  | none =>
    simp only [recipe, compileField, Rules.display, SignatureKaposiKovacsDisplayedLocalCompiler.rules,
      SignatureKaposiKovacsDisplayedLocalCompiler.decoded, found, Option.map_none]
  | some selected =>
    simp only [recipe, compileField, Rules.display, SignatureKaposiKovacsDisplayedLocalCompiler.rules,
      SignatureKaposiKovacsDisplayedLocalCompiler.decoded, found, Option.map_some]
    rfl

theorem compiled_witness {step : Step (host := host) (formation code) over}
    (found : compileField other identities locals (recipe code read) = some step) :
    ∃ selected, evaluatedCode other locals read = some selected ∧
      step.family = generated over code selected := by
  rw [compile_field_exact over code other identities locals read] at found
  obtain ⟨selected, reading, same⟩ := Option.map_eq_some_iff.mp found
  exact ⟨selected, reading, (congrArg Step.family same).symm⟩

section Argument

abbrev sourceProjection := baseProjection (formation code)

abbrev sourceFunction : Term (boundScope code).total (formation code).formed.total :=
  Value.boundTerm (TypeAt.here (formation code))

theorem source_function_at : Over (formation code).formed.projection (sourceProjection code) (sourceFunction code) :=
  Value.boundTerm_over (TypeAt.here (formation code))

/-- Keep both the lexical argument actually read and the actual
    conversion to the domain of this positive product. -/
structure CheckedArgument (host : Host.{u}) (code : Term scope.total russellUniverse.{u}) (written : RawTerm) where
  lexical : Value (boundScope code).total
  checked : RawTerm.elaborate host (boundScope code) written = some lexical
  member : MemberAt ((sourceProjection code).thenMap code.name)
  converted : host.atMember (Term.named ((sourceProjection code).thenMap code.name)) lexical = some member

def checkArgument (host : Host.{u}) (written : RawTerm) : Option (CheckedArgument host code written) := do
  let actual ← (RawTerm.elaborate host (boundScope code) written).attach
  let argument ← (host.atMember (Term.named ((sourceProjection code).thenMap code.name)) actual.val).attach
  return ⟨actual.val, actual.property, argument.val, argument.property⟩

theorem argument_replay {written : RawTerm} (actual : CheckedArgument host code written) :
    checkArgument code host written = some actual := by
  unfold checkArgument
  rw [Option.attach_eq_some _ ⟨actual.lexical, actual.checked⟩]
  change ((host.atMember (Term.named ((sourceProjection code).thenMap code.name)) actual.lexical).attach.bind _) = _
  rw (config := { transparency := .default }) [Option.attach_eq_some _ ⟨actual.member, actual.converted⟩]
  cases actual
  rfl

variable {writtenArg : RawTerm} (argument : CheckedArgument host code writtenArg)

abbrev sourceArgument : Term (boundScope code).total (Russell.decodeFibrant code.name).family.total :=
  decodedArgument (sourceProjection code) code argument.member

theorem source_argument_at : Over (Russell.decodeFibrant code.name).family.projection (sourceProjection code) (sourceArgument code argument) :=
  decodedArgument_at (sourceProjection code) code argument.member

def cut : Term (boundScope code).total
    (TypeForm.universeType (Γ := (scope.decoded code).total)).formed.total :=
  SignatureLargeApplication.apply (sourceProjection code) (liftedBody code).formed
    (sourceFunction code) (source_function_at code) (sourceArgument code argument) (source_argument_at code argument)

def sourceResult : Value (boundScope code).total :=
  Value.applyAt (sourceProjection code) .universeType (sourceFunction code) (source_function_at code)
    (sourceArgument code argument) (source_argument_at code argument)

def sourceCode : Term (boundScope code).total russellUniverse.{u} :=
  (cut code argument).follow universeCode

def application (body : RawTerm) : RawTerm := .positiveApply (.variable 0) body

theorem original_elaborates : RawTerm.elaborate host (boundScope code) (application writtenArg) = some (sourceResult code argument) := by
  have originalFn : RawTerm.elaborate host (boundScope code) (.variable 0) =
    some (Value.boundVariable (TypeAt.here (formation code))) := rfl
  have exactMember := argument.converted
  unfold Host.atMember at exactMember
  obtain ⟨seen, checked, converted⟩ := Option.bind_eq_some_iff.mp exactMember
  cases seen with
  | code _ => cases converted
  | codePath _ _ => cases converted
  | member argCode member =>
    rw [application, RawTerm.elaborate, originalFn, argument.checked]
    exact (Value.positiveApply_product_iff host.identity (sourceProjection code) code .universeType
      (sourceFunction code) (source_function_at code) argument.lexical (sourceResult code argument)).mpr
      ⟨argCode, member, argument.member, checked, converted, rfl⟩

theorem code_elaborates : RawTerm.code host (boundScope code) (application writtenArg) = some (sourceCode code argument) := by
  change ((RawTerm.elaborate host (boundScope code) (application writtenArg)).bind Host.asCode) = _
  rw [original_elaborates code argument]
  rfl

end Argument

section DisplayedArgument

abbrev DisplayContext := (generated over code witness).total
abbrev erase := fieldErase (generated over code witness)

variable {writtenArg : RawTerm} (argument : CheckedArgument host code writtenArg)

private theorem prefix_exact : (erase over code witness).thenMap (sourceProjection code) =
    (generated over code witness).projection.thenMap (PositiveData.parameter (baseFn over code)) :=
  (field_commutes (generated over code witness)).symm.trans
    (congrArg ((generated over code witness).projection.thenMap) (fieldValue (formation code) over).agrees.symm)

/-- Lift the actual independently checked source argument into the
    ordinary argument space of the compiled field. -/
def argumentAtField : Map (DisplayContext over code witness) (ordinary over code).total :=
  let lift := (Russell.decodeFibrant code.name).family.reindexLift (PositiveData.parameter (baseFn over code))
  liftMap lift (generated over code witness).projection ((erase over code witness).thenMap (sourceArgument code argument).name)
    (fun point => (source_argument_at code argument ((erase over code witness).apply point)).trans
      (congrArg (fun name => name.apply point) (prefix_exact over code witness)))

theorem argument_lift_at : (argumentAtField over code witness argument).thenMap (ordinary over code).projection =
    (generated over code witness).projection := rfl

theorem argument_lift_reads :
    (argumentAtField over code witness argument).thenMap (domainCoordinate over code).value =
      (erase over code witness).thenMap (sourceArgument code argument).name := by
  apply Map.equal_of_apply_eq
  intro d point
  exact ((Russell.decodeFibrant code.name).family.reindexLift (PositiveData.parameter (baseFn over code))).lift_value
    ((generated over code witness).projection.apply point)
    ((sourceArgument code argument).name.apply ((erase over code witness).apply point))
    ((source_argument_at code argument ((erase over code witness).apply point)).trans
      (congrArg (fun name => name.apply point) (prefix_exact over code witness)))

def argumentDisplayCode : Map (DisplayContext over code witness) russellUniverse.{u} :=
  (argumentAtField over code witness argument).thenMap (domainCode over code witness)

private theorem argument_display_alignment :
    let selected := (erase over code witness).thenMap (sourceArgument code argument).name
    (selected.thenMap (Russell.decoded.reindexFamilyMap code.name).value).thenMap Russell.decoded.projection =
      (fieldPrefix (generated over code witness)).thenMap (over.thenMap code.name) := by
  have accepted : (sourceArgument code argument).name.thenMap (Russell.decodeFibrant code.name).family.projection = sourceProjection code :=
    Map.equal_of_apply_eq (source_argument_at code argument)
  exact congrArg (fun name => name.thenMap code.name)
    ((congrArg (erase over code witness).thenMap accepted).trans (field_commutes (generated over code witness)).symm)

private theorem apply_congr {E : Context.{u}} {p p' : Map E P} {m m' : Map E Russell.decoded.{u}.total}
    (parameter : p = p') (element : m = m')
    (first : m.thenMap Russell.decoded.projection = p.thenMap (over.thenMap code.name))
    (next : m'.thenMap Russell.decoded.projection = p'.thenMap (over.thenMap code.name)) :
    witness.apply p m first = witness.apply p' m' next := by
  subst p'
  subst m'
  rfl

theorem argument_display_reads :
    let selected := (erase over code witness).thenMap (sourceArgument code argument).name
    let older := fieldPrefix (generated over code witness)
    argumentDisplayCode over code witness argument =
      witness.apply older (selected.thenMap (Russell.decoded.reindexFamilyMap code.name).value)
        (argument_display_alignment over code witness argument) := by
  refine (witness.apply_substitute (argumentAtField over code witness argument) _ _ (domain_element_at over code)).symm.trans ?_
  exact apply_congr over code witness
    (congrArg (fun name => name.thenMap (fieldValue (formation code) over).prior) (argument_lift_at over code witness argument))
    (congrArg (fun name => name.thenMap (Russell.decoded.reindexFamilyMap code.name).value) (argument_lift_reads over code witness argument)) _ _

variable (supplied : MemberAt (argumentDisplayCode over code witness argument))

set_option maxHeartbeats 1000000 in
/-- Use the independently checked displayed member in the actual
    decoded domain, lifting it over the already chosen ordinary argument. -/
def displayedArgument : (data over code witness).DomainSection (generated over code witness).projection := by
  let ordinaryValue := argumentAtField over code witness argument
  let member := SignatureLexical.decodedMap ordinaryValue (domainCode over code witness)
  exact ⟨ordinaryValue, rfl, supplied.term.name.thenMap member.value,
    Map.equal_of_apply_eq fun point => (member.over (supplied.term.name.apply point)).trans
      (congrArg ordinaryValue.apply (supplied.atParameter point))⟩

def displayedFunction : (data over code witness).FunctionSection (generated over code witness).projection :=
  ⟨Map.identityMap _, rfl⟩

def applied : Map (DisplayContext over code witness) (bodyPredicates over code witness).family.total :=
  ((data over code witness).apply (displayedFunction over code witness) (displayedArgument over code witness argument supplied)).thenMap
    (((bodyPredicates over code witness).family.reindexFamilyMap (data over code witness).resultAtArgument).value)

theorem application_value :
    (argumentAtField over code witness argument).thenMap (PositiveData.underlyingApplication (baseFn over code)).name =
      (erase over code witness).thenMap (cut code argument).name := by
  apply Map.equal_of_apply_eq
  intro d point
  have observed := congrArg (fun name => name.apply point) (argument_lift_reads over code witness argument)
  let q := (erase over code witness).apply point
  have known := (source_argument_at code argument q).trans (source_function_at code q).symm
  have field : (Russell.decodeFibrant code.name).family.projection.apply
        ((domainCoordinate over code).value.apply ((argumentAtField over code witness argument).apply point)) =
      ((baseFn over code).name.apply ((generated over code witness).projection.apply point)).1 :=
    (congrArg (Russell.decodeFibrant code.name).family.projection.apply observed).trans known
  exact DependentProduct.evaluate_eq rfl observed field known

theorem applied_code_at : (applied over code witness argument supplied).thenMap
    ((bodyPredicates over code witness).family.projection.thenMap (bodyCodes over code witness)) =
      (erase over code witness).thenMap (sourceCode code argument).name := by
  have reproduced := (data over code witness).application_reads (displayedFunction over code witness)
    (displayedArgument over code witness argument supplied)
  exact congrArg (fun name => name.thenMap universeCode) (reproduced.trans (application_value over code witness argument))

/-- The next decoded declaration uses the predicate actually returned
    by the compiled positive field, at the two independently checked
    argument coordinates. -/
def checkedCode : CheckedCode host (erase over code witness) (application writtenArg) :=
  ⟨sourceCode code argument, code_elaborates code argument,
    ⟨_, bodyCodes over code witness, applied over code witness argument supplied, applied_code_at over code witness argument supplied⟩⟩

end DisplayedArgument

section CompiledField

variable {step : Step (host := host) (formation code) over}
  (found : compileField other identities locals (recipe code read) = some step)

def selectedDomain : CodeWitness (over.thenMap code.name) :=
  Classical.choose (compiled_witness over code other identities locals read found)

theorem selected_domain_exact : evaluatedCode other locals read = some (selectedDomain over code other identities locals read found) :=
  (Classical.choose_spec (compiled_witness over code other identities locals read found)).1

theorem compiled_exact : step.family = generated over code (selectedDomain over code other identities locals read found) :=
  (Classical.choose_spec (compiled_witness over code other identities locals read found)).2

variable {writtenArg : RawTerm} (argument : CheckedArgument host code writtenArg)

/-- The expected displayed argument predicate in the actual compiled
    field context. Its type comparison is recovered by compilation. -/
def compiledArgumentCode : Map step.family.total russellUniverse.{u} :=
  cast (congrArg (fun (family : Formed (Origin over code)) => Map family.total russellUniverse.{u})
      (compiled_exact over code other identities locals read found).symm)
    (argumentDisplayCode over code (selectedDomain over code other identities locals read found) argument)

private def moveCode {first next : Formed (Origin over code)} (same : first = next)
    (argumentCode : Map first.total russellUniverse.{u})
    (selected : MemberAt (cast (congrArg (fun family : Formed (Origin over code) => Map family.total russellUniverse.{u}) same) argumentCode))
    (build : MemberAt argumentCode → CheckedCode host (fieldErase first) (application writtenArg)) :
    CheckedCode host (fieldErase next) (application writtenArg) := by
  subst next
  exact build selected

def ofCompiled (supplied : MemberAt (compiledArgumentCode over code other identities locals read found argument)) :
    CheckedCode host (fieldErase step.family) (application writtenArg) :=
  moveCode over code (compiled_exact over code other identities locals read found).symm _ supplied
    (checkedCode over code (selectedDomain over code other identities locals read found) argument)

/-- Resolve the actual ordinary argument first, and ask its independent
    displayed reader to check the exact computed predicate there. -/
def runCompiled (readDisplay : ∀ checked : CheckedArgument host code writtenArg,
    Option (MemberAt (compiledArgumentCode over code other identities locals read found checked))) :
    Option (CheckedCode host (fieldErase step.family) (application writtenArg)) := do
  let checked ← checkArgument code host writtenArg
  (readDisplay checked).map (ofCompiled over code other identities locals read found checked)

theorem run_compiled_replay
    (readDisplay : ∀ checked : CheckedArgument host code writtenArg,
      Option (MemberAt (compiledArgumentCode over code other identities locals read found checked)))
    (supplied : MemberAt (compiledArgumentCode over code other identities locals read found argument))
    (requested : readDisplay argument = some supplied) :
    runCompiled over code other identities locals read found readDisplay =
      some (ofCompiled over code other identities locals read found argument supplied) := by
  unfold runCompiled
  rw [argument_replay code argument]
  change (readDisplay argument).map _ = _
  rw [requested]
  rfl

end CompiledField

end

end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedDerivedPositive
