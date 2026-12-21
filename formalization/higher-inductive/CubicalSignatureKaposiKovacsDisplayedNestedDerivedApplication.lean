import CubicalSignatureKaposiKovacsDisplayedOlderApplication
import CubicalSignatureKaposiKovacsDisplayedTraceSuffix

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedNestedDerivedApplication

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureLargeFormations (Formed)
open SignatureLargeApplication (Over)
open SignatureLexicalTypeClosure (TypeAt TypeForm Value)
open SignatureKaposiKovacsSyntax (Scope Host RawType RawTerm ExternalTheory)
open SignatureKaposiKovacsBinding (Fields)
open SignatureExternalProducts (Argument)
open SignatureKaposiKovacsDisplayedTelescope (DisplayedFields FieldContext basePrefix baseProjection fieldErase)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode Locals)
open SignatureKaposiKovacsDisplayedLocalCompiler (OtherCodes CodeIdentities Step compileField)
open SignatureKaposiKovacsDisplayedExternal (sourceDomain Evaluation arguments retain liftMap largeEvaluation)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe Rules ValueOver fieldValue genericValue)
open SignatureKaposiKovacsDisplayedTermApplications (Witness ordinary)
open SignatureKaposiKovacsDisplayedRules (predicatesFor)
open SignatureKaposiKovacsDisplayedOlderApplication (carryTerm carry_term_name carry_over carries_bound)

universe u

noncomputable section

section Cut

variable {host : Host.{u}} (current : Scope.{u})

/-- A successful external read retains exactly the comparison used by
the raw rule in the current signature scope. -/
structure Input (expected : Fibrant.{u+1,u} current.total) (token : Nat) where
  external : Fibrant.{u+1,u} current.base
  term : Argument external
  read : host.external.term current.base token = some ⟨external, term⟩
  compares : external.reindex current.parameters = expected

def Input.find (host : Host.{u}) (expected : Fibrant.{u+1,u} current.total) (token : Nat) :
    Option (Input (host := host) current expected token) := by
  classical
  exact match found : host.external.term current.base token with
  | none => none
  | some ⟨external, argument⟩ =>
    if agrees : external.reindex current.parameters = expected then
      some ⟨external, argument, found, agrees⟩
    else none

theorem Input.find_exact {expected : Fibrant.{u+1,u} current.total} {token}
    (input : Input (host := host) current expected token) :
    Input.find current host expected token = some input := by
  classical
  unfold find
  split
  · rename_i absent
    cases input.read.symm.trans absent
  · rename_i external term found
    have pair := Option.some.inj (found.symm.trans input.read)
    have same : external = input.external := congrArg Sigma.fst pair
    subst external
    have selected : term = input.term := eq_of_heq (Sigma.mk.inj pair).2
    subst term
    exact dite_eq_left input.compares

variable {base : Context.{u}} (domain : Fibrant.{u+1,u} base) (change : Map current.total base)
  {body : TypeForm domain.family.total} {token : Nat} (input : Input (host := host) current (domain.reindex change) token)

def originalArgument : Term current.total domain.family.total :=
  SignatureLargeApplication.externalArgument change domain
    (input.compares ▸ ExternalTheory.pullArgument current.parameters input.term)

theorem original_argument_at : Over domain.family.projection change (originalArgument current domain change input) :=
  SignatureLargeApplication.externalArgument_at change domain
    (input.compares ▸ ExternalTheory.pullArgument current.parameters input.term)

variable (function : Term current.total (Formed.product domain body.formed).total)
  (atChange : Over (Formed.product domain body.formed).projection change function)

def nativeCut : Term current.total body.formed.total :=
  SignatureLargeApplication.apply change body.formed function atChange (originalArgument current domain change input)
    (original_argument_at current domain change input)

theorem native_cut_at : Over body.formed.projection (originalArgument current domain change input).name
    (nativeCut current domain change input function atChange) :=
  SignatureLargeApplication.apply_at change body.formed function atChange (originalArgument current domain change input)
    (original_argument_at current domain change input)

def nativeValue : Value current.total :=
  Value.applyAt change body function atChange (originalArgument current domain change input)
    (original_argument_at current domain change input)

theorem native_accepted :
    host.largeApply current (.bound ⟨base, .externalProduct domain body, change⟩ function atChange) token =
      some (nativeValue current domain change input function atChange) :=
  (host.largeApply_iff current change domain body function atChange token _).mpr
    ⟨input.external, input.term, input.compares, input.read, rfl⟩

end Cut

section DisplayedCut

variable {scope : Scope.{u}} {domain : Fibrant.{u+1,u} scope.base} {Q R : Context.{u}}
  {over : Map Q scope.total} {body : Formed (scope.underExternal domain).total}
  (function : Map Q (Formed.product (sourceDomain scope domain) body).total)
  (atBase : function.thenMap (Formed.product (sourceDomain scope domain) body).projection = over)

def evaluate := largeEvaluation (domain := domain) (over := over) body function
  fun point => congrArg (fun name => name.apply point) atBase

variable (predicate : Fibrant.{u+1,u+1} (Evaluation.BodySite (domain := domain) over body))

abbrev displayProduct := (evaluate function atBase).displayProduct predicate

variable (displayed : Map R (displayProduct function atBase predicate).family.total)
  (argument : Map R (sourceDomain scope domain).family.total)
  (fits : argument.thenMap (sourceDomain scope domain).family.projection =
    displayed.thenMap ((displayProduct function atBase predicate).family.projection.thenMap over))

def liftArgument : Map R (arguments scope domain over).family.total :=
  liftMap ((sourceDomain scope domain).family.reindexLift over)
    (displayed.thenMap (displayProduct function atBase predicate).family.projection) argument
    (fun point => congrArg (fun name => name.apply point) fits)

theorem lift_argument_value :
    (liftArgument function atBase predicate displayed argument fits).thenMap (retain scope domain over).value = argument :=
  Map.equal_of_apply_eq fun point =>
    ((sourceDomain scope domain).family.reindexLift over).lift_value _ _ (congrArg (fun name => name.apply point) fits)

def applyDisplayed :
    Witness predicate.family.projection
      ((liftArgument function atBase predicate displayed argument fits).thenMap (evaluate function atBase).site) := by
  let eval := evaluate function atBase
  let localPrefix := displayed.thenMap (displayProduct function atBase predicate).family.projection
  let cut := ordinary (a := (arguments scope domain over).family.projection)
    (b := (eval.displayedBody predicate).family.projection)
    (⟨displayed, rfl⟩ : Witness (displayProduct function atBase predicate).family.projection localPrefix)
    ⟨liftArgument function atBase predicate displayed argument fits, rfl⟩
  exact ⟨cut.name.thenMap (predicate.family.reindexFamilyMap eval.site).value,
    congrArg (fun name => name.thenMap eval.site) cut.reads⟩

theorem apply_displayed_value {current : Scope.{u}} (erase : Map R current.total)
    (change : Map current.total scope.total)
    (original : Term current.total (Formed.product (sourceDomain scope domain) body).total)
    (originalAt : Over (Formed.product (sourceDomain scope domain) body).projection change original)
    {token} {host : Host.{u}} (input : Input (host := host) current ((sourceDomain scope domain).reindex change) token)
    (fnReads : displayed.thenMap ((displayProduct function atBase predicate).family.projection.thenMap function) =
      erase.thenMap original.name)
    (argReads : argument = erase.thenMap (originalArgument current (sourceDomain scope domain) change input).name) :
    ((applyDisplayed function atBase predicate displayed argument fits).name.thenMap predicate.family.projection).thenMap
      (body.projection.pullbackForget (retain scope domain over).value) =
      erase.thenMap (SignatureLargeApplication.apply change body original originalAt
        (originalArgument current (sourceDomain scope domain) change input)
        (original_argument_at current (sourceDomain scope domain) change input)).name := by
  have reads := (applyDisplayed function atBase predicate displayed argument fits).reads
  have moved := congrArg (fun name => name.thenMap (body.projection.pullbackForget (retain scope domain over).value)) reads
  refine moved.trans (Map.equal_of_apply_eq fun point => ?_)
  have readArg := congrArg (fun name => name.apply point)
    ((lift_argument_value function atBase predicate displayed argument fits).trans argReads)
  have readFn := congrArg (fun name => name.apply point) fnReads
  let nativePoint := erase.apply point
  have nativeFits := (original_argument_at current (sourceDomain scope domain) change input nativePoint).trans
    (originalAt nativePoint).symm
  have localFits :
      (sourceDomain scope domain).family.projection.apply
            ((retain scope domain over).value.apply ((liftArgument function atBase predicate displayed argument fits).apply point)) =
        (Formed.product (sourceDomain scope domain) body).projection.apply
          (function.apply ((displayed.thenMap (displayProduct function atBase predicate).family.projection).apply point)) :=
    ((congrArg (sourceDomain scope domain).family.projection.apply readArg).trans nativeFits).trans
      (congrArg (Formed.product (sourceDomain scope domain) body).projection.apply readFn).symm
  cases body with
  | small small => exact DependentProduct.evaluate_eq readFn readArg localFits nativeFits
  | large large => exact DependentProduct.evaluate_eq readFn readArg localFits nativeFits

theorem source_fits {current : Scope.{u}} (erase : Map R current.total)
    (change : Map current.total scope.total)
    (original : Term current.total (Formed.product (sourceDomain scope domain) body).total)
    (originalAt : Over (Formed.product (sourceDomain scope domain) body).projection change original)
    {token} {host : Host.{u}} (input : Input (host := host) current ((sourceDomain scope domain).reindex change) token)
    (fnReads : displayed.thenMap ((displayProduct function atBase predicate).family.projection.thenMap function) =
      erase.thenMap original.name) :
    (erase.thenMap (originalArgument current (sourceDomain scope domain) change input).name).thenMap
        (sourceDomain scope domain).family.projection =
      displayed.thenMap ((displayProduct function atBase predicate).family.projection.thenMap over) := by
  have argumentProjects : (originalArgument current (sourceDomain scope domain) change input).name.thenMap
      (sourceDomain scope domain).family.projection = change :=
    Map.equal_of_apply_eq fun point => original_argument_at current (sourceDomain scope domain) change input point
  have functionProjects : original.name.thenMap (Formed.product (sourceDomain scope domain) body).projection = change :=
    Map.equal_of_apply_eq fun point => originalAt point
  have compatible := congrArg (fun name => name.thenMap ((Formed.product (sourceDomain scope domain) body).projection)) fnReads
  exact (congrArg erase.thenMap (argumentProjects.trans functionProjects.symm)).trans
    (compatible.symm.trans (congrArg
      (fun name => displayed.thenMap ((displayProduct function atBase predicate).family.projection.thenMap name)) atBase))

end DisplayedCut

section Tower

variable {host : Host.{u}} (scope : Scope.{u}) (first : Fibrant.{u+1,u} scope.base)
  (second : Fibrant.{u+1,u} (scope.underExternal first).base)
  {P : Context.{u}} (over : Map P scope.total)

abbrev lastType : TypeForm ((scope.underExternal first).underExternal second).total := .universeType
abbrev inner : TypeForm (scope.underExternal first).total :=
  .externalProduct (sourceDomain (scope.underExternal first) second) (lastType scope first second)
abbrev outer : TypeForm scope.total := .externalProduct (sourceDomain scope first) (inner scope first second)

abbrev Bound := scope.bind (outer scope first second)
abbrev Field := FieldContext (outer scope first second) over
abbrev outerValue := fieldValue (outer scope first second) over
abbrev outerParameters := (outerValue scope first second over).prior.thenMap over

private theorem outer_at :
    (outerValue scope first second over).value.thenMap (outer scope first second).formed.projection =
      outerParameters scope first second over :=
  (outerValue scope first second over).agrees

abbrev firstEvaluation := evaluate (body := (inner scope first second).formed)
  (outerValue scope first second over).value (outer_at scope first second over)

abbrev innerValue := genericValue (scope := scope.underExternal first) (inner scope first second)
  (retain scope first (outerParameters scope first second over)).value

abbrev innerParameters := (innerValue scope first second over).prior.thenMap (retain scope first (outerParameters scope first second over)).value

private theorem inner_at :
    (innerValue scope first second over).value.thenMap (inner scope first second).formed.projection =
      innerParameters scope first second over :=
  (innerValue scope first second over).agrees

abbrev secondEvaluation := evaluate (body := (lastType scope first second).formed)
  (innerValue scope first second over).value (inner_at scope first second over)

private def universeCode {X : Context.{u}} :
    Map (TypeForm.universeType (Γ := X)).formed.total russellUniverse.{u} :=
  ⟨fun point => point.2, fun _ _ => rfl⟩

abbrev codes : Map (Evaluation.BodySite (domain := second) (innerParameters scope first second over)
    (lastType scope first second).formed) russellUniverse.{u} :=
  ((lastType scope first second).formed.projection.pullbackForget
    (retain (scope.underExternal first) second (innerParameters scope first second over)).value).thenMap universeCode

abbrev innerDisplay := (secondEvaluation scope first second over).displayProduct (predicatesFor (codes scope first second over))
abbrev outerDisplay := (firstEvaluation scope first second over).displayProduct (innerDisplay scope first second over)

def generated : Formed (Field scope first second over) := .large (outerDisplay scope first second over)

def writtenType (firstType secondType : Nat) : RawType :=
  .externalProduct firstType (.externalProduct secondType .typeUniverse)

def recipe {firstType secondType : Nat} (firstRead : host.external.type scope.base firstType = some first)
    (secondRead : host.external.type (scope.underExternal first).base secondType = some second) :
    Recipe host scope (writtenType firstType secondType) (outer scope first second) :=
  .external firstRead (.external secondRead (.universeType _))

theorem generated_exact (rules : Rules host) (environment : rules.Env scope over)
    {firstType secondType : Nat} (firstRead : host.external.type scope.base firstType = some first)
    (secondRead : host.external.type (scope.underExternal first).base secondType = some second) :
    rules.display (recipe scope first second firstRead secondRead) environment (outerValue scope first second over) =
      some (generated scope first second over) :=
  rfl

theorem compiled_exact (other : OtherCodes host) (identities : CodeIdentities host) (locals : Locals host over)
    {firstType secondType : Nat} (firstRead : host.external.type scope.base firstType = some first)
    (secondRead : host.external.type (scope.underExternal first).base secondType = some second)
    {step : Step (host := host) (outer scope first second) over}
    (found : compileField other identities locals (recipe scope first second firstRead secondRead) = some step) :
    step.family = generated scope first second over := by
  have canonical : compileField other identities locals (recipe scope first second firstRead secondRead) =
      some ⟨generated scope first second over, locals.bind (generated scope first second over) none⟩ := rfl
  exact congrArg Step.family (Option.some.inj (found.symm.trans canonical))

section Later

variable {rest : List RawType} (tail : Fields host (Bound scope first second) rest)
  (suffix : DisplayedFields tail (fieldErase (generated scope first second over)))

def application (index firstArgument secondArgument : Nat) : RawTerm :=
  .externalApply (.externalApply (.variable index) firstArgument) secondArgument

abbrev outerChange :=
  (basePrefix tail).thenMap (baseProjection (outer scope first second))

abbrev boundFunction := Value.boundTerm (TypeAt.here (outer scope first second))

def outerFunction : Term tail.finish.total (outer scope first second).formed.total :=
  carryTerm tail (boundFunction scope first second)

theorem outer_function_at :
    Over (outer scope first second).formed.projection (outerChange scope first second tail)
      (outerFunction scope first second tail) :=
  carry_over tail (Value.boundTerm_over (TypeAt.here (outer scope first second)))

theorem variable_accepted :
    RawTerm.elaborate host tail.finish (.variable rest.length) = some
      (.bound ⟨scope.total, outer scope first second, outerChange scope first second tail⟩
        (outerFunction scope first second tail) (outer_function_at scope first second tail)) := by
  have read := carries_bound tail (outer scope first second) (baseProjection (outer scope first second))
    (boundFunction scope first second) (Value.boundTerm_over (TypeAt.here (outer scope first second))) (index := 0) rfl
  rw [Nat.zero_add] at read
  exact read

theorem outer_read :
    suffix.total.previous.thenMap ((outerDisplay scope first second over).family.projection.thenMap
      (outerValue scope first second over).value) =
      suffix.total.erase.thenMap (outerFunction scope first second tail).name :=
  (congrArg (fun name => name.thenMap (boundFunction scope first second).name) suffix.prefix_commutes).trans
    (congrArg suffix.total.erase.thenMap (carry_term_name tail (boundFunction scope first second)).symm)

variable {firstArgument secondArgument : Nat}
  (firstInput : Input (host := host) tail.finish
    ((sourceDomain scope first).reindex (outerChange scope first second tail)) firstArgument)

abbrev firstNativeArgument :=
  originalArgument tail.finish (sourceDomain scope first) (outerChange scope first second tail) firstInput

abbrev firstCut :=
  nativeCut tail.finish (body := inner scope first second) (sourceDomain scope first) (outerChange scope first second tail)
    firstInput (outerFunction scope first second tail) (outer_function_at scope first second tail)

abbrev innerChange := (firstNativeArgument scope first second tail firstInput).name

theorem inner_function_at :
    Over (inner scope first second).formed.projection (innerChange scope first second tail firstInput)
      (firstCut scope first second tail firstInput) :=
  native_cut_at tail.finish (body := inner scope first second) (sourceDomain scope first) (outerChange scope first second tail)
    firstInput (outerFunction scope first second tail) (outer_function_at scope first second tail)

def firstDisplayed :=
  applyDisplayed (body := (inner scope first second).formed)
    (outerValue scope first second over).value (outer_at scope first second over) (innerDisplay scope first second over)
    suffix.total.previous (suffix.total.erase.thenMap (firstNativeArgument scope first second tail firstInput).name)
    (source_fits (body := (inner scope first second).formed)
      (outerValue scope first second over).value (outer_at scope first second over) (innerDisplay scope first second over)
      suffix.total.previous suffix.total.erase (outerChange scope first second tail)
      (outerFunction scope first second tail) (outer_function_at scope first second tail) firstInput
      (outer_read scope first second over tail suffix))

theorem inner_read :
    (firstDisplayed scope first second over tail suffix firstInput).name.thenMap
        ((innerDisplay scope first second over).family.projection.thenMap (innerValue scope first second over).value) =
      suffix.total.erase.thenMap (firstCut scope first second tail firstInput).name :=
  apply_displayed_value (body := (inner scope first second).formed)
    (outerValue scope first second over).value (outer_at scope first second over) (innerDisplay scope first second over)
    suffix.total.previous (suffix.total.erase.thenMap (firstNativeArgument scope first second tail firstInput).name)
    _ suffix.total.erase (outerChange scope first second tail) (outerFunction scope first second tail)
    (outer_function_at scope first second tail) firstInput (outer_read scope first second over tail suffix) rfl

variable (secondInput : Input (host := host) tail.finish
  ((sourceDomain (scope.underExternal first) second).reindex (innerChange scope first second tail firstInput)) secondArgument)

abbrev secondNativeArgument := originalArgument tail.finish (sourceDomain (scope.underExternal first) second)
  (innerChange scope first second tail firstInput) secondInput

abbrev secondCut := nativeCut tail.finish (body := lastType scope first second) (sourceDomain (scope.underExternal first) second)
  (innerChange scope first second tail firstInput) secondInput (firstCut scope first second tail firstInput)
  (inner_function_at scope first second tail firstInput)

def finalCode : Term tail.finish.total russellUniverse.{u} :=
  (secondCut scope first second tail firstInput secondInput).follow universeCode

theorem source_checked :
    RawTerm.code host tail.finish (application rest.length firstArgument secondArgument) =
      some (finalCode scope first second tail firstInput secondInput) := by
  have firstChecked : RawTerm.elaborate host tail.finish (.externalApply (.variable rest.length) firstArgument) =
      some (nativeValue tail.finish (body := inner scope first second) (sourceDomain scope first) (outerChange scope first second tail)
        firstInput (outerFunction scope first second tail) (outer_function_at scope first second tail)) := by
    rw [RawTerm.elaborate, variable_accepted scope first second tail]
    exact native_accepted tail.finish (sourceDomain scope first) (outerChange scope first second tail)
      firstInput (outerFunction scope first second tail) (outer_function_at scope first second tail)
  have finalChecked : RawTerm.elaborate host tail.finish (application rest.length firstArgument secondArgument) =
      some (nativeValue tail.finish (body := lastType scope first second)
        (sourceDomain (scope.underExternal first) second) (innerChange scope first second tail firstInput)
        secondInput (firstCut scope first second tail firstInput) (inner_function_at scope first second tail firstInput)) := by
    rw [application, RawTerm.elaborate, firstChecked]
    exact native_accepted tail.finish (sourceDomain (scope.underExternal first) second)
      (innerChange scope first second tail firstInput) secondInput (firstCut scope first second tail firstInput)
      (inner_function_at scope first second tail firstInput)
  change (RawTerm.elaborate host tail.finish (application rest.length firstArgument secondArgument)).bind Host.asCode = _
  rw [finalChecked]
  rfl

def secondDisplayed :=
  applyDisplayed (body := (lastType scope first second).formed)
    (innerValue scope first second over).value (inner_at scope first second over) (predicatesFor (codes scope first second over))
    (firstDisplayed scope first second over tail suffix firstInput).name
    (suffix.total.erase.thenMap (secondNativeArgument scope first second tail firstInput secondInput).name)
    (source_fits (body := (lastType scope first second).formed)
      (innerValue scope first second over).value (inner_at scope first second over) (predicatesFor (codes scope first second over))
      (firstDisplayed scope first second over tail suffix firstInput).name suffix.total.erase (innerChange scope first second tail firstInput)
      (firstCut scope first second tail firstInput) (inner_function_at scope first second tail firstInput) secondInput
      (inner_read scope first second over tail suffix firstInput))

theorem outcome_reads :
    (secondDisplayed scope first second over tail suffix firstInput secondInput).name.thenMap
      ((predicatesFor (codes scope first second over)).family.projection.thenMap (codes scope first second over)) =
      suffix.total.erase.thenMap (finalCode scope first second tail firstInput secondInput).name := by
  have preserved := apply_displayed_value (body := (lastType scope first second).formed)
    (innerValue scope first second over).value (inner_at scope first second over) (predicatesFor (codes scope first second over))
    (firstDisplayed scope first second over tail suffix firstInput).name
    (suffix.total.erase.thenMap (secondNativeArgument scope first second tail firstInput secondInput).name)
    (source_fits (body := (lastType scope first second).formed)
      (innerValue scope first second over).value (inner_at scope first second over) (predicatesFor (codes scope first second over))
      (firstDisplayed scope first second over tail suffix firstInput).name suffix.total.erase (innerChange scope first second tail firstInput)
      (firstCut scope first second tail firstInput) (inner_function_at scope first second tail firstInput) secondInput
      (inner_read scope first second over tail suffix firstInput))
    suffix.total.erase (innerChange scope first second tail firstInput)
    (firstCut scope first second tail firstInput) (inner_function_at scope first second tail firstInput) secondInput
    (inner_read scope first second over tail suffix firstInput) rfl
  exact congrArg (fun name => name.thenMap universeCode) preserved

def checked : CheckedCode host suffix.total.erase (application rest.length firstArgument secondArgument) :=
  ⟨finalCode scope first second tail firstInput secondInput, source_checked scope first second tail firstInput secondInput,
    ⟨_, codes scope first second over, (secondDisplayed scope first second over tail suffix firstInput secondInput).name,
      outcome_reads scope first second over tail suffix firstInput secondInput⟩⟩

def run (firstArgument secondArgument : Nat) :
    Option (CheckedCode host suffix.total.erase (application rest.length firstArgument secondArgument)) := do
  let firstInput ← Input.find tail.finish host ((sourceDomain scope first).reindex (outerChange scope first second tail)) firstArgument
  let secondInput ← Input.find tail.finish host
    ((sourceDomain (scope.underExternal first) second).reindex (innerChange scope first second tail firstInput)) secondArgument
  return checked scope first second over tail suffix firstInput secondInput

theorem run_exact :
    run scope first second over tail suffix firstArgument secondArgument =
      some (checked scope first second over tail suffix firstInput secondInput) := by
  simp only [run, Option.bind_eq_bind, Input.find_exact _ firstInput, Option.bind_some, Input.find_exact _ secondInput,
    Option.pure_def]

theorem run_iff_source (firstArgument secondArgument : Nat) :
    (run scope first second over tail suffix firstArgument secondArgument).isSome ↔
      (RawTerm.elaborate host tail.finish (application rest.length firstArgument secondArgument)).isSome := by
  constructor
  · intro success
    obtain ⟨result, _⟩ := Option.isSome_iff_exists.mp success
    have read := result.checked
    change (RawTerm.elaborate host tail.finish (application rest.length firstArgument secondArgument)).bind Host.asCode =
      some result.code at read
    obtain ⟨value, source, _⟩ := Option.bind_eq_some_iff.mp read
    rw [source]
    rfl
  · intro success
    obtain ⟨last, accepted⟩ := Option.isSome_iff_exists.mp success
    rw [application, RawTerm.elaborate] at accepted
    obtain ⟨middle, firstChecked, secondChecked⟩ := Option.bind_eq_some_iff.mp accepted
    rw [RawTerm.elaborate, variable_accepted scope first second tail] at firstChecked
    obtain ⟨externalFirst, argumentFirst, compareFirst, readFirst, intermediate⟩ :=
      (host.largeApply_iff tail.finish (outerChange scope first second tail) (sourceDomain scope first)
        (inner scope first second) (outerFunction scope first second tail) (outer_function_at scope first second tail)
        firstArgument middle).mp firstChecked
    let firstInput : Input (host := host) tail.finish
        ((sourceDomain scope first).reindex (outerChange scope first second tail)) firstArgument :=
      ⟨externalFirst, argumentFirst, readFirst, compareFirst⟩
    have identifies : middle = nativeValue tail.finish (body := inner scope first second) (sourceDomain scope first)
        (outerChange scope first second tail) firstInput (outerFunction scope first second tail)
        (outer_function_at scope first second tail) := intermediate
    rw [identifies] at secondChecked
    obtain ⟨externalSecond, argumentSecond, compareSecond, readSecond, _⟩ :=
      (host.largeApply_iff tail.finish (innerChange scope first second tail firstInput)
        (sourceDomain (scope.underExternal first) second) (lastType scope first second)
        (firstCut scope first second tail firstInput) (inner_function_at scope first second tail firstInput)
        secondArgument last).mp secondChecked
    let secondInput : Input (host := host) tail.finish
        ((sourceDomain (scope.underExternal first) second).reindex (innerChange scope first second tail firstInput)) secondArgument :=
      ⟨externalSecond, argumentSecond, readSecond, compareSecond⟩
    rw [run_exact scope first second over tail suffix firstInput secondInput]
    rfl

private def runFamily (family : Formed (Field scope first second over))
    (exactFamily : family = generated scope first second over) (suffix : DisplayedFields tail (fieldErase family))
    (firstArgument secondArgument : Nat) :
    Option (CheckedCode host suffix.total.erase (application rest.length firstArgument secondArgument)) := by
  subst family
  exact run scope first second over tail suffix firstArgument secondArgument

def runCompiled (other : OtherCodes host) (identities : CodeIdentities host) (locals : Locals host over)
    {firstType secondType : Nat} (firstRead : host.external.type scope.base firstType = some first)
    (secondRead : host.external.type (scope.underExternal first).base secondType = some second)
    {step : Step (host := host) (outer scope first second) over}
    (accepted : compileField other identities locals (recipe scope first second firstRead secondRead) = some step)
    (suffix : DisplayedFields tail (fieldErase step.family)) (firstArgument secondArgument : Nat) :
    Option (CheckedCode host suffix.total.erase (application rest.length firstArgument secondArgument)) :=
  runFamily scope first second over tail step.family
    (compiled_exact scope first second over other identities locals firstRead secondRead accepted) suffix firstArgument secondArgument

theorem run_compiled_iff_source (other : OtherCodes host) (identities : CodeIdentities host) (locals : Locals host over)
    {firstType secondType : Nat} (firstRead : host.external.type scope.base firstType = some first)
    (secondRead : host.external.type (scope.underExternal first).base secondType = some second)
    {step : Step (host := host) (outer scope first second) over}
    (accepted : compileField other identities locals (recipe scope first second firstRead secondRead) = some step)
    (suffix : DisplayedFields tail (fieldErase step.family)) (firstArgument secondArgument : Nat) :
    (runCompiled scope first second over tail other identities locals firstRead secondRead accepted suffix firstArgument secondArgument).isSome ↔
      (RawTerm.elaborate host tail.finish (application rest.length firstArgument secondArgument)).isSome := by
  have recover (family : Formed (Field scope first second over)) (same : family = generated scope first second over)
      (suffix : DisplayedFields tail (fieldErase family)) :
      (runFamily scope first second over tail family same suffix firstArgument secondArgument).isSome ↔
        (RawTerm.elaborate host tail.finish (application rest.length firstArgument secondArgument)).isSome := by
    subst family
    exact run_iff_source scope first second over tail suffix firstArgument secondArgument
  exact recover step.family
    (compiled_exact scope first second over other identities locals firstRead secondRead accepted) suffix

end Later

end Tower
end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedNestedDerivedApplication
