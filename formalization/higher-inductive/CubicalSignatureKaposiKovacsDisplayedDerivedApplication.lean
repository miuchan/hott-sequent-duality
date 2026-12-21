import CubicalSignatureKaposiKovacsDisplayedLocalCompiler
import CubicalSignatureKaposiKovacsDisplayedFieldTermLookup

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedDerivedApplication

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureLargeFormations (Formed)
open SignatureLargeApplication (Over)
open SignatureLexicalTypeClosure (TypeAt TypeForm Value)
open SignatureKaposiKovacsSyntax (Scope Host RawType RawTerm ExternalTheory)
open SignatureExternalProducts (Argument)
open SignatureKaposiKovacsDisplayedExternal
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe Rules fieldValue)
open SignatureKaposiKovacsDisplayedLocalCodes (Locals CheckedCode)
open SignatureKaposiKovacsDisplayedLocalCompiler (OtherCodes CodeIdentities Step)
open SignatureKaposiKovacsDisplayedTelescope (FieldContext baseProjection fieldErase)
open SignatureKaposiKovacsDisplayedTermApplications (Witness ordinary)
open SignatureKaposiKovacsDisplayedRules (predicatesFor)

universe u

noncomputable section

variable {host : Host.{u}} (scope : Scope.{u}) (domain : Fibrant.{u+1,u} scope.base)
  {P : Context.{u}} (over : Map P scope.total)

abbrev formation := TypeForm.externalProduct (sourceDomain scope domain) .universeType
abbrev Origin := FieldContext (formation scope domain) over
abbrev boundScope := scope.bind (formation scope domain)

abbrev nativeParameters := (fieldValue (formation scope domain) over).prior.thenMap over

def evaluation : Evaluation (domain := domain) (nativeParameters scope domain over)
    (TypeForm.universeType (Γ := (scope.underExternal domain).total)).formed :=
  largeEvaluation _ (fieldValue (formation scope domain) over).value fun point =>
    congrArg (fun map => map.apply point) (fieldValue (formation scope domain) over).agrees

private def universeName {X : Context.{u}} :
    Map (TypeForm.universeType (Γ := X)).formed.total russellUniverse.{u} :=
  ⟨fun point => point.2, fun _ _ => rfl⟩

abbrev BodySite :=
  Evaluation.BodySite (domain := domain) (nativeParameters scope domain over)
    (TypeForm.universeType (Γ := (scope.underExternal domain).total)).formed

def codes : Map (BodySite scope domain over) russellUniverse.{u} :=
  ((TypeForm.universeType (Γ := (scope.underExternal domain).total)).formed.projection.pullbackForget
    (retain scope domain (nativeParameters scope domain over)).value).thenMap universeName

abbrev predicates := predicatesFor (codes scope domain over)

abbrev productDisplay := (evaluation scope domain over).displayProduct (predicates scope domain over)

def generated : Formed (Origin scope domain over) :=
  .large (productDisplay scope domain over)

def recipe {domainToken : Nat} (read : host.external.type scope.base domainToken = some domain) :
    Recipe host scope (.externalProduct domainToken .typeUniverse) (formation scope domain) :=
  .external read (.universeType _)

/-- The existing recursive generator yields exactly the product and
universe predicate used in application. No comparison is supplied. -/
theorem displayed_exact (rules : Rules host) (environment : rules.Env scope over)
    {domainToken : Nat} (read : host.external.type scope.base domainToken = some domain) :
    rules.display (recipe scope domain read) environment (fieldValue (formation scope domain) over) =
      some (generated scope domain over) :=
  rfl

theorem compiled_exact (other : OtherCodes host) (identities : CodeIdentities host)
    (locals : Locals host over) {domainToken : Nat} (read : host.external.type scope.base domainToken = some domain)
    {step : Step (host := host) (formation scope domain) over}
    (found : SignatureKaposiKovacsDisplayedLocalCompiler.compileField other identities locals (recipe scope domain read) =
      some step) :
    step.family = generated scope domain over := by
  have canonical : SignatureKaposiKovacsDisplayedLocalCompiler.compileField other identities locals
      (recipe scope domain read) =
      some ⟨generated scope domain over, locals.bind (generated scope domain over) none⟩ := rfl
  exact congrArg Step.family (Option.some.inj (found.symm.trans canonical))

section Source

abbrev sourceProjection := baseProjection (formation scope domain)

abbrev function : Term (boundScope scope domain).total (formation scope domain).formed.total :=
  Value.boundTerm (TypeAt.here (formation scope domain))

theorem function_at :
    Over (formation scope domain).formed.projection (sourceProjection scope domain) (function scope domain) :=
  Value.boundTerm_over (TypeAt.here (formation scope domain))

theorem argument_type :
    domain.reindex (boundScope scope domain).parameters =
      (sourceDomain scope domain).reindex (sourceProjection scope domain) :=
  (domain.reindex_compose scope.parameters (sourceProjection scope domain)).symm

def sourceArgument (argument : Argument domain) :
    Term (boundScope scope domain).total (sourceDomain scope domain).family.total :=
  SignatureLargeApplication.externalArgument (sourceProjection scope domain) (sourceDomain scope domain)
    (argument_type scope domain ▸ ExternalTheory.pullArgument (boundScope scope domain).parameters argument)

theorem source_argument_at (argument : Argument domain) :
    Over (sourceDomain scope domain).family.projection (sourceProjection scope domain)
      (sourceArgument scope domain argument) :=
  SignatureLargeApplication.externalArgument_at (sourceProjection scope domain) (sourceDomain scope domain) _

def cut (argument : Argument domain) :
    Term (boundScope scope domain).total
      (TypeForm.universeType (Γ := (scope.underExternal domain).total)).formed.total :=
  SignatureLargeApplication.apply (sourceProjection scope domain) TypeForm.universeType.formed
    (function scope domain) (function_at scope domain) (sourceArgument scope domain argument)
    (source_argument_at scope domain argument)

def sourceResult (argument : Argument domain) : Value (boundScope scope domain).total :=
  Value.applyAt (sourceProjection scope domain) .universeType (function scope domain) (function_at scope domain)
    (sourceArgument scope domain argument) (source_argument_at scope domain argument)

def sourceCode (argument : Argument domain) :
    Term (boundScope scope domain).total russellUniverse.{u} :=
  (cut scope domain argument).follow universeName

def application (token : Nat) : RawTerm := .externalApply (.variable 0) token

theorem elaborates {token : Nat} (argument : Argument domain)
    (read : host.external.term (boundScope scope domain).base token = some ⟨domain, argument⟩) :
    RawTerm.elaborate host (boundScope scope domain) (application token) = some (sourceResult scope domain argument) := by
  have boundRead :
      RawTerm.elaborate host (boundScope scope domain) (.variable 0) =
        some (Value.boundVariable (TypeAt.here (formation scope domain))) := rfl
  rw [application, RawTerm.elaborate, boundRead]
  exact (host.largeApply_iff (boundScope scope domain) (sourceProjection scope domain)
    (sourceDomain scope domain) .universeType (function scope domain) (function_at scope domain) token
    (sourceResult scope domain argument)).mpr ⟨_, argument, argument_type scope domain, read, rfl⟩

theorem code_elaborates {token : Nat} (argument : Argument domain)
    (read : host.external.term (boundScope scope domain).base token = some ⟨domain, argument⟩) :
    RawTerm.code host (boundScope scope domain) (application token) = some (sourceCode scope domain argument) := by
  change (RawTerm.elaborate host (boundScope scope domain) (application token)).bind Host.asCode = _
  rw [elaborates scope domain argument read]
  rfl

end Source

section Application

abbrev DisplayContext := (generated scope domain over).total
abbrev erase := fieldErase (generated scope domain over)

variable (argument : Argument domain)

def argumentAtField :
    Map (DisplayContext scope domain over)
      (arguments scope domain (nativeParameters scope domain over)).family.total :=
  let lift := (sourceDomain scope domain).family.reindexLift (nativeParameters scope domain over)
  liftMap lift (generated scope domain over).projection
    ((erase scope domain over).thenMap (sourceArgument scope domain argument).name)
    (fun point => (source_argument_at scope domain argument ((erase scope domain over).apply point)).trans
      point.1.property)

theorem argument_at_field :
    (argumentAtField scope domain over argument).thenMap (retain scope domain (nativeParameters scope domain over)).value =
      (erase scope domain over).thenMap (sourceArgument scope domain argument).name :=
  Map.equal_of_apply_eq fun point =>
    ((sourceDomain scope domain).family.reindexLift (nativeParameters scope domain over)).lift_value
      point.1 ((sourceArgument scope domain argument).name.apply ((erase scope domain over).apply point))
      ((source_argument_at scope domain argument ((erase scope domain over).apply point)).trans point.1.property)

/-- Use the generic displayed function already in the declared record
and the external argument accepted by the native checker. -/
def applied : Map (DisplayContext scope domain over) (predicates scope domain over).family.total :=
  let eval := evaluation scope domain over
  let application := ordinary (a := (arguments scope domain (nativeParameters scope domain over)).family.projection)
    (b := (eval.displayedBody (predicates scope domain over)).family.projection)
    (⟨Map.identityMap _, rfl⟩ : Witness (generated scope domain over).projection (generated scope domain over).projection)
    ⟨argumentAtField scope domain over argument, rfl⟩
  application.name.thenMap ((predicates scope domain over).family.reindexFamilyMap eval.site).value

theorem applied_site :
    (applied scope domain over argument).thenMap (predicates scope domain over).family.projection =
      (argumentAtField scope domain over argument).thenMap (evaluation scope domain over).site := by
  let eval := evaluation scope domain over
  let application := ordinary (a := (arguments scope domain (nativeParameters scope domain over)).family.projection)
    (b := (eval.displayedBody (predicates scope domain over)).family.projection)
    (⟨Map.identityMap _, rfl⟩ : Witness (generated scope domain over).projection (generated scope domain over).projection)
    ⟨argumentAtField scope domain over argument, rfl⟩
  exact congrArg (fun map => map.thenMap eval.site) application.reads

theorem application_value :
    (argumentAtField scope domain over argument).thenMap (evaluation scope domain over).value =
      (erase scope domain over).thenMap (cut scope domain argument).name := by
  apply Map.equal_of_apply_eq
  intro d point
  have readArg := congrArg (fun map => map.apply point) (argument_at_field scope domain over argument)
  let binderPoint := (erase scope domain over).apply point
  have rawFits := (source_argument_at scope domain argument binderPoint).trans
    (function_at scope domain binderPoint).symm
  have fieldFits :
      (sourceDomain scope domain).family.projection.apply
          ((retain scope domain (nativeParameters scope domain over)).value.apply
            ((argumentAtField scope domain over argument).apply point)) =
        ((fieldValue (formation scope domain) over).value.apply point.1).1 := by
    exact (congrArg (sourceDomain scope domain).family.projection.apply readArg).trans rawFits
  exact DependentProduct.evaluate_eq rfl readArg fieldFits rawFits

theorem applied_code_at :
    (applied scope domain over argument).thenMap
      ((predicates scope domain over).family.projection.thenMap (codes scope domain over)) =
      (erase scope domain over).thenMap (sourceCode scope domain argument).name :=
  (congrArg (fun map => map.thenMap (codes scope domain over)) (applied_site scope domain over argument)).trans
    (congrArg (fun map => map.thenMap universeName) (application_value scope domain over argument))

/-- The result can be consumed directly by the existing decoded-field
compiler as a checked code with its computed displayed predicate. -/
def checkedCode {token : Nat}
    (read : host.external.term (boundScope scope domain).base token = some ⟨domain, argument⟩) :
    CheckedCode host (erase scope domain over) (application token) :=
  ⟨sourceCode scope domain argument, code_elaborates scope domain argument read,
    ⟨_, codes scope domain over, applied scope domain over argument, applied_code_at scope domain over argument⟩⟩

def ofCompiled (other : OtherCodes host) (identities : CodeIdentities host)
    (locals : Locals host over) {domainToken token : Nat}
    (domainRead : host.external.type scope.base domainToken = some domain)
    {step : Step (host := host) (formation scope domain) over}
    (found : SignatureKaposiKovacsDisplayedLocalCompiler.compileField other identities locals (recipe scope domain domainRead) =
      some step) (read : host.external.term (boundScope scope domain).base token = some ⟨domain, argument⟩) :
    CheckedCode host (fieldErase step.family) (application token) :=
  (compiled_exact scope domain over other identities locals domainRead found).symm ▸ checkedCode scope domain over argument read

/-- Resolve an argument from its external token and apply the actual
displayed field. This entry point reads arguments at the declaration's
original external domain before pulling them to the bound scope. -/
def runCompiled (other : OtherCodes host) (identities : CodeIdentities host) (locals : Locals host over)
    {domainToken : Nat} (domainRead : host.external.type scope.base domainToken = some domain)
    {step : Step (host := host) (formation scope domain) over}
    (found : SignatureKaposiKovacsDisplayedLocalCompiler.compileField other identities locals (recipe scope domain domainRead) =
      some step) (token : Nat) : Option (CheckedCode host (fieldErase step.family) (application token)) := by
  classical
  exact match outcome : host.external.term (boundScope scope domain).base token with
  | none => none
  | some ⟨selected, argument⟩ =>
    if same : selected = domain then
      let exactArgument : Argument domain := same ▸ argument
      have read : host.external.term (boundScope scope domain).base token = some ⟨domain, exactArgument⟩ := by
        cases same
        exact outcome
      some (ofCompiled scope domain over exactArgument other identities locals domainRead found read)
    else none

theorem run_compiled_exact (other : OtherCodes host) (identities : CodeIdentities host) (locals : Locals host over)
    {domainToken token : Nat} (domainRead : host.external.type scope.base domainToken = some domain)
    {step : Step (host := host) (formation scope domain) over}
    (found : SignatureKaposiKovacsDisplayedLocalCompiler.compileField other identities locals (recipe scope domain domainRead) =
      some step)
    (read : host.external.term (boundScope scope domain).base token = some ⟨domain, argument⟩) :
    runCompiled scope domain over other identities locals domainRead found token =
      some (ofCompiled scope domain over argument other identities locals domainRead found read) := by
  classical
  unfold runCompiled
  split
  · rename_i absent
    rw [read] at absent
    contradiction
  · rename_i selected actual available
    have equality := Option.some.inj (available.symm.trans read)
    have sameDomain : selected = domain := congrArg Sigma.fst equality
    subst selected
    have sameArg : actual = argument := eq_of_heq (Sigma.mk.inj equality).2
    subst actual
    exact dite_eq_left (rfl : domain = domain)

end Application
end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedDerivedApplication
