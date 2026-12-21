import CubicalSignatureKaposiKovacsDisplayedScopedReplay
import CubicalPresheafNatElimination

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedCodeScopes.Example

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureLexicalTypeClosure (TypeForm Value)
open SignatureKaposiKovacsSyntax
open SignatureExternalProducts (Argument)
open SignatureKaposiKovacsBinding (Fields)
open SignatureKaposiKovacsDisplayedLocalCompiler
open SignatureKaposiKovacsDisplayedLocalCodes (Locals CheckedCode)
open SignatureKaposiKovacsDisplayedCompilationTrace (State)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe fieldValue)
open SignatureKaposiKovacsDisplayedExternal (sourceDomain)
open SignatureKaposiKovacsDisplayedDerivedApplication
  (formation boundScope generated recipe sourceCode code_elaborates sourceProjection sourceArgument source_argument_at)
open SignatureKaposiKovacsDisplayedNestedDerivedApplication (Input originalArgument original_argument_at nativeCut native_accepted)
open SignatureKaposiKovacsDisplayedTelescope (fieldErase)

noncomputable section

private def base : Context.{0} where
  At _ := ULift Unit
  restrict point _ := point
  identity _ := rfl
  compose _ _ _ := rfl
  congruent := by intros; rfl

private def unitFamily (X : Context.{0}) : Fibrant.{1,0} X :=
  (PresheafNat.discreteMotive (fun _ => Unit)).reindex ⟨fun _ => 0, fun _ _ => rfl⟩

private theorem unit_pull {X Y : Context.{0}} (change : Map Y X) :
    (unitFamily X).reindex change = unitFamily Y :=
  (PresheafNat.discreteMotive (fun _ => Unit)).reindex_compose _ _

private def unitArgument (X : Context.{0}) : Argument (unitFamily X) :=
  ⟨Term.named ⟨fun point => ⟨point, ()⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

private def host : Host.{0} where
  external := ⟨fun X _ => some (unitFamily X), fun X _ => some ⟨unitFamily X, unitArgument X⟩⟩
  identity := {
    lookup := fun _ _ => none
    names := fun _ _ _ => False
    lookup_exact := by simp
    converts := Eq
    decide := fun _ _ => Classical.propDecidable _
    sound := id }
  smallProduct := fun _ _ => none

private abbrev initial := Scope.empty base
private abbrev domain := unitFamily initial.base
private abbrev afterFn := boundScope initial domain
private abbrev startMap : Map base initial.total := Map.identityMap base
private def start : State (Locals.empty : Locals host startMap) := State.empty _
private def firstRecipe : Recipe host initial (.externalProduct 0 .typeUniverse) (formation initial domain) :=
  recipe initial domain rfl
private def initialStep : Step (host := host) (formation initial domain) startMap :=
  ⟨generated initial domain startMap, start.compiled.locals.bind (generated initial domain startMap) none⟩

private theorem first_field :
    compileField (start.reader noOtherCodes) (start.identities noOtherCodes)
      start.compiled.locals (Recipe.ofDerives firstRecipe.derives) = some initialStep := by
  rw (config := { transparency := .default }) [firstRecipe.ofDerives_replay]
  rfl

private def state := start.install noOtherCodes firstRecipe.derives first_field

private def source : RawTerm := .externalApply (.variable 0) 0

private abbrev priorCode := sourceCode initial domain (unitArgument initial.base)

private theorem prior_code :
    RawTerm.code host afterFn source = some priorCode :=
  code_elaborates initial domain (unitArgument initial.base) rfl

private abbrev binderDomain := unitFamily afterFn.base
private abbrev newScope := afterFn.underExternal binderDomain
private abbrev weakening := (sourceDomain afterFn binderDomain).family.projection
private abbrev change := weakening.thenMap (sourceProjection initial domain)
private abbrev oldFunction := SignatureKaposiKovacsDisplayedDerivedApplication.function initial domain
private abbrev newFunction := SignatureLargeApplication.weakenTerm weakening oldFunction
private abbrev oldArgument := sourceArgument initial domain (unitArgument initial.base)
private abbrev chosenDomain := sourceDomain initial domain
private abbrev codomain := TypeForm.universeType (Γ := (initial.underExternal domain).total)

private def input : Input (host := host) newScope (chosenDomain.reindex change) 0 :=
  ⟨unitFamily newScope.base, unitArgument newScope.base, rfl,
    (unit_pull newScope.parameters).trans
      (((congrArg (fun family => family.reindex change) (unit_pull initial.parameters)).trans
        (unit_pull change)).symm)⟩

private abbrev newArgument := originalArgument newScope chosenDomain change input

private theorem argument_inherits : newArgument.name = weakening.thenMap oldArgument.name := by
  apply Map.equal_of_apply_eq
  intro d point
  have base := (original_argument_at newScope chosenDomain change input point).trans
    (source_argument_at initial domain (unitArgument initial.base) (weakening.apply point)).symm
  apply Sigma.ext base
  exact heq_of_eq (Subsingleton.elim (_ : Unit) _)

private theorem function_at : SignatureLargeApplication.Over (formation initial domain).formed.projection change newFunction :=
  fun point => SignatureKaposiKovacsDisplayedDerivedApplication.function_at initial domain (weakening.apply point)

private def readCode : Term newScope.total russellUniverse.{0} :=
  (nativeCut newScope (body := codomain) chosenDomain change input newFunction function_at).follow
    ⟨fun member => member.2, fun _ _ => rfl⟩

private theorem bound_in_scope :
    RawTerm.elaborate host newScope (.variable 0) =
      some (.bound ⟨initial.total, formation initial domain, change⟩ newFunction function_at) := rfl

private theorem native_code_in_scope : RawTerm.code host newScope source = some readCode := by
  change (RawTerm.elaborate host newScope source).bind Host.asCode = _
  have chosen := native_accepted newScope (body := codomain) chosenDomain change input newFunction function_at
  rw [source, RawTerm.elaborate, bound_in_scope, Option.bind_eq_bind, Option.bind_some]
  rw (config := { transparency := .default }) [chosen]
  rfl

private theorem name_inherits : readCode.name = weakening.thenMap priorCode.name := by
  apply Map.equal_of_apply_eq
  intro d point
  have args := congrArg (fun map => map.apply point) argument_inherits
  have reads := DependentProduct.evaluate_eq (a := chosenDomain.family.projection)
    (b := codomain.formed.projection) (first := newFunction.name.apply point)
    (next := oldFunction.name.apply (weakening.apply point)) rfl args
    ((original_argument_at newScope chosenDomain change input point).trans (function_at point).symm)
    ((source_argument_at initial domain (unitArgument initial.base) (weakening.apply point)).trans
      (SignatureKaposiKovacsDisplayedDerivedApplication.function_at initial domain (weakening.apply point)).symm)
  exact congrArg Sigma.snd reads

def body : RawType := .externalProduct 0 (.decode source)

/-- The product body uses an earlier actual function application in
its newly opened external context. The scoped run transports that
code and appends the resulting field to the original trace. -/
theorem scoped_body_compiles : (state.advanceScoped noOtherCodes body).isSome := by
  have native : (RawTerm.elaborate host afterFn source).isSome := by
    have read := prior_code
    change (RawTerm.elaborate host afterFn source).bind Host.asCode = _ at read
    obtain ⟨_, checked, _⟩ := Option.bind_eq_some_iff.mp read
    exact Option.isSome_of_eq_some checked
  obtain ⟨code, available⟩ := Option.isSome_iff_exists.mp
    ((state.accepted.externalCode_iff_source 0 0 (by decide) (domain := 0) rfl).mpr native)
  have recorded : (state.scopedEnvironment noOtherCodes).codes source = some code :=
    state.accepted.reader_external noOtherCodes 0 0 available
  have exactOld := Option.some.inj (code.checked.symm.trans prior_code)
  have exactName : readCode.name = weakening.thenMap code.code.name :=
    name_inherits.trans (congrArg (fun term => weakening.thenMap term.name) exactOld).symm
  let reading : Recipe host afterFn body _ := .external rfl (.decoded native_code_in_scope)
  have display := external_body_inherits (state.scopedEnvironment noOtherCodes) (domain := binderDomain)
    (token := 0) rfl recorded native_code_in_scope exactName (by intro index equal; cases equal)
    (fieldValue _ state.compiled.display.total.erase)
  obtain ⟨family, checked⟩ := Option.isSome_iff_exists.mp display
  have recipeEq : Recipe.ofDerives reading.derives = reading := eq_of_heq (Recipe.source_unique _ _)
  let field : state.ScopedField noOtherCodes body := ⟨_, reading.derives, family, recipeEq.symm ▸ checked⟩
  unfold State.advanceScoped
  rw [state.readScoped_replay noOtherCodes field, Option.bind_some]
  exact state.adopt_external_decode noOtherCodes (domain := binderDomain) rfl native_code_in_scope field

/-- A single invocation checks both the old function and the
declaration whose body is read under the new external binder. -/
theorem scoped_program_compiles :
    (State.runWithScopes noOtherCodes start [.externalProduct 0 .typeUniverse, body]).isSome := by
  have first := start.advance_replay noOtherCodes firstRecipe.derives first_field
  rw [State.runWithScopes, State.advanceWithScopes, first]
  change (State.runWithScopes noOtherCodes state [body]).isSome = true
  rw [State.runWithScopes]
  obtain ⟨next, produced⟩ := Option.isSome_iff_exists.mp
    (state.advanceWithScopes_of_scoped noOtherCodes body scoped_body_compiles)
  rw [produced]
  rfl

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedCodeScopes.Example
