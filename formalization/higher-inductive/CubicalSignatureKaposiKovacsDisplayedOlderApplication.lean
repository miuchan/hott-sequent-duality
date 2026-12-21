import CubicalSignatureKaposiKovacsDisplayedDerivedApplication

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedOlderApplication

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureLargeFormations (Formed)
open SignatureLargeApplication (Over weakenTerm)
open SignatureLexicalTypeClosure (TypeAt TypeForm Value)
open SignatureKaposiKovacsSyntax (Scope Host RawTerm ExternalTheory)
open SignatureKaposiKovacsBinding (Fields)
open SignatureExternalProducts (Argument)
open SignatureKaposiKovacsDisplayedTelescope (DisplayedFields basePrefix baseProjection fieldErase)
open SignatureKaposiKovacsDisplayedLocalCodes (ScopeWeakening Locals CheckedCode)
open SignatureKaposiKovacsDisplayedLocalCompiler (OtherCodes CodeIdentities Step)
open SignatureKaposiKovacsDisplayedExternal (sourceDomain arguments retain liftMap)
open SignatureKaposiKovacsDisplayedTermApplications (Witness ordinary)
open SignatureKaposiKovacsDisplayedDerivedApplication
  (formation boundScope nativeParameters generated evaluation codes predicates sourceProjection function_at)

universe u

noncomputable section

section Prefix

variable {host : Host.{u}}

/-- Weaken the original expression in the same steps as lexical lookup.
The expression records each actual cut even when its executed name
can be written using the composite prefix projection. -/
def carryTerm {origin : Context.{u}} : ∀ {scope : Scope.{u}} {written}
    (fields : Fields host scope written), Term scope.total origin → Term fields.finish.total origin
  | _, _, .empty _, term => term
  | _, _, .extend formation _ suffix, term =>
    carryTerm suffix (weakenTerm (baseProjection formation) term)

theorem carry_term_name {origin : Context.{u}} {scope : Scope.{u}} {written} (fields : Fields host scope written)
    (term : Term scope.total origin) : (carryTerm fields term).name = (basePrefix fields).thenMap term.name := by
  induction fields with
  | empty => rfl
  | extend formation _ suffix ih => exact ih (weakenTerm (baseProjection formation) term)

/-- A declared field keeps its actual external base under each
subsequent signature binder. -/
def externalBase : ∀ {scope : Scope.{u}} {written} (fields : Fields host scope written),
    Map fields.finish.base scope.base
  | _, _, .empty scope => Map.identityMap scope.base
  | _, _, .extend _ _ suffix => externalBase suffix

theorem external_square {scope : Scope.{u}} {written} (fields : Fields host scope written) :
    fields.finish.parameters.thenMap (externalBase fields) = (basePrefix fields).thenMap scope.parameters := by
  induction fields with
  | empty => rfl
  | extend _ _ _ ih => exact ih

theorem carry_over {origin A : Context.{u}} {scope : Scope.{u}} {written}
    (fields : Fields host scope written) {projection : Map A origin} {parameters : Map scope.total origin}
    {value : Term scope.total A} (over : Over projection parameters value) :
    Over projection ((basePrefix fields).thenMap parameters) (carryTerm fields value) := by
  intro d point
  exact (congrArg (fun map => projection.apply (map.apply point)) (carry_term_name fields value)).trans
    (over ((basePrefix fields).apply point))

theorem carries_bound {origin : Context.{u}} {scope : Scope.{u}} {written} (fields : Fields host scope written)
    (type : TypeForm origin) (parameters : Map scope.total origin)
    (value : Term scope.total type.formed.total) (over : Over type.formed.projection parameters value)
    {index : Nat} (found : scope.locals[index]? = some (.bound ⟨origin, type, parameters⟩ value over)) :
    fields.finish.locals[index + written.length]? = some
      (.bound ⟨origin, type, (basePrefix fields).thenMap parameters⟩ (carryTerm fields value) (carry_over fields over)) := by
  induction fields generalizing index with
  | empty => exact found
  | @extend start written rest formation checked tail ih =>
    have shifted := (ScopeWeakening.bind start formation).locals index
    rw [found] at shifted
    have successor : (start.bind formation).locals[index + 1]? =
        some (.bound ⟨origin, type, (baseProjection formation).thenMap parameters⟩
          (weakenTerm (baseProjection formation) value) (fun point => over ((baseProjection formation).apply point))) :=
      shifted
    have carried := ih ((baseProjection formation).thenMap parameters) (weakenTerm (baseProjection formation) value)
      (fun point => over ((baseProjection formation).apply point)) successor
    have shiftedIndex : index + 1 + rest.length = index + (written :: rest).length := by
      simp only [List.length_cons, Nat.add_assoc, Nat.add_comm 1 rest.length]
    rw [shiftedIndex] at carried
    exact carried

end Prefix

section Application

variable {host : Host.{u}} (scope : Scope.{u}) (domain : Fibrant.{u+1,u} scope.base)
  {P : Context.{u}} (over : Map P scope.total) {rest : List SignatureKaposiKovacsSyntax.RawType}
  (tail : Fields host (boundScope scope domain) rest)

abbrev ApplicationSource (index token : Nat) : RawTerm := .externalApply (.variable index) token

abbrev sourceChange := (basePrefix tail).thenMap (sourceProjection scope domain)

def function : Term tail.finish.total (formation scope domain).formed.total :=
  carryTerm tail (SignatureKaposiKovacsDisplayedDerivedApplication.function scope domain)

theorem function_name :
    (function scope domain tail).name =
      (basePrefix tail).thenMap (SignatureKaposiKovacsDisplayedDerivedApplication.function scope domain).name :=
  carry_term_name tail _

theorem function_over :
    Over (formation scope domain).formed.projection (sourceChange scope domain tail) (function scope domain tail) := by
  intro d point
  rw [function_name]
  exact function_at scope domain ((basePrefix tail).apply point)

theorem variable_checked :
    RawTerm.elaborate host tail.finish (.variable rest.length) = some
      (.bound ⟨scope.total, formation scope domain, sourceChange scope domain tail⟩
        (function scope domain tail) (function_over scope domain tail)) := by
  change tail.finish.locals[rest.length]? = _
  have located := carries_bound tail (formation scope domain) (sourceProjection scope domain)
    (SignatureKaposiKovacsDisplayedDerivedApplication.function scope domain) (function_at scope domain) (index := 0) rfl
  rw [Nat.zero_add] at located
  exact located

/-- Surface argument selection uses the same comparison of reindexed
families as the original raw rule. -/
structure Input (token : Nat) where
  external : Fibrant.{u+1,u} tail.finish.base
  argument : Argument external
  read : host.external.term tail.finish.base token = some ⟨external, argument⟩
  compares : external.reindex tail.finish.parameters = (sourceDomain scope domain).reindex (sourceChange scope domain tail)

theorem external_argument_type :
    (domain.reindex (externalBase tail)).reindex tail.finish.parameters =
      (sourceDomain scope domain).reindex (sourceChange scope domain tail) :=
  (domain.reindex_compose (externalBase tail) tail.finish.parameters).trans
    ((congrArg domain.reindex (external_square tail)).trans
      (domain.reindex_compose scope.parameters (sourceChange scope domain tail)).symm)

variable {token : Nat} (input : Input scope domain tail token)

def sourceArgument : Term tail.finish.total (sourceDomain scope domain).family.total :=
  SignatureLargeApplication.externalArgument (sourceChange scope domain tail) (sourceDomain scope domain)
    (input.compares ▸ ExternalTheory.pullArgument tail.finish.parameters input.argument)

theorem source_argument_over :
    Over (sourceDomain scope domain).family.projection (sourceChange scope domain tail) (sourceArgument scope domain tail input) :=
  SignatureLargeApplication.externalArgument_at (sourceChange scope domain tail) (sourceDomain scope domain) _

abbrev resultType := (TypeForm.universeType (Γ := (scope.underExternal domain).total)).formed

private def forgetUniverse {X : Context.{u}} :
    Map (TypeForm.universeType (Γ := X)).formed.total russellUniverse.{u} :=
  ⟨fun point => point.2, fun _ _ => rfl⟩

def cut : Term tail.finish.total (resultType scope domain).total :=
  SignatureLargeApplication.apply (sourceChange scope domain tail) (resultType scope domain)
    (function scope domain tail) (function_over scope domain tail) (sourceArgument scope domain tail input)
    (source_argument_over scope domain tail input)

def sourceCode : Term tail.finish.total russellUniverse.{u} :=
  (cut scope domain tail input).follow forgetUniverse

def sourceResult : Value tail.finish.total :=
  Value.applyAt (sourceChange scope domain tail) .universeType (function scope domain tail)
    (function_over scope domain tail) (sourceArgument scope domain tail input) (source_argument_over scope domain tail input)

theorem source_accepted :
    RawTerm.elaborate host tail.finish (ApplicationSource rest.length token) = some (sourceResult scope domain tail input) := by
  rw [ApplicationSource, RawTerm.elaborate, variable_checked scope domain tail]
  exact (host.largeApply_iff tail.finish (sourceChange scope domain tail) (sourceDomain scope domain)
    .universeType (function scope domain tail) (function_over scope domain tail) token
    (sourceResult scope domain tail input)).mpr
    ⟨input.external, input.argument, input.compares, input.read, rfl⟩

theorem code_accepted :
    RawTerm.code host tail.finish (ApplicationSource rest.length token) = some (sourceCode scope domain tail input) := by
  change (RawTerm.elaborate host tail.finish (ApplicationSource rest.length token)).bind Host.asCode = _
  rw [source_accepted scope domain tail input]
  rfl

variable (suffix : DisplayedFields tail (fieldErase (generated scope domain over)))

abbrev fieldParameter := suffix.total.previous.thenMap (generated scope domain over).projection

theorem argument_fits {d : Nat} (point : suffix.total.context.At d) :
    (sourceDomain scope domain).family.projection.apply
      ((sourceArgument scope domain tail input).name.apply (suffix.total.erase.apply point)) =
    (nativeParameters scope domain over).apply ((fieldParameter scope domain over tail suffix).apply point) :=
  (source_argument_over scope domain tail input (suffix.total.erase.apply point)).trans
    ((congrArg (fun map => (map.thenMap (sourceProjection scope domain)).apply point) suffix.prefix_commutes).symm.trans
      ((fieldParameter scope domain over tail suffix).apply point).property)

def argumentAtField :
    Map suffix.total.context (arguments scope domain (nativeParameters scope domain over)).family.total :=
  let lift := (sourceDomain scope domain).family.reindexLift (nativeParameters scope domain over)
  liftMap lift (fieldParameter scope domain over tail suffix)
    (suffix.total.erase.thenMap (sourceArgument scope domain tail input).name)
    (argument_fits scope domain over tail input suffix)

theorem argument_at_field :
    (argumentAtField scope domain over tail input suffix).thenMap
      (retain scope domain (nativeParameters scope domain over)).value =
    suffix.total.erase.thenMap (sourceArgument scope domain tail input).name :=
  Map.equal_of_apply_eq fun point =>
    ((sourceDomain scope domain).family.reindexLift (nativeParameters scope domain over)).lift_value
      ((fieldParameter scope domain over tail suffix).apply point)
      ((sourceArgument scope domain tail input).name.apply (suffix.total.erase.apply point))
      (argument_fits scope domain over tail input suffix point)

theorem function_at_field :
    (fieldParameter scope domain over tail suffix).thenMap
      (SignatureKaposiKovacsDisplayedProductRecursion.fieldValue (formation scope domain) over).value =
    suffix.total.erase.thenMap (function scope domain tail).name :=
  (congrArg (fun map => map.thenMap (SignatureKaposiKovacsDisplayedDerivedApplication.function scope domain).name)
    suffix.prefix_commutes).trans
    (congrArg suffix.total.erase.thenMap (function_name scope domain tail).symm)

def applied :
    Witness (predicates scope domain over).family.projection
      ((argumentAtField scope domain over tail input suffix).thenMap (evaluation scope domain over).site) := by
  let eval := evaluation scope domain over
  let lifted := ordinary (a := (arguments scope domain (nativeParameters scope domain over)).family.projection)
    (b := (eval.displayedBody (predicates scope domain over)).family.projection)
    (⟨suffix.total.previous, rfl⟩ : Witness (generated scope domain over).projection
      (fieldParameter scope domain over tail suffix))
    ⟨argumentAtField scope domain over tail input suffix, rfl⟩
  exact ⟨lifted.name.thenMap ((predicates scope domain over).family.reindexFamilyMap eval.site).value,
    congrArg (fun map => map.thenMap eval.site) lifted.reads⟩

theorem application_value :
    (argumentAtField scope domain over tail input suffix).thenMap (evaluation scope domain over).value =
      suffix.total.erase.thenMap (cut scope domain tail input).name := by
  apply Map.equal_of_apply_eq
  intro d point
  have readArg := congrArg (fun map => map.apply point) (argument_at_field scope domain over tail input suffix)
  have readFn := congrArg (fun map => map.apply point) (function_at_field scope domain over tail suffix)
  let binderPoint := suffix.total.erase.apply point
  have rawFits := (source_argument_over scope domain tail input binderPoint).trans
    (function_over scope domain tail binderPoint).symm
  have fieldFits :
      (sourceDomain scope domain).family.projection.apply
          ((retain scope domain (nativeParameters scope domain over)).value.apply
            ((argumentAtField scope domain over tail input suffix).apply point)) =
        ((SignatureKaposiKovacsDisplayedProductRecursion.fieldValue (formation scope domain) over).value.apply
          ((fieldParameter scope domain over tail suffix).apply point)).1 := by
    exact ((congrArg (sourceDomain scope domain).family.projection.apply readArg).trans rawFits).trans
      (congrArg (fun value => value.1) readFn).symm
  exact DependentProduct.evaluate_eq readFn readArg fieldFits rawFits

/-- Form the code at the actual later field context, using the
computed predicate of the original displayed function. -/
def checkedCode : CheckedCode host suffix.total.erase (ApplicationSource rest.length token) :=
  ⟨sourceCode scope domain tail input, code_accepted scope domain tail input,
    ⟨_, codes scope domain over, (applied scope domain over tail input suffix).name,
      (congrArg (fun map => map.thenMap (codes scope domain over)) (applied scope domain over tail input suffix).reads).trans
        (congrArg (fun map => map.thenMap forgetUniverse) (application_value scope domain over tail input suffix))⟩⟩

def run (token : Nat) : Option (CheckedCode host suffix.total.erase (ApplicationSource rest.length token)) := by
  classical
  exact match outcome : host.external.term tail.finish.base token with
  | none => none
  | some ⟨external, argument⟩ =>
    if compares : external.reindex tail.finish.parameters = (sourceDomain scope domain).reindex (sourceChange scope domain tail)
    then some (checkedCode scope domain over tail ⟨external, argument, outcome, compares⟩ suffix)
    else none

theorem run_exact :
    run scope domain over tail suffix token = some (checkedCode scope domain over tail input suffix) := by
  classical
  unfold run
  split
  · rename_i absent
    cases input.read.symm.trans absent
  · rename_i external argument found
    have same := Option.some.inj (found.symm.trans input.read)
    have sameType : external = input.external := congrArg Sigma.fst same
    subst external
    have sameArgument : argument = input.argument := eq_of_heq (Sigma.mk.inj same).2
    subst argument
    exact dite_eq_left input.compares

theorem run_iff {token : Nat} :
    (run scope domain over tail suffix token).isSome ↔ Nonempty (Input scope domain tail token) := by
  constructor
  · intro accepted
    classical
    unfold run at accepted
    split at accepted
    · cases accepted
    · rename_i external argument read
      by_cases agrees : external.reindex tail.finish.parameters =
          (sourceDomain scope domain).reindex (sourceChange scope domain tail)
      · exact ⟨⟨external, argument, read, agrees⟩⟩
      · rw [dite_eq_right agrees] at accepted
        cases accepted
  · rintro ⟨found⟩
    rw [run_exact scope domain over tail found suffix]
    rfl

theorem run_iff_source {token : Nat} :
    (run scope domain over tail suffix token).isSome ↔
      (RawTerm.elaborate host tail.finish (ApplicationSource rest.length token)).isSome := by
  rw [run_iff scope domain over tail suffix]
  constructor
  · rintro ⟨found⟩
    rw [source_accepted scope domain tail found]
    rfl
  · intro accepted
    obtain ⟨result, read⟩ := Option.isSome_iff_exists.mp accepted
    rw [ApplicationSource, RawTerm.elaborate, variable_checked scope domain tail] at read
    obtain ⟨external, input, compares, found, _⟩ := (host.largeApply_iff tail.finish (sourceChange scope domain tail)
      (sourceDomain scope domain) .universeType (function scope domain tail) (function_over scope domain tail)
      token result).mp read
    exact ⟨⟨external, input, found, compares⟩⟩

private def runFamily (family : Formed (SignatureKaposiKovacsDisplayedDerivedApplication.Origin scope domain over))
    (exactFamily : family = generated scope domain over) (suffix : DisplayedFields tail (fieldErase family)) (token : Nat) :
    Option (CheckedCode host suffix.total.erase (ApplicationSource rest.length token)) := by
  subst family
  exact run scope domain over tail suffix token

def runCompiled (other : OtherCodes host) (identities : CodeIdentities host) (locals : Locals host over)
    {domainToken : Nat} (domainRead : host.external.type scope.base domainToken = some domain)
    {step : Step (host := host) (formation scope domain) over}
    (found : SignatureKaposiKovacsDisplayedLocalCompiler.compileField other identities locals
      (SignatureKaposiKovacsDisplayedDerivedApplication.recipe scope domain domainRead) = some step)
    (suffix : DisplayedFields tail (fieldErase step.family)) (token : Nat) :
    Option (CheckedCode host suffix.total.erase (ApplicationSource rest.length token)) :=
  runFamily scope domain over tail step.family
    (SignatureKaposiKovacsDisplayedDerivedApplication.compiled_exact scope domain over other identities locals domainRead found)
    suffix token

theorem run_compiled_iff_source (other : OtherCodes host) (identities : CodeIdentities host) (locals : Locals host over)
    {domainToken token : Nat} (domainRead : host.external.type scope.base domainToken = some domain)
    {step : Step (host := host) (formation scope domain) over}
    (found : SignatureKaposiKovacsDisplayedLocalCompiler.compileField other identities locals
      (SignatureKaposiKovacsDisplayedDerivedApplication.recipe scope domain domainRead) = some step)
    (suffix : DisplayedFields tail (fieldErase step.family)) :
    (runCompiled scope domain over tail other identities locals domainRead found suffix token).isSome ↔
      (RawTerm.elaborate host tail.finish (ApplicationSource rest.length token)).isSome := by
  unfold runCompiled
  generalize (SignatureKaposiKovacsDisplayedDerivedApplication.compiled_exact scope domain over
    other identities locals domainRead found) = exactFamily
  have replay (family : Formed (SignatureKaposiKovacsDisplayedDerivedApplication.Origin scope domain over))
      (accepted : family = generated scope domain over) (display : DisplayedFields tail (fieldErase family)) :
      (runFamily scope domain over tail family accepted display token).isSome ↔
        (RawTerm.elaborate host tail.finish (ApplicationSource rest.length token)).isSome := by
    subst family
    exact run_iff_source scope domain over tail display
  exact replay step.family exactFamily suffix

end Application
end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedOlderApplication
