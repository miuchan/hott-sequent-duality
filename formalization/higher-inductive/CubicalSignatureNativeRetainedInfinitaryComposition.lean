import CubicalSignatureNativeRetainedMixedComposition
import CubicalSignatureNativeRawSmallApplicationRead

namespace NatCubical.Glue.Sections.SignatureNativeRetainedInfinitaryComposition

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsSyntax.ExternalTheory (pullArgument)
open SignatureLexicalTypeClosure (Value)
open SignatureLexicalChartReindex (observeMember observe_lift)
open SignatureSurface (MemberAt SectionAt Term)
open SignatureExternalProducts (Product Argument)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Morphism indices)
open SignatureNativePrefixDisplayPresentation (native)
open SignatureNativePrefixTermExpressions (Substitution)
open SignatureNativePrefixExternalBindings (oldInput)
open SignatureNativePrefixCheckedEndpointBoundaries (CutChart ValueRead)
open SignatureNativeCompiledAttachmentTower (rawSeed)
open SignatureNativeWrittenBinderCharts (SiteChart externalChart)
open SignatureNativeRawValueReads (Realization SubstitutionRead)
open SignatureNativeRawSmallApplicationRead (Selected read read_complete interpret)
open SignatureNativeWrittenApplicationCharts (nativeRead)
open SignatureNativeNestedRetainedGuard (readMember readMember_index reread_native)
open SignatureNativeRetainedPositiveComposition (Operand Retained)
open SignatureNativeRetainedMixedComposition (External Covered)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {result : Morphism site.input (indices P.paths)} (X : P.models.Obj)
  (arity : SiteChart site result (rawSeed (entry := (native P.paths).endpoint) X))

/-- Represent the original retained small-product body in the context
    opened by the checker-selected external domain. The compiler checks
    the body's observation against the actual result of the ordered cut. -/
structure Body {function : RawTerm} {token : Nat} (selected : Selected host scope function token) where
  source : RawTerm
  value : ValueRead (native P.paths).motions host (site.externalBinder selected.external) source
  index : value.index = (oldInput site.parameter selected.external).thenMap result
  raw : Realization X value (externalChart arity selected.external).comparison.cells.forward

namespace Body

variable {X arity} {function : RawTerm} {token : Nat} {selected : Selected host scope function token}
  (body : Body X arity selected)

def Observes : Prop := observeMember selected.member =
  (Substitution.external site selected.argument).lexical.thenMap (observeMember body.value.member)

private def chart (observed : body.Observes) : CutChart (Substitution.external site selected.argument) body.value selected.value :=
  ⟨selected.code, selected.member, rfl, observed⟩

private theorem applied_index (observed : body.Observes) : (interpret selected body.value observed).index = result := by
  apply Morphism.ext
  funext Y
  have prior := Substitution.externalArgument_prior site selected.argument Y
  have atBody := congrArg (fun map => map.map Y) body.index
  exact (congrArg (((Substitution.external site selected.argument).arity.map Y).thenMap) atBody).trans
    (congrArg (fun map => map.thenMap (result.map Y)) prior)

/-- Apply the original host-selected small cut to the raw body and make
    its result available as an operand for any enclosing positive cut. -/
def applyChecked (observed : body.Observes) : Operand (host := host) X arity (.infinitaryApply function token) where
  member := readMember (interpret selected body.value observed)
  index := (readMember_index (interpret selected body.value observed)).trans (body.applied_index observed)
  raw := by
    let cut := SignatureNativeWrittenApplicationCharts.external X arity selected.argument
    let interpreted : Realization X (interpret selected body.value observed) arity.comparison.cells.forward :=
      SubstitutionRead.read X cut body.raw (body.chart observed) selected.checked
    exact ⟨interpreted.expression, interpreted.agrees.trans
      ((congrArg (fun map => map.map X) (reread_native (interpret selected body.value observed))).symm)⟩

theorem apply_lexical (observed : body.Observes) : (body.applyChecked observed).member.lexical = selected.value := rfl

def check : Option (Operand (host := host) X arity (.infinitaryApply function token)) := by
  classical
  exact if observed : body.Observes then some (body.applyChecked observed) else none

theorem check_replays (observed : body.Observes) : body.check = some (body.applyChecked observed) := by
  unfold check
  rw [dite_eq_left observed]

theorem check_iff : body.check.isSome ↔ body.Observes := by
  classical
  by_cases observed : body.Observes
  · simp [body.check_replays observed, observed]
  · simp [check, observed]

end Body

section Registered

variable {Γ : Context.{u}} (product : Product Γ) (body : MemberAt product.body.name)

private def abstractSection : SectionAt (SmallDisplayedProducts.fibrant product.domain product.codomain) :=
  ⟨Term.named (SmallDisplayedProducts.abstract product.domain.family product.codomain.family body.term.name body.atParameter),
    SmallDisplayedProducts.abstract_at product.domain.family product.codomain.family body.term.name body.atParameter⟩

/-- A retained opened section produces a genuine member of its original
    registered small dependent product. -/
def abstract : MemberAt product.form.name :=
  cast (congrArg SectionAt product.form_decodes.symm) (abstractSection product body)

theorem open_abstract : product.openBody (abstract product body) = body.term.name := by
  let represented := abstractSection product body
  have cancelled : cast (congrArg SectionAt product.form_decodes)
      (cast (congrArg SectionAt product.form_decodes.symm) represented) = represented := by simp
  unfold Product.openBody
  change SmallDisplayedProducts.openBody product.domain.family product.codomain.family
    (cast (congrArg SectionAt product.form_decodes) (cast (congrArg SectionAt product.form_decodes.symm) represented)).term.name _ = _
  exact (congrArg (fun after : SectionAt (SmallDisplayedProducts.fibrant product.domain product.codomain) =>
    SmallDisplayedProducts.openBody product.domain.family product.codomain.family after.term.name after.atParameter) cancelled).trans
    (SmallDisplayedProducts.beta product.domain.family product.codomain.family body.term.name body.atParameter)

/-- Executing the real small kernel application of a retained abstraction
    reads the original opened body at the complete selected argument. -/
theorem abstract_cut_observes (argument : Argument product.domain) :
    observeMember (product.apply (abstract product body) argument) = argument.term.name.thenMap (observeMember body) := by
  refine (observe_lift _ _ _ _).trans ?_
  exact congrArg (fun raw => raw.thenMap (Russell.decoded.reindexFamilyMap product.body.name).value)
    ((product.cut_executes (abstract product body) argument).trans
      (congrArg argument.term.name.thenMap (open_abstract product body)))

end Registered

section RegisteredSource

variable {X arity} {function bodySource : RawTerm} {token : Nat} {external : Fibrant.{u+1,u} scope.base}
  (argument : Argument external) (argumentAt : host.external.term scope.base token = some ⟨external, argument⟩)
  (value : ValueRead (native P.paths).motions host (site.externalBinder external) bodySource)

abbrev registeredProduct : Product scope.total := ⟨external.reindex scope.parameters, Term.named value.code⟩

/-- The checked function lookup returns the original kernel member of
    the small product constructed from the retained opened body. -/
abbrev abstractValue : Value scope.total :=
  .core (.member (registeredProduct value).form.name (abstract (registeredProduct value) value.member))

variable (functionAt : RawTerm.elaborate host scope function = some (abstractValue value))
  (registered : host.smallProduct scope.total (registeredProduct value).form.name = some ⟨registeredProduct value, rfl⟩)

def registeredSelection : Selected host scope function token where
  functionValue := abstractValue value
  functionAt := functionAt
  external := external
  argument := argument
  argumentAt := argumentAt
  code := (pullArgument scope.parameters argument).term.name.thenMap value.code
  member := (registeredProduct value).apply (abstract (registeredProduct value) value.member) (pullArgument scope.parameters argument)
  cut := .current (.checked argumentAt (.core _) registered rfl)

private theorem selected_unique (first next : Selected host scope function token) (same : first.value = next.value) : first = next := by
  cases first with
  | mk firstFn firstAt firstDomain firstArgument firstFound firstCode firstMember firstCut =>
    cases next with
    | mk nextFn nextAt nextDomain nextArgument nextFound nextCode nextMember nextCut =>
      have fn := Option.some.inj (firstAt.symm.trans nextAt)
      have argument := Option.some.inj (firstFound.symm.trans nextFound)
      cases fn
      cases argument
      cases same
      rfl

theorem reads_registered : read host scope function token = some (registeredSelection argument argumentAt value functionAt registered) := by
  let expected := registeredSelection argument argumentAt value functionAt registered
  obtain ⟨selected, actual, same⟩ := read_complete expected.checked
  exact actual.trans (congrArg some (selected_unique selected expected same))

variable (index : value.index = (oldInput site.parameter external).thenMap result)
  (raw : Realization X value (externalChart arity external).comparison.cells.forward)

def registeredBody : Body X arity (registeredSelection argument argumentAt value functionAt registered) :=
  ⟨bodySource, value, index, raw⟩

/-- A represented original registered abstraction passes the native
    observation test by the actual small beta rule. -/
theorem registered_observes : (registeredBody argument argumentAt value functionAt registered index raw).Observes :=
  abstract_cut_observes (registeredProduct value) value.member (pullArgument scope.parameters argument)

end RegisteredSource

variable {X arity}
  (bodies : ∀ {function token}, (selected : Selected host scope function token) → Option (Body X arity selected))

/-- Resolve the original ordered small cut, obtain only its represented
    opened body, and check the whole observation at the selected token. -/
def small (function : RawTerm) (token : Nat) : Option (Operand (host := host) X arity (.infinitaryApply function token)) :=
  (read host scope function token).bind fun chosen => (bodies chosen).bind Body.check

theorem small_exact {function : RawTerm} {token : Nat} {outcome : Value scope.total}
    (accepted : RawTerm.elaborate host scope (.infinitaryApply function token) = some outcome) :
    ∃ (selected : Selected host scope function token), read host scope function token = some selected ∧
      selected.value = outcome ∧ small bodies function token = (bodies selected).bind Body.check := by
  obtain ⟨selected, atCut, atValue⟩ := read_complete accepted
  refine ⟨selected, atCut, atValue, ?_⟩
  simp only [small, atCut, Option.bind_some]

theorem small_replays {function : RawTerm} {token : Nat} {selected : Selected host scope function token}
    (atCut : read host scope function token = some selected) {body : Body X arity selected}
    (atBody : bodies selected = some body) (observed : body.Observes) :
    small bodies function token = some (body.applyChecked observed) := by
  simp only [small, atCut, atBody, Option.bind_some, body.check_replays observed]

/-- A registered abstraction at its original host token compiles by
    supplying its opened raw body. The observation follows from beta. -/
theorem small_registered {function bodySource : RawTerm} {token : Nat} {external : Fibrant.{u+1,u} scope.base}
    (argument : Argument external) (argumentAt : host.external.term scope.base token = some ⟨external, argument⟩)
    (value : ValueRead (native P.paths).motions host (site.externalBinder external) bodySource)
    (functionAt : RawTerm.elaborate host scope function = some (abstractValue value))
    (registered : host.smallProduct scope.total (registeredProduct value).form.name = some ⟨registeredProduct value, rfl⟩)
    (index : value.index = (oldInput site.parameter external).thenMap result)
    (raw : Realization X value (externalChart arity external).comparison.cells.forward)
    (atBody : bodies (registeredSelection argument argumentAt value functionAt registered) =
      some (registeredBody argument argumentAt value functionAt registered index raw)) :
    (small bodies function token).isSome :=
  Option.isSome_of_eq_some (small_replays bodies (reads_registered argument argumentAt value functionAt registered)
    atBody (registered_observes argument argumentAt value functionAt registered index raw))

variable (leaves : ∀ source, Option (Operand (host := host) X arity source))

/-- Keep the native mixed compiler's positive and external cases and
    resolve an infinitary operand from the genuine ordered kernel cut. -/
def input : (source : RawTerm) → Option (Operand (host := host) X arity source)
  | .infinitaryApply function token => small bodies function token
  | source => leaves source

variable (positives : ∀ function, Option (Retained (host := host) X arity function))
  (externals : ∀ function token, Option (External (host := host) X arity function token))

abbrev compile := SignatureNativeRetainedMixedComposition.compile (input bodies leaves) positives externals

/-- For a positive application with an infinitary operand, the ordinary
    parent success recovers the original small cut and its lexical
    result. The retained body is checked at that exact chosen token. -/
theorem positive_over_small {head function : RawTerm} {token : Nat} {outcome : Value scope.total}
    (accepted : RawTerm.elaborate host scope (.positiveApply head (.infinitaryApply function token)) = some outcome)
    (atHead : (positives head).isSome)
    (atBody : ∀ (selected : Selected host scope function token), read host scope function token = some selected →
      ∃ body, bodies selected = some body ∧ body.Observes) :
    ∃ answer, compile bodies leaves positives externals (.positiveApply head (.infinitaryApply function token)) = some answer ∧
      answer.member.lexical = outcome := by
  obtain ⟨_, _, _, acceptedChild, _⟩ := (RawTerm.positive_apply_iff host scope head (.infinitaryApply function token) outcome).mp accepted
  obtain ⟨selected, atCut, _⟩ := read_complete acceptedChild
  obtain ⟨body, represented, observed⟩ := atBody selected atCut
  have existsChild := Option.isSome_of_eq_some (small_replays bodies atCut represented observed)
  exact SignatureNativeRetainedMixedComposition.exact (input bodies leaves) positives externals accepted ⟨atHead, existsChild⟩

end
end NatCubical.Glue.Sections.SignatureNativeRetainedInfinitaryComposition
