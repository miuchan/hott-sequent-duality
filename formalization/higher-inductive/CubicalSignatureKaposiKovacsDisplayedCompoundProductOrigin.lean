import CubicalSignatureKaposiKovacsDisplayedProductOrigin
import CubicalSignatureKaposiKovacsDisplayedRecursiveArgumentRuntime

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedInfinitaryCodes.ProductOrigin

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode Locals)
open SignatureKaposiKovacsDisplayedLocalCompiler (OtherCodes CodeIdentities rules)
open SignatureKaposiKovacsDisplayedCompilationTrace (FieldSuffix)
open SignatureKaposiKovacsDisplayedDecodedSpine (Shape Plan Reading compiled_family)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe ValueOver fieldValue)
open SignatureKaposiKovacsDisplayedMixedSpine.Shape (externalNext positiveNext positiveArgument positiveFamily)
open SignatureKaposiKovacsDisplayedExternal (arguments retain)
open SignatureLexicalTypeClosure (TypeForm)

universe u

noncomputable section

variable {host : Host.{u}} (other : OtherCodes host) (identities : CodeIdentities host)

section Terminal

variable {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total}
  (locals : Locals host over)

/-- Recognize the actual terminal code and its exact chosen predicate as an original small product. -/
def ofTerminal {source : RawTerm} (checked : CheckedCode host over source) : Option (ProductOrigin host) := by
  classical
  exact match source, checked with
  | .infinitaryProduct token body, committed =>
    ((host.external.type scope.base token).attach).bind fun selected =>
      (bodyAt other locals selected.val body).bind fun read =>
        let origin : ProductOrigin host := ⟨scope, P, over, token, body, selected.val, selected.property, read⟩
        if committed = origin.code then some origin else none
  | _, _ => none

theorem ofTerminal_replays {token : Nat} {source : RawTerm} {domain : Fibrant.{u+1,u} scope.base}
    (external : host.external.type scope.base token = some domain)
    {body : CheckedCode host (scope := scope.underExternal domain) (retain scope domain over).value source}
    (found : bodyAt other locals domain source = some body) :
    ofTerminal other locals (compile over external body) = some ⟨scope, P, over, token, source, domain, external, body⟩ := by
  unfold ofTerminal
  dsimp only
  rw (config := { transparency := .default }) [Option.attach_eq_some _ ⟨domain, external⟩, Option.bind_some, found, Option.bind_some]
  exact ite_eq_left rfl

/-- A successful terminal recovery preserves the original scope and the exact checked code and witness. -/
theorem ofTerminal_checked {source : RawTerm} (checked : CheckedCode host over source)
    {origin : ProductOrigin host} (found : ofTerminal other locals checked = some origin) :
    origin.scope = scope ∧ HEq origin.over over ∧ HEq origin.code checked := by
  classical
  cases source <;> try cases found
  case infinitaryProduct token bodySource =>
    unfold ofTerminal at found
    dsimp only at found
    obtain ⟨domain, _, first⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨body, _, next⟩ := Option.bind_eq_some_iff.mp first
    let candidate : ProductOrigin host := ⟨scope, P, over, token, bodySource, domain.val, domain.property, body⟩
    change (if checked = candidate.code then some candidate else none) = some origin at next
    by_cases accepted : checked = candidate.code
    · rw [ite_eq_left accepted] at next
      have same : origin = candidate := (Option.some.inj next).symm
      subst origin
      exact ⟨rfl, HEq.rfl, heq_of_eq accepted.symm⟩
    · rw [ite_eq_right accepted] at next
      cases next

end Terminal

/-- Follow the checked large product plan into its actual terminal environment.
    The native and displayed binder maps are those used by the original compiler. -/
def ofPlan : ∀ {scope : Scope.{u}} {written : RawType} {type : TypeForm scope.total}
    {shape : Shape host scope written type} {P Q : Context.{u}} {over : Map P scope.total}
    {value : ValueOver type over Q}, (plan : Plan shape value) → Locals host over → Option (ProductOrigin host)
  | _, _, _, _, _, _, _, _, @Plan.done _ _ _ _ read _ _ _ _ witness, locals =>
    ofTerminal other locals ⟨_, read, witness⟩
  | _, _, _, _, _, _, _, _, .identity _ _, _ => none
  | _, _, _, _, _, _, _, _, @Plan.external _ scope _ _ domain _ readDomain _ _ _ over value tail, locals =>
    let retained := retain scope domain (value.prior.thenMap over)
    let prefixMap := (arguments scope domain (value.prior.thenMap over)).family.projection.thenMap value.prior
    let inherited := (rules other identities).enterExternal readDomain locals
      prefixMap retained.value (Map.equal_of_apply_eq retained.over)
    ofPlan tail inherited
  | _, _, _, _, _, _, _, _, @Plan.positive _ _ _ _ _ _ readCode _ _ _ _ value witness tail, locals =>
    let inherited := (rules other identities).enterPositive readCode locals
      (positiveArgument value) (positiveFamily value witness)
    ofPlan tail inherited
termination_by structural _ _ _ _ _ _ _ _ plan _ => plan

section Field

variable {last : Scope.{u}} {R : Context.{u}} {erase : Map R last.total}
  (reference : FieldSuffix other identities last R erase)

/-- A plan selected from the accepted field, with the actual generated display it denotes. -/
structure AcceptedPlan where
  shape : Shape host reference.field.scope reference.field.written reference.field.type
  plan : Plan shape (fieldValue reference.field.type reference.field.over)
  actualFamily : reference.field.generated.family = plan.family

def AcceptedPlan.read : Option (AcceptedPlan other identities reference) :=
  (Shape.ofRecipe (Recipe.ofDerives reference.field.source)).bind fun shape =>
    (Plan.read other identities shape reference.field.locals (fieldValue reference.field.type reference.field.over)).attach.map fun exactRead =>
      let original := Recipe.ofDerives reference.field.source
      have same : original = shape.recipe := eq_of_heq (Recipe.source_unique _ _)
      ⟨shape, exactRead.val, compiled_family exactRead.val other identities reference.field.locals exactRead.property
        (same ▸ reference.field.accepted)⟩

theorem AcceptedPlan.read_replays (chosen : AcceptedPlan other identities reference)
    (shape : Shape.ofRecipe (Recipe.ofDerives reference.field.source) = some chosen.shape)
    (read : Plan.read other identities chosen.shape reference.field.locals
      (fieldValue reference.field.type reference.field.over) = some chosen.plan) :
    AcceptedPlan.read other identities reference = some chosen := by
  rcases chosen with ⟨shapeValue, plan, actual⟩
  unfold AcceptedPlan.read
  rw [shape, Option.bind_some]
  rw [Option.attach_eq_some _ ⟨plan, read⟩]
  rfl

/-- Recover the original product of the terminal member of an accepted, possibly mixed, declaration. -/
def ofCompoundFieldSuffix : Option (ProductOrigin host) :=
  (AcceptedPlan.read other identities reference).bind fun actual => ofPlan other identities actual.plan reference.field.locals

theorem ofCompoundFieldSuffix_replays {chosen : AcceptedPlan other identities reference}
    (found : AcceptedPlan.read other identities reference = some chosen) :
    ofCompoundFieldSuffix other identities reference = ofPlan other identities chosen.plan reference.field.locals := by
  unfold ofCompoundFieldSuffix
  rw [found, Option.bind_some]

end Field

section CompoundRead

open SignatureKaposiKovacsDisplayedRecursiveArgument (parse)

variable {current : Scope.{u}} {E : Context.{u}} {over : Map E current.total} {source : RawTerm}
  (productOrigins : Nat → Option (ProductOrigin host)) (function : Reading host over source)

/-- The written compound spine identifies a candidate declaration. The selected bound reading
    then rechecks its native origin and displayed witness through `ProductOrigin.readInput`. -/
def readCompoundApplication (token : Nat) : Option (Reading host over (.infinitaryApply source token)) :=
  (parse source).bind fun spine => (productOrigins spine.1).bind fun origin => origin.readApplication function token

theorem readCompoundApplication_replays {slot : Nat} {steps : List SignatureKaposiKovacsDisplayedRecursiveArgument.Argument}
    {origin : ProductOrigin host} (token : Nat) (parsed : parse source = some (slot, steps))
    (retained : productOrigins slot = some origin) :
    readCompoundApplication productOrigins function token = origin.readApplication function token := by
  unfold readCompoundApplication
  rw [parsed, Option.bind_some, retained, Option.bind_some]

/-- The only additional dispatch is origin selection. Actual inputs and outputs still come from checked replays. -/
theorem readCompoundApplication_iff (token : Nat) (result : Reading host over (.infinitaryApply source token)) :
    readCompoundApplication productOrigins function token = some result ↔
      ∃ (slot : Nat) (steps : List SignatureKaposiKovacsDisplayedRecursiveArgument.Argument) (origin : ProductOrigin host)
        (input : Input origin over source),
        parse source = some (slot, steps) ∧ productOrigins slot = some origin ∧
        readInput origin function = some input ∧ input.readApplication token = some result := by
  unfold readCompoundApplication readApplication
  constructor
  · intro actual
    obtain ⟨⟨slot, steps⟩, parsed, rest⟩ := Option.bind_eq_some_iff.mp actual
    obtain ⟨origin, retained, next⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨input, aligned, computed⟩ := Option.bind_eq_some_iff.mp next
    exact ⟨slot, steps, origin, input, parsed, retained, aligned, computed⟩
  · rintro ⟨slot, steps, origin, input, parsed, retained, aligned, computed⟩
    exact Option.bind_eq_some_iff.mpr ⟨(slot, steps), parsed,
      Option.bind_eq_some_iff.mpr ⟨origin, retained, Option.bind_eq_some_iff.mpr ⟨input, aligned, computed⟩⟩⟩

/-- A core result has no retained bound-function input for this fallback. -/
theorem readCompoundApplication_core_declines (token : Nat)
    {entry : SignatureSurface.Synthesized current.total}
    (core : RawTerm.elaborate host current source = some (.core entry)) :
    readCompoundApplication productOrigins function token = none := by
  cases found : readCompoundApplication productOrigins function token with
  | none => rfl
  | some actual =>
    obtain ⟨_, _, _, input, _, _, _, _⟩ := (readCompoundApplication_iff productOrigins function token actual).mp found
    cases Option.some.inj (input.checked.symm.trans core)

/-- An actual successful compound declaration lookup yields the exact native elaboration. -/
theorem readCompoundApplication_checked {token : Nat} {result : Reading host over (.infinitaryApply source token)}
    (_found : readCompoundApplication productOrigins function token = some result) :
    RawTerm.elaborate host current (.infinitaryApply source token) = some result.lexical := result.checked

end CompoundRead

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedInfinitaryCodes.ProductOrigin
