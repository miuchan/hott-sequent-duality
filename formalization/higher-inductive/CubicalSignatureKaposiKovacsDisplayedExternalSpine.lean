import CubicalSignatureKaposiKovacsDisplayedNestedDerivedApplicationTrace

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedExternalSpine

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureLargeFormations (Formed)
open SignatureLargeApplication (Over)
open SignatureLexicalTypeClosure (TypeAt TypeForm Value)
open SignatureKaposiKovacsSyntax (Scope Host RawType RawTerm)
open SignatureKaposiKovacsBinding (Fields)
open SignatureKaposiKovacsDisplayedTelescope (DisplayedFields FieldContext basePrefix baseProjection fieldErase)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode Locals)
open SignatureKaposiKovacsDisplayedLocalCompiler (OtherCodes CodeIdentities Step compileField)
open SignatureKaposiKovacsDisplayedExternal (sourceDomain Evaluation arguments retain)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe Rules ValueOver fieldValue genericValue)
open SignatureKaposiKovacsDisplayedRules (predicatesFor)
open SignatureKaposiKovacsDisplayedOlderApplication (carryTerm carry_term_name carry_over carries_bound)
open SignatureKaposiKovacsDisplayedNestedDerivedApplication
  (Input nativeCut native_cut_at nativeValue native_accepted originalArgument source_fits applyDisplayed apply_displayed_value)

universe u

noncomputable section

set_option genSizeOf false in
/-- A finite sequence of genuine external binders ending in the
universe. Each binder is checked in the extension of its predecessor. -/
inductive Shape (host : Host.{u}) : ∀ (scope : Scope.{u}), RawType → TypeForm scope.total → Type (u+2) where
  | done (scope : Scope.{u}) : Shape host scope .typeUniverse .universeType
  | external {scope token written domain body} (read : host.external.type scope.base token = some domain)
      (tail : Shape host (scope.underExternal domain) written body) :
      Shape host scope (.externalProduct token written) (.externalProduct (sourceDomain scope domain) body)

namespace Shape

variable {host : Host.{u}}

def recipe : ∀ {scope : Scope.{u}} {written} {type : TypeForm scope.total},
    Shape host scope written type → Recipe host scope written type
  | _, _, _, .done scope => .universeType scope
  | _, _, _, .external read tail => .external read (recipe tail)

def ofRecipe : ∀ {scope : Scope.{u}} {written} {type : TypeForm scope.total},
    Recipe host scope written type → Option (Shape host scope written type)
  | _, _, _, .universeType scope => some (.done scope)
  | _, _, _, .external read tail => (ofRecipe tail).map (.external read)
  | _, _, _, _ => none

theorem of_recipe {scope : Scope.{u}} {written} {type : TypeForm scope.total} (shape : Shape host scope written type) :
    ofRecipe shape.recipe = some shape := by
  induction shape with
  | done => rfl
  | external _ _ ih => simp only [recipe, ofRecipe, ih, Option.map_some]

def length : ∀ {scope : Scope.{u}} {written} {type : TypeForm scope.total}, Shape host scope written type → Nat
  | _, _, _, .done _ => 0
  | _, _, _, .external _ tail => tail.length + 1

private def universeCode {scope : Scope.{u}} :
    Map (TypeForm.universeType (Γ := scope.total)).formed.total russellUniverse.{u} :=
  ⟨fun point => point.2, fun _ _ => rfl⟩

section Geometry

variable {scope : Scope.{u}} {P Q : Context.{u}} {over : Map P scope.total}

abbrev codeAt (value : ValueOver (.universeType (Γ := scope.total)) over Q) :=
  value.value.thenMap (universeCode (scope := scope))

variable {domain : Fibrant.{u+1,u} scope.base} {body : TypeForm (scope.underExternal domain).total}
  (value : ValueOver (.externalProduct (sourceDomain scope domain) body) over Q)

abbrev entered := (retain scope domain (value.prior.thenMap over)).value

abbrev next := genericValue (scope := scope.underExternal domain) body (entered value)

abbrev evaluate := SignatureKaposiKovacsDisplayedNestedDerivedApplication.evaluate (body := body.formed) value.value value.agrees

end Geometry

/-- The product bodies are the recursively generated predicates in
their actual contextual sites. The universe is interpreted by its
predicate fibration at the original code. -/
def family : ∀ {scope : Scope.{u}} {written} {type : TypeForm scope.total},
    Shape host scope written type → ∀ {P Q : Context.{u}} {over : Map P scope.total},
    ValueOver type over Q → Fibrant.{u+1,u+1} Q
  | _, _, _, .done _, _, _, _, value => predicatesFor (codeAt value)
  | _, _, _, .external _ tail, _, _, _, value => (evaluate value).displayProduct (family tail (next value))

theorem generated_exact (rules : Rules host) {scope : Scope.{u}} {written} {type : TypeForm scope.total}
    (shape : Shape host scope written type) {P Q : Context.{u}} {over : Map P scope.total}
    (environment : rules.Env scope over) (value : ValueOver type over Q) :
    rules.display shape.recipe environment value = some (.large (shape.family value)) := by
  induction shape generalizing P Q with
  | done => rfl
  | @external scope token written domain body read tail ih =>
    let retained := retain scope domain (value.prior.thenMap over)
    let inherited := rules.enterExternal read environment
      ((arguments scope domain (value.prior.thenMap over)).family.projection.thenMap value.prior)
      retained.value (Map.equal_of_apply_eq retained.over)
    have recursive := ih inherited (next value)
    change (rules.display tail.recipe inherited (next value)).map _ = _
    rw [recursive]
    rfl

end Shape

/-- Reconstruct the very left-associated application in source order. -/
def apply : RawTerm → List Nat → RawTerm
  | head, [] => head
  | head, argument :: tail => apply (.externalApply head argument) tail

theorem apply_append (head : RawTerm) (first tail : List Nat) :
    apply head (first ++ tail) = apply (apply head first) tail := by
  induction first generalizing head with
  | nil => rfl
  | cons _ _ ih => exact ih _

/-- Recognize variable-headed external application syntax with its
original argument order. -/
def parse : RawTerm → Option (Nat × List Nat)
  | .variable index => some (index, [])
  | .externalApply function token => (parse function).map fun (index, earlier) => (index, earlier ++ [token])
  | _ => none

theorem parse_exact (source : RawTerm) {index : Nat} {arguments : List Nat}
    (found : parse source = some (index, arguments)) :
    apply (.variable index) arguments = source := by
  induction source generalizing index arguments with
  | «variable» old =>
    change some (old, []) = some (index, arguments) at found
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj found)
    rfl
  | externalApply function token ih =>
    obtain ⟨⟨slot, earlier⟩, checked, exactArgs⟩ := Option.map_eq_some_iff.mp found
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj exactArgs
    rw [apply_append, ih checked]
    rfl
  | _ => cases found

section Cursor

variable {host : Host.{u}} {scope current : Scope.{u}} {written : RawType} {type : TypeForm scope.total}
  {P Q R : Context.{u}} {over : Map P scope.total} (shape : Shape host scope written type)
  (value : ValueOver type over Q) (erase : Map R current.total) (source : RawTerm)

/-- The cursor retains both the actual lexical expression read at the
current scope and the displayed witness over its exact original value. -/
structure Cursor where
  change : Map current.total scope.total
  term : Term current.total type.formed.total
  atChange : Over type.formed.projection change term
  sourceRead : RawTerm.elaborate host current source = some (.bound ⟨scope.total, type, change⟩ term atChange)
  displayed : Map R (shape.family value).family.total
  reads : displayed.thenMap ((shape.family value).family.projection.thenMap value.value) = erase.thenMap term.name

namespace Cursor

variable {shape value erase source}
  (cursor : Cursor shape value erase source)

def finish {scope : Scope.{u}} {Q : Context.{u}} {over : Map P scope.total}
    {value : ValueOver (.universeType (Γ := scope.total)) over Q}
    (cursor : Cursor (.done (host := host) scope) value erase source) : CheckedCode host erase source := by
  let code := cursor.term.follow (Shape.universeCode (scope := scope))
  refine ⟨code, ?_, ⟨_, Shape.codeAt value, cursor.displayed, ?_⟩⟩
  · change (RawTerm.elaborate host current source).bind Host.asCode = some code
    rw [cursor.sourceRead]
    rfl
  · exact congrArg (fun name => name.thenMap (Shape.universeCode (scope := scope))) cursor.reads

variable {domain : Fibrant.{u+1,u} scope.base} {body : TypeForm (scope.underExternal domain).total}
  {typeToken : Nat} {read : host.external.type scope.base typeToken = some domain}
  {tail : Shape host (scope.underExternal domain) written body}
  {value : ValueOver (.externalProduct (sourceDomain scope domain) body) over Q}
  (cursor : Cursor (.external read tail) value erase source)
  {token : Nat} (input : Input (host := host) current ((sourceDomain scope domain).reindex cursor.change) token)

private def argument := originalArgument current (sourceDomain scope domain) cursor.change input

private def stepResult := nativeCut current (body := body) (sourceDomain scope domain) cursor.change input cursor.term cursor.atChange

private theorem step_check :
    RawTerm.elaborate host current (.externalApply source token) =
      some (nativeValue current (sourceDomain scope domain) cursor.change input cursor.term cursor.atChange) := by
  rw [RawTerm.elaborate, cursor.sourceRead]
  exact native_accepted current (sourceDomain scope domain) cursor.change input cursor.term cursor.atChange

private theorem fits :
    (erase.thenMap (argument cursor input).name).thenMap (sourceDomain scope domain).family.projection =
      cursor.displayed.thenMap (((Shape.external read tail).family value).family.projection.thenMap (value.prior.thenMap over)) :=
  source_fits (body := body.formed) value.value value.agrees (tail.family (Shape.next value)) cursor.displayed erase
    cursor.change cursor.term cursor.atChange input cursor.reads

def step : Cursor tail (Shape.next value) erase (.externalApply source token) where
  change := (argument cursor input).name
  term := stepResult cursor input
  atChange := native_cut_at current (sourceDomain scope domain) cursor.change input cursor.term cursor.atChange
  sourceRead := step_check cursor input
  displayed := (applyDisplayed (body := body.formed) value.value value.agrees (tail.family (Shape.next value))
    cursor.displayed (erase.thenMap (argument cursor input).name) (fits cursor input)).name
  reads := apply_displayed_value (body := body.formed) value.value value.agrees (tail.family (Shape.next value))
    cursor.displayed (erase.thenMap (argument cursor input).name) (fits cursor input) erase
    cursor.change cursor.term cursor.atChange input cursor.reads rfl

/-- Check each supplied external argument in the current raw scope.
The next cursor ties its dependent domain to the preceding cut. -/
def run : ∀ {scope : Scope.{u}} {written} {type : TypeForm scope.total}
    {shape : Shape host scope written type} {P Q : Context.{u}} {over : Map P scope.total}
    {value : ValueOver type over Q} {source : RawTerm},
    Cursor shape value erase source → (tokens : List Nat) → Option (CheckedCode host erase (apply source tokens))
  | _, _, _, .done _, _, _, _, _, _, cursor, [] => some cursor.finish
  | _, _, _, .external (domain := domain) _ _, _, _, _, _, _source, cursor, token :: tokens => do
    let input ← Input.find current host ((sourceDomain _ domain).reindex cursor.change) token
    run (cursor.step input) tokens
  | _, _, _, _, _, _, _, _, _, _, _ => none
termination_by structural _scope _written _type _shape _P _Q _over _value _source _cursor tokens => tokens

private theorem code_rejected {source : RawTerm}
    (missing : RawTerm.elaborate host current source = none) :
    ∀ tokens, RawTerm.code host current (apply source tokens) = none
  | [] => by rw [apply]; exact congrArg (fun result => result.bind Host.asCode) missing
  | token :: tokens => code_rejected (source := .externalApply source token) (by
      rw [RawTerm.elaborate, missing]
      rfl) tokens

/-- On an external telescope ending in the universe, recursive
displayed application succeeds exactly when native code synthesis does. -/
theorem run_iff_source : ∀ {scope : Scope.{u}} {written} {type : TypeForm scope.total}
    {shape : Shape host scope written type} {P Q : Context.{u}} {over : Map P scope.total}
    {value : ValueOver type over Q} {source : RawTerm}
    (cursor : Cursor shape value erase source) (tokens : List Nat),
    (cursor.run tokens).isSome ↔ (RawTerm.code host current (apply source tokens)).isSome
  | _, _, _, .done _, _, _, _, _, _, cursor, [] => by
    rw [show RawTerm.code host current (apply _ []) = some cursor.finish.code from cursor.finish.checked]
    rfl
  | _, _, _, .done _, _, _, _, _, source, cursor, token :: tokens => by
    have missing : RawTerm.elaborate host current (.externalApply source token) = none := by
      rw [RawTerm.elaborate, cursor.sourceRead, Option.bind_eq_bind, Option.bind_some]
      unfold Host.largeApply
      cases host.external.term current.base token <;> rfl
    change false = true ↔ (RawTerm.code host current (apply (.externalApply source token) tokens)).isSome
    rw [code_rejected missing tokens]
    rfl
  | _, _, _, .external _ _, _, _, _, _, source, cursor, [] => by
    change false = true ↔ ((RawTerm.elaborate host current source).bind Host.asCode).isSome
    rw [cursor.sourceRead]
    rfl
  | scope, _, _, .external (domain := domain) (body := body) _ _, _, _, _, _, source, cursor, token :: tokens => by
    let expected := (sourceDomain scope domain).reindex cursor.change
    cases selected : Input.find current host expected token with
    | none =>
      have missing : RawTerm.elaborate host current (.externalApply source token) = none := by
        cases chosen : RawTerm.elaborate host current (.externalApply source token) with
        | none => rfl
        | some result =>
          rw [RawTerm.elaborate, cursor.sourceRead] at chosen
          obtain ⟨external, argument, compares, read, _⟩ :=
            (host.largeApply_iff current cursor.change (sourceDomain scope domain) body cursor.term cursor.atChange
              token result).mp chosen
          let input : Input (host := host) current expected token := ⟨external, argument, read, compares⟩
          cases selected.symm.trans (Input.find_exact current input)
      change ((Input.find current host expected token).bind fun input =>
        (cursor.step input).run tokens).isSome ↔
        (RawTerm.code host current (apply (.externalApply source token) tokens)).isSome
      rw [selected, code_rejected missing tokens]
      rfl
    | some input =>
      change ((Input.find current host expected token).bind fun input =>
        (cursor.step input).run tokens).isSome ↔
        (RawTerm.code host current (apply (.externalApply source token) tokens)).isSome
      rw [selected]
      exact run_iff_source (cursor.step input) tokens
termination_by structural _scope _written _type _shape _P _Q _over _value _source _cursor tokens => tokens

end Cursor
end Cursor
section Field

variable {host : Host.{u}} {scope : Scope.{u}} {written : RawType} {type : TypeForm scope.total}
  {P : Context.{u}} {over : Map P scope.total} (shape : Shape host scope written type)

abbrev generated : Formed (FieldContext type over) := .large (shape.family (fieldValue type over))

theorem compiled_exact (other : OtherCodes host) (identities : CodeIdentities host) (locals : Locals host over)
    {step : Step (host := host) type over}
    (found : compileField other identities locals shape.recipe = some step) :
    step.family = generated (over := over) shape := by
  cases shape with
  | done scope =>
    have same : compileField other identities locals (Shape.done (host := host) scope).recipe =
        some ⟨SignatureKaposiKovacsDisplayedUniverse.universeDisplay scope over, locals.bindUniverse⟩ := rfl
    have reads : SignatureKaposiKovacsDisplayedUniverse.fieldCode scope over =
        Shape.codeAt (fieldValue .universeType over) := Map.equal_of_apply_eq fun _ => rfl
    exact (congrArg Step.family (Option.some.inj (found.symm.trans same))).trans
      (congrArg (fun name => Formed.large (predicatesFor name)) reads)
  | @external scope token body domain codomain read tail =>
    let selected := Shape.external read tail
    let current := generated (over := over) selected
    have recovered := Shape.generated_exact (SignatureKaposiKovacsDisplayedLocalCompiler.rules other identities)
      selected locals (fieldValue (.externalProduct (sourceDomain scope domain) codomain) over)
    have same : compileField other identities locals selected.recipe =
        some ⟨current, locals.bind current none⟩ :=
      congrArg (fun chosen => chosen.map (fun family => (⟨family, locals.bind family none⟩ : Step _ _))) recovered
    exact congrArg Step.family (Option.some.inj (found.symm.trans same))

variable {rest : List RawType} (tail : Fields host (scope.bind type) rest)
  (suffix : DisplayedFields tail (fieldErase (generated (over := over) shape)))

def rootCursor : Cursor shape (fieldValue type over) suffix.total.erase (.variable rest.length) := by
  let function := Value.boundTerm (TypeAt.here type)
  let parameter := baseProjection type
  have projects : Over type.formed.projection parameter function :=
    Value.boundTerm_over (TypeAt.here type)
  refine ⟨(basePrefix tail).thenMap parameter, carryTerm tail function, carry_over tail projects, ?_,
    suffix.total.previous, ?_⟩
  · have original := carries_bound tail type parameter function projects (index := 0) rfl
    rw [Nat.zero_add] at original
    exact original
  · exact (congrArg (fun map => map.thenMap function.name) suffix.prefix_commutes).trans
      (congrArg suffix.total.erase.thenMap (carry_term_name tail function).symm)

def runField (family : Formed (FieldContext type over))
    (same : family = generated (over := over) shape) (suffix : DisplayedFields tail (fieldErase family))
    (tokens : List Nat) : Option (CheckedCode host suffix.total.erase (apply (.variable rest.length) tokens)) := by
  subst family
  exact (rootCursor shape tail suffix).run tokens

def runCompiled (other : OtherCodes host) (identities : CodeIdentities host) (locals : Locals host over)
    {step : Step (host := host) type over} (found : compileField other identities locals shape.recipe = some step)
    (suffix : DisplayedFields tail (fieldErase step.family)) (tokens : List Nat) :
    Option (CheckedCode host suffix.total.erase (apply (.variable rest.length) tokens)) :=
  runField shape tail step.family (compiled_exact shape other identities locals found) suffix tokens

theorem run_compiled_iff_source (other : OtherCodes host) (identities : CodeIdentities host) (locals : Locals host over)
    {step : Step (host := host) type over} (found : compileField other identities locals shape.recipe = some step)
    (suffix : DisplayedFields tail (fieldErase step.family)) (tokens : List Nat) :
    (runCompiled shape tail other identities locals found suffix tokens).isSome ↔
      (RawTerm.code host tail.finish (apply (.variable rest.length) tokens)).isSome := by
  have exactFamily (family : Formed (FieldContext type over)) (same : family = generated (over := over) shape)
      (suffix : DisplayedFields tail (fieldErase family)) :
      (runField shape tail family same suffix tokens).isSome ↔
        (RawTerm.code host tail.finish (apply (.variable rest.length) tokens)).isSome := by
    subst family
    exact (rootCursor shape tail suffix).run_iff_source tokens
  exact exactFamily step.family (compiled_exact shape other identities locals found) suffix

end Field

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedExternalSpine

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedCompilationTrace

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCompiler (OtherCodes CodeIdentities)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureKaposiKovacsDisplayedExternalSpine (Shape apply runCompiled run_compiled_iff_source)

noncomputable section

variable {host : Host.{u}} {other : OtherCodes host} {identities : CodeIdentities host}
  {last : Scope.{u}} {context : Context.{u}} {erase : Map context last.total}

/-- Resolve a finite external spine from the actual accepted field and
its retained suffix. The caller supplies only the written arguments. -/
def FieldSuffix.applyExternalSpine
    (reference : FieldSuffix other identities last context erase) (tokens : List Nat) :
    Option (CheckedCode host erase (apply (.variable reference.rest.length) tokens)) :=
  (Shape.ofRecipe (Recipe.ofDerives reference.field.source)).bind fun shape =>
    have same : Recipe.ofDerives reference.field.source = shape.recipe :=
      eq_of_heq (Recipe.source_unique _ _)
    (runCompiled shape reference.original other identities reference.field.locals
      (same ▸ reference.field.accepted) reference.displayed tokens).map reference.retainCode

theorem FieldSuffix.applyExternalSpine_iff_source
    (reference : FieldSuffix other identities last context erase)
    (shape : Shape host reference.field.scope reference.field.written reference.field.type) (tokens : List Nat) :
    (reference.applyExternalSpine tokens).isSome ↔
      (RawTerm.code host last (apply (.variable reference.rest.length) tokens)).isSome := by
  have equal : Recipe.ofDerives reference.field.source = shape.recipe := eq_of_heq (Recipe.source_unique _ _)
  have shapeRead : Shape.ofRecipe (Recipe.ofDerives reference.field.source) = some shape :=
    (congrArg Shape.ofRecipe equal).trans shape.of_recipe
  unfold FieldSuffix.applyExternalSpine
  rw [shapeRead, Option.bind_some, Option.isSome_map]
  have reads := run_compiled_iff_source shape reference.original other identities reference.field.locals
    (equal ▸ reference.field.accepted) reference.displayed tokens
  exact reads.trans (by rw [reference.nativeEnd])

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedCompilationTrace
