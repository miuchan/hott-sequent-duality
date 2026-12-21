import CubicalSignatureKaposiKovacsDisplayedExternalSpine
import CubicalSignatureKaposiKovacsDisplayedMixedArgument
import CubicalSignatureKaposiKovacsDisplayedOlderPositiveTracked

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedMixedSpine

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureLargeFormations (Formed)
open SignatureLexicalTypeClosure (TypeAt TypeForm Value)
open SignatureKaposiKovacsSyntax (Scope Host RawType RawTerm)
open SignatureKaposiKovacsBinding (Fields)
open SignatureKaposiKovacsDisplayedTelescope (DisplayedFields FieldContext baseProjection basePrefix fieldErase)
open SignatureKaposiKovacsDisplayedLocalCodes (Locals CodeWitness CheckedCode)
open SignatureKaposiKovacsDisplayedLocalCompiler (OtherCodes CodeIdentities Step compileField evaluatedCode)
open SignatureKaposiKovacsDisplayedExternal (sourceDomain arguments retain)
open SignatureKaposiKovacsDisplayedPositive (ContextualData PositiveData)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe Rules ValueOver fieldValue genericValue)
open SignatureKaposiKovacsDisplayedRules (predicatesFor)
open SignatureLargeApplication (Over)
open SignatureKaposiKovacsDisplayedOlderApplication (carryTerm carry_term_name carry_over carries_bound)
open SignatureKaposiKovacsDisplayedNestedDerivedApplication
  (Input nativeCut native_cut_at nativeValue native_accepted originalArgument source_fits applyDisplayed apply_displayed_value)

universe u

noncomputable section

set_option genSizeOf false in
/-- A checked sequence can interleave external binders and positive
binders. The final universe is the only code-producing result. -/
inductive Shape (host : Host.{u}) : ∀ (scope : Scope.{u}), RawType → TypeForm scope.total → Type (u+2) where
  | done (scope : Scope.{u}) : Shape host scope .typeUniverse .universeType
  | external {scope token written domain body} (read : host.external.type scope.base token = some domain)
      (tail : Shape host (scope.underExternal domain) written body) :
      Shape host scope (.externalProduct token written) (.externalProduct (sourceDomain scope domain) body)
  | positive {scope token written code body} (read : RawTerm.code host scope token = some code)
      (tail : Shape host (scope.decoded code) written body) :
      Shape host scope (.positiveProduct token written) (.inductiveProduct code body)

namespace Shape

variable {host : Host.{u}}

def recipe : ∀ {scope : Scope.{u}} {written} {type : TypeForm scope.total},
    Shape host scope written type → Recipe host scope written type
  | _, _, _, .done scope => .universeType scope
  | _, _, _, .external read tail => .external read (recipe tail)
  | _, _, _, .positive read tail => .positive read (recipe tail)

def ofRecipe : ∀ {scope : Scope.{u}} {written} {type : TypeForm scope.total},
    Recipe host scope written type → Option (Shape host scope written type)
  | _, _, _, .universeType scope => some (.done scope)
  | _, _, _, .external read tail => (ofRecipe tail).map (.external read)
  | _, _, _, .positive read tail => (ofRecipe tail).map (.positive read)
  | _, _, _, _ => none

theorem of_recipe {scope : Scope.{u}} {written} {type : TypeForm scope.total} (shape : Shape host scope written type) :
    ofRecipe shape.recipe = some shape := by
  induction shape with
  | done => rfl
  | external _ _ ih => simp only [recipe, ofRecipe, ih, Option.map_some]
  | positive _ _ ih => simp only [recipe, ofRecipe, ih, Option.map_some]

section Geometry

variable {scope : Scope.{u}} {P Q : Context.{u}} {over : Map P scope.total}

def universeCode : Map (TypeForm.universeType (Γ := scope.total)).formed.total russellUniverse.{u} :=
  ⟨fun point => point.2, fun _ _ => rfl⟩

abbrev codeAt (value : ValueOver (.universeType (Γ := scope.total)) over Q) :=
  value.value.thenMap (universeCode (scope := scope))

open SignatureKaposiKovacsDisplayedExternalSpine.Shape (entered)

abbrev externalNext {domain : Fibrant.{u+1,u} scope.base} {body : TypeForm (scope.underExternal domain).total}
    (value : ValueOver (.externalProduct (sourceDomain scope domain) body) over Q) :=
  SignatureKaposiKovacsDisplayedExternalSpine.Shape.next value

abbrev externalEvaluation {domain : Fibrant.{u+1,u} scope.base} {body : TypeForm (scope.underExternal domain).total}
    (value : ValueOver (.externalProduct (sourceDomain scope domain) body) over Q) :=
  SignatureKaposiKovacsDisplayedExternalSpine.Shape.evaluate value

variable {code : Term scope.total russellUniverse.{u}} {body : TypeForm (scope.decoded code).total}
  (value : ValueOver (.inductiveProduct code body) over Q)
  (witness : CodeWitness (over.thenMap code.name))

abbrev positiveArgument := Rules.ordinaryArgument value

abbrev positiveMember :=
  (positiveArgument value).value.thenMap (Russell.decoded.reindexFamilyMap code.name).value

theorem positive_member_at :
    (positiveMember value).thenMap Russell.decoded.projection =
      (positiveArgument value).prior.thenMap (over.thenMap code.name) :=
  congrArg (fun name => name.thenMap code.name) (positiveArgument value).agrees

abbrev positiveCode := witness.apply (positiveArgument value).prior (positiveMember value) (positive_member_at value)

abbrev positiveFamily := Formed.small (Russell.decodeFibrant (positiveCode value witness))

abbrev positiveNext :=
  genericValue (scope := scope.decoded code) body
    ((positiveFamily value witness).projection.thenMap (positiveArgument value).value)

end Geometry
end Shape

set_option genSizeOf false in
/-- The plan retains the actual domain predicate selected by the
recursive declaration compiler. It never requests a product witness. -/
inductive Plan {host : Host.{u}} : ∀ {scope : Scope.{u}} {written} {type : TypeForm scope.total},
    Shape host scope written type → ∀ {P Q : Context.{u}} {over : Map P scope.total},
    ValueOver type over Q → Type (u+2) where
  | done {scope : Scope.{u}} {P Q : Context.{u}} {over : Map P scope.total}
      (value : ValueOver (.universeType (Γ := scope.total)) over Q) : Plan (Shape.done (host := host) scope) value
  | external {scope : Scope.{u}} {token written domain body}
      {read : host.external.type scope.base token = some domain}
      {shape : Shape host (scope.underExternal domain) written body}
      {P Q : Context.{u}} {over : Map P scope.total}
      {value : ValueOver (.externalProduct (sourceDomain scope domain) body) over Q}
      (tail : Plan shape (Shape.externalNext value)) : Plan (.external read shape) value
  | positive {scope : Scope.{u}} {token written code body}
      {read : RawTerm.code host scope token = some code} {shape : Shape host (scope.decoded code) written body}
      {P Q : Context.{u}} {over : Map P scope.total}
      {value : ValueOver (.inductiveProduct code body) over Q}
      (witness : CodeWitness (over.thenMap code.name)) (tail : Plan shape (Shape.positiveNext value witness)) :
      Plan (.positive read shape) value

namespace Plan

variable {host : Host.{u}}

def family : ∀ {scope : Scope.{u}} {written} {type : TypeForm scope.total} {shape : Shape host scope written type}
    {P Q : Context.{u}} {over : Map P scope.total} {value : ValueOver type over Q},
    Plan shape value → Fibrant.{u+1,u+1} Q
  | _, _, _, _, _, _, _, _, .done value => predicatesFor (Shape.codeAt value)
  | _, _, _, _, _, _, _, value, .external tail => (Shape.externalEvaluation value).displayProduct (family tail)
  | _, _, _, _, _, _, _, value, .positive witness tail =>
    (⟨Shape.positiveFamily value witness, .large (family tail)⟩ : ContextualData (Term.named value.value)).displayed

abbrev positiveData {scope : Scope.{u}} {written code body}
    {shape : Shape host (scope.decoded code) written body}
    {P Q : Context.{u}} {over : Map P scope.total} {value : ValueOver (.inductiveProduct code body) over Q}
    (witness : CodeWitness (over.thenMap code.name)) (tail : Plan shape (Shape.positiveNext value witness)) :
    ContextualData (Term.named value.value) := ⟨Shape.positiveFamily value witness, .large tail.family⟩

variable (other : OtherCodes host) (identities : CodeIdentities host)

def read : ∀ {scope : Scope.{u}} {written} {type : TypeForm scope.total} (shape : Shape host scope written type)
    {P Q : Context.{u}} {over : Map P scope.total}, Locals host over → (value : ValueOver type over Q) →
    Option (Plan shape value)
  | _, _, _, .done _, _, _, _, _, value => some (.done value)
  | scope, _, _, .external (domain := domain) readDomain tail, _, _, over, locals, value =>
    let retained := retain scope domain (value.prior.thenMap over)
    let prefixMap := (arguments scope domain (value.prior.thenMap over)).family.projection.thenMap value.prior
    let inherited := (SignatureKaposiKovacsDisplayedLocalCompiler.rules other identities).enterExternal readDomain locals
      prefixMap retained.value (Map.equal_of_apply_eq retained.over)
    (read tail inherited (Shape.externalNext value)).map .external
  | _, _, _, .positive readCode tail, _, _, _, locals, value => do
    let witness ← evaluatedCode other locals readCode
    let inherited := (SignatureKaposiKovacsDisplayedLocalCompiler.rules other identities).enterPositive readCode
      locals (Shape.positiveArgument value) (Shape.positiveFamily value witness)
    (read tail inherited (Shape.positiveNext value witness)).map (.positive witness)

theorem read_exact {scope : Scope.{u}} {written} {type : TypeForm scope.total} (shape : Shape host scope written type)
    {P Q : Context.{u}} {over : Map P scope.total} (locals : Locals host over) (value : ValueOver type over Q) :
    (read other identities shape locals value).map (fun plan => Formed.large plan.family) =
      (SignatureKaposiKovacsDisplayedLocalCompiler.rules other identities).display shape.recipe locals value := by
  let rules := SignatureKaposiKovacsDisplayedLocalCompiler.rules other identities
  induction shape generalizing P Q with
  | done => rfl
  | @external scope token written domain body readDomain tail ih =>
    let retained := retain scope domain (value.prior.thenMap over)
    let inherited := rules.enterExternal readDomain locals
      ((arguments scope domain (value.prior.thenMap over)).family.projection.thenMap value.prior)
      retained.value (Map.equal_of_apply_eq retained.over)
    have reads := ih inherited (Shape.externalNext value)
    change ((read other identities tail inherited (Shape.externalNext value)).map _).map _ =
      (rules.display tail.recipe inherited (Shape.externalNext value)).map _
    rw [← reads]
    cases read other identities tail inherited (Shape.externalNext value) <;> rfl
  | @positive scope token written code body readCode tail ih =>
    cases selected : evaluatedCode other locals readCode with
    | none =>
      simp only [read, selected, Option.bind_eq_bind, Option.bind_none, Option.map_none]
      change none = (rules.display (.positive readCode tail.recipe) locals value)
      change none = (match SignatureKaposiKovacsDisplayedLocalCompiler.decoded other locals readCode (Shape.positiveArgument value) with
        | none => none
        | some predicate => _)
      simp only [SignatureKaposiKovacsDisplayedLocalCompiler.decoded, selected, Option.map_none]
    | some witness =>
      let inherited := rules.enterPositive readCode locals (Shape.positiveArgument value) (Shape.positiveFamily value witness)
      have reads := ih inherited (Shape.positiveNext value witness)
      simp only [read, selected, Option.bind_eq_bind, Option.bind_some]
      change _ = (rules.display (.positive readCode tail.recipe) locals value)
      change _ = (match SignatureKaposiKovacsDisplayedLocalCompiler.decoded other locals readCode (Shape.positiveArgument value) with
        | none => none
        | some predicate => _)
      simp only [SignatureKaposiKovacsDisplayedLocalCompiler.decoded, selected, Option.map_some]
      change ((read other identities tail inherited (Shape.positiveNext value witness)).map _).map _ =
        (rules.display tail.recipe inherited (Shape.positiveNext value witness)).map _
      rw [← reads]
      cases read other identities tail inherited (Shape.positiveNext value witness) <;> rfl

end Plan
/-- Source arguments distinguish external tokens from earlier decoded
variables. This is the positive fragment supplied by the field tracker. -/
inductive Argument where
  | external (token : Nat)
  | positive (slot : Nat)

def Argument.apply (head : RawTerm) : Argument → RawTerm
  | .external token => .externalApply head token
  | .positive slot => .positiveApply head (.variable slot)

def apply : RawTerm → List Argument → RawTerm
  | head, [] => head
  | head, argument :: tail => apply (argument.apply head) tail

theorem apply_append (head : RawTerm) (first tail : List Argument) :
    apply head (first ++ tail) = apply (apply head first) tail := by
  induction first generalizing head with
  | nil => rfl
  | cons _ _ ih => exact ih _

def parse : RawTerm → Option (Nat × List Argument)
  | .variable index => some (index, [])
  | .externalApply fn token => (parse fn).map fun (slot, seen) => (slot, seen ++ [.external token])
  | .positiveApply fn (.variable point) => (parse fn).map fun (slot, seen) => (slot, seen ++ [.positive point])
  | _ => none

theorem parse_exact (source : RawTerm) {slot : Nat} {tokens : List Argument} (found : parse source = some (slot, tokens)) :
    apply (.variable slot) tokens = source := by
  induction source generalizing slot tokens with
  | «variable» index =>
    change some (index, []) = some (slot, tokens) at found
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj found)
    rfl
  | externalApply fn token ih =>
    obtain ⟨⟨index, recorded⟩, reads, same⟩ := Option.map_eq_some_iff.mp found
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    rw [apply_append, ih reads]
    rfl
  | positiveApply fn point ih _ =>
    cases point <;> try cases found
    obtain ⟨⟨index, recorded⟩, reads, same⟩ := Option.map_eq_some_iff.mp found
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    rw [apply_append, ih reads]
    rfl
  | _ => cases found

open SignatureKaposiKovacsDisplayedOlderPositive (Point)
open SignatureKaposiKovacsDisplayedMixedArgument (Domain Source checkSource)
open SignatureKaposiKovacsDisplayedExternal (liftMap)

section Cursor

variable {host : Host.{u}} {scope current : Scope.{u}} {written : RawType} {type : TypeForm scope.total}
  {P Q R : Context.{u}} {over : Map P scope.total}
  {shape : Shape host scope written type} {value : ValueOver type over Q}
  (plan : Plan shape value) (erase : Map R current.total) (source : RawTerm)

abbrev Points (host : Host.{u}) {current : Scope.{u}} {R : Context.{u}} (erase : Map R current.total) :=
  (slot : Nat) → Option (Point (host := host) erase slot)

structure Cursor where
  change : Map current.total scope.total
  term : Term current.total type.formed.total
  atChange : Over type.formed.projection change term
  sourceRead : RawTerm.elaborate host current source = some (.bound ⟨scope.total, type, change⟩ term atChange)
  displayed : Map R plan.family.family.total
  reads : displayed.thenMap (plan.family.family.projection.thenMap value.value) = erase.thenMap term.name

namespace Cursor

variable {plan erase source}

def finish {scope : Scope.{u}} {Q : Context.{u}} {over : Map P scope.total}
    {value : ValueOver (.universeType (Γ := scope.total)) over Q}
    (cursor : Cursor (Plan.done (host := host) value) erase source) : CheckedCode host erase source := by
  let code := cursor.term.follow (Shape.universeCode (scope := scope))
  refine ⟨code, ?_, ⟨_, Shape.codeAt value, cursor.displayed, ?_⟩⟩
  · change (RawTerm.elaborate host current source).bind Host.asCode = some code
    rw [cursor.sourceRead]
    rfl
  · exact congrArg (fun name => name.thenMap (Shape.universeCode (scope := scope))) cursor.reads

section External

variable {domain : Fibrant.{u+1,u} scope.base} {body : TypeForm (scope.underExternal domain).total}
  {typeToken : Nat} {read : host.external.type scope.base typeToken = some domain}
  {shape : Shape host (scope.underExternal domain) written body}
  {value : ValueOver (.externalProduct (sourceDomain scope domain) body) over Q}
  {tail : Plan shape (Shape.externalNext value)} (cursor : Cursor (Plan.external (read := read) tail) erase source)
  {token : Nat} (input : Input (host := host) current ((sourceDomain scope domain).reindex cursor.change) token)

private theorem external_fits :
    (erase.thenMap (originalArgument current (sourceDomain scope domain) cursor.change input).name).thenMap
        (sourceDomain scope domain).family.projection =
      cursor.displayed.thenMap (((Plan.external (read := read) tail).family).family.projection.thenMap
        (value.prior.thenMap over)) :=
  source_fits (body := body.formed) value.value value.agrees tail.family cursor.displayed erase
    cursor.change cursor.term cursor.atChange input cursor.reads

def externalStep : Cursor tail erase (.externalApply source token) where
  change := (originalArgument current (sourceDomain scope domain) cursor.change input).name
  term := nativeCut current (body := body) (sourceDomain scope domain) cursor.change input cursor.term cursor.atChange
  atChange := native_cut_at current (sourceDomain scope domain) cursor.change input cursor.term cursor.atChange
  sourceRead := by
    rw [RawTerm.elaborate, cursor.sourceRead]
    exact native_accepted current (sourceDomain scope domain) cursor.change input cursor.term cursor.atChange
  displayed := (applyDisplayed (body := body.formed) value.value value.agrees tail.family cursor.displayed
    (erase.thenMap (originalArgument current (sourceDomain scope domain) cursor.change input).name) (external_fits cursor input)).name
  reads := apply_displayed_value (body := body.formed) value.value value.agrees tail.family cursor.displayed
    (erase.thenMap (originalArgument current (sourceDomain scope domain) cursor.change input).name) (external_fits cursor input)
    erase cursor.change cursor.term cursor.atChange input cursor.reads rfl

end External

private theorem application_name {Γ X Y : Context.{u}} {a : Fibrant.{u+1,u} Γ} {body : Formed a.family.total}
    (generic : Term X (Formed.product a body).total) (prefixMap : Map Y X)
    (arg : Map Y (PositiveData.ordinary generic).family.total)
    (projects : arg.thenMap (PositiveData.ordinary generic).family.projection = prefixMap)
    {Δ : Context.{u}} (erase : Map Y Δ) (change : Map Δ Γ)
    (fn : Term Δ (Formed.product a body).total) (fnAt : Over (Formed.product a body).projection change fn)
    (originalArg : Term Δ a.family.total) (atArg : Over a.family.projection change originalArg)
    (fnReads : prefixMap.thenMap generic.name = erase.thenMap fn.name)
    (argReads : arg.thenMap (PositiveData.ordinaryValue generic) = erase.thenMap originalArg.name) :
    arg.thenMap (PositiveData.underlyingApplication generic).name =
      erase.thenMap (SignatureLargeApplication.apply change body fn fnAt originalArg atArg).name := by
  apply Map.equal_of_apply_eq
  intro d point
  have which := congrArg (fun name => name.apply point) projects
  have funValue := (congrArg generic.name.apply which).trans (congrArg (fun name => name.apply point) fnReads)
  have argValue := congrArg (fun name => name.apply point) argReads
  have native := (atArg (erase.apply point)).trans (fnAt (erase.apply point)).symm
  cases body <;> exact DependentProduct.evaluate_eq funValue argValue rfl native

section Positive

variable {code : Term scope.total russellUniverse.{u}} {body : TypeForm (scope.decoded code).total}
  {typeRead : RawTerm} {read : RawTerm.code host scope typeRead = some code}
  {shape : Shape host (scope.decoded code) written body}
  {value : ValueOver (.inductiveProduct code body) over Q}
  {witness : CodeWitness (over.thenMap code.name)} {tail : Plan shape (Shape.positiveNext value witness)}
  (cursor : Cursor (Plan.positive (read := read) witness tail) erase source)
  {slot : Nat} {point : Point (host := host) erase slot} (payload : Source point code cursor.change)

abbrev positiveDomain := Domain.ofValue (Shape.positiveArgument value) witness

private abbrev functionParameter := cursor.displayed.thenMap (Plan.positiveData witness tail).displayed.family.projection

private theorem argument_fits {d : Nat} (parameter : R.At d) :
    (Russell.decodeFibrant code.name).family.projection.apply (payload.argument.name.apply (erase.apply parameter)) =
      (PositiveData.parameter (Term.named value.value)).apply ((functionParameter cursor).apply parameter) :=
  (payload.argument_over (erase.apply parameter)).trans
    ((cursor.atChange (erase.apply parameter)).symm.trans
      ((congrArg (fun name => (TypeForm.inductiveProduct code body).formed.projection.apply (name.apply parameter))
        cursor.reads).symm))

def positiveSite : Map R (PositiveData.ordinary (Term.named value.value)).family.total :=
  liftMap ((Russell.decodeFibrant code.name).family.reindexLift (PositiveData.parameter (Term.named value.value)))
    (functionParameter cursor) (erase.thenMap payload.argument.name) (argument_fits cursor payload)

theorem positive_site_read :
    (positiveSite cursor payload).thenMap (PositiveData.ordinaryValue (Term.named value.value)) =
      erase.thenMap payload.argument.name :=
  Map.equal_of_apply_eq fun parameter =>
    ((Russell.decodeFibrant code.name).family.reindexLift (PositiveData.parameter (Term.named value.value))).lift_value
      ((functionParameter cursor).apply parameter) (payload.argument.name.apply (erase.apply parameter))
      (argument_fits cursor payload parameter)

variable (lifted : (positiveDomain (value := value) (witness := witness)).Lift (positiveSite cursor payload))

private def shownFunction : (Plan.positiveData witness tail).FunctionSection (functionParameter cursor) :=
  ⟨cursor.displayed, rfl⟩

private def shownArgument : (Plan.positiveData witness tail).DomainSection (functionParameter cursor) :=
  ⟨positiveSite cursor payload, rfl, lifted.name, lifted.over⟩

private def positiveOutput :=
  (Plan.positiveData witness tail).apply (shownFunction cursor) (shownArgument cursor payload lifted)

private def positiveCut :=
  SignatureLargeApplication.apply cursor.change body.formed cursor.term cursor.atChange payload.argument payload.argument_over

def positiveStep : Cursor tail erase (.positiveApply source (.variable slot)) where
  change := payload.argument.name
  term := positiveCut cursor payload
  atChange := SignatureLargeApplication.apply_at cursor.change body.formed cursor.term cursor.atChange
    payload.argument payload.argument_over
  sourceRead := (RawTerm.positive_apply_iff host current _ _ _).mpr
    ⟨_, _, cursor.sourceRead, payload.checked,
      (Value.positiveApply_product_iff host.identity cursor.change code body cursor.term cursor.atChange _ _).mpr
        ⟨point.ordinaryCode, point.ordinaryMember, payload.member, payload.erases, payload.converted, rfl⟩⟩
  displayed := (positiveOutput cursor payload lifted).thenMap
    (tail.family.family.reindexFamilyMap (Plan.positiveData witness tail).resultAtArgument).value
  reads :=
    ((Plan.positiveData witness tail).application_reads (shownFunction cursor) (shownArgument cursor payload lifted)).trans
      (application_name (Term.named value.value) (functionParameter cursor) (positiveSite cursor payload) rfl
        erase cursor.change cursor.term cursor.atChange payload.argument payload.argument_over cursor.reads (positive_site_read cursor payload))

private def withPositive {A : Type (u+2)} (points : Points host erase) (slot : Nat)
    (next : ∀ (point : Point (host := host) erase slot) (payload : Source point code cursor.change),
      (positiveDomain (value := value) (witness := witness)).Lift (positiveSite cursor payload) → Option A) :
    Option A :=
  match points slot with
  | none => none
  | some point =>
    match checkSource point code cursor.change with
    | none => none
    | some payload =>
      match (positiveDomain (value := value) (witness := witness)).run payload
          (positiveSite cursor payload) (positive_site_read cursor payload) with
      | none => none
      | some displayed => next point payload displayed

end Positive

/-- Process any finite interleaving. Positive operands are recovered
from the record and converted by the native rule. The result of each
cut supplies the actual native and displayed input of the next cut. -/
def run (points : Points host erase) :
    ∀ {scope : Scope.{u}} {written} {type : TypeForm scope.total}
      {shape : Shape host scope written type} {P Q : Context.{u}} {over : Map P scope.total}
      {value : ValueOver type over Q} {plan : Plan shape value} {source : RawTerm},
      Cursor plan erase source → (tokens : List Argument) → Option (CheckedCode host erase (apply source tokens))
  | _, _, _, _, _, _, _, _, .done _, _, cursor, [] => some cursor.finish
  | scope, _, _, _, _, _, _, _, .external _, _, cursor, .external token :: tokens => do
    let input ← Input.find current host ((sourceDomain scope _).reindex cursor.change) token
    run points (cursor.externalStep input) tokens
  | _, _, _, _, _, _, _, _, .positive _ _, _, cursor, .positive slot :: tokens =>
    withPositive cursor points slot fun _ payload displayed =>
      run points (cursor.positiveStep payload displayed) tokens
  | _, _, _, _, _, _, _, _, _, _, _, _ => none
termination_by structural _scope _written _type _shape _P _Q _over _value _plan _source _cursor tokens => tokens

section Replay

variable (points : Points host erase)

theorem run_done {scope : Scope.{u}} {Q : Context.{u}} {over : Map P scope.total}
    {value : ValueOver (.universeType (Γ := scope.total)) over Q}
    (cursor : Cursor (Plan.done (host := host) value) erase source) :
    run points cursor [] = some cursor.finish :=
  rfl

theorem run_external
    {domain : Fibrant.{u+1,u} scope.base} {body : TypeForm (scope.underExternal domain).total}
    {typeToken : Nat} {read : host.external.type scope.base typeToken = some domain}
    {shape : Shape host (scope.underExternal domain) written body}
    {value : ValueOver (.externalProduct (sourceDomain scope domain) body) over Q}
    {tail : Plan shape (Shape.externalNext value)}
    (cursor : Cursor (Plan.external (read := read) tail) erase source)
    {token : Nat} (input : Input (host := host) current ((sourceDomain scope domain).reindex cursor.change) token)
    (tokens : List Argument) :
    run points cursor (.external token :: tokens) = run points (cursor.externalStep input) tokens := by
  change (Input.find current host ((sourceDomain scope domain).reindex cursor.change) token).bind
      (fun input => run points (cursor.externalStep input) tokens) = _
  rw [Input.find_exact current input, Option.bind_some]

theorem run_positive
    {code : Term scope.total russellUniverse.{u}} {body : TypeForm (scope.decoded code).total}
    {typeRead : RawTerm} {read : RawTerm.code host scope typeRead = some code}
    {shape : Shape host (scope.decoded code) written body}
    {value : ValueOver (.inductiveProduct code body) over Q}
    {witness : CodeWitness (over.thenMap code.name)} {tail : Plan shape (Shape.positiveNext value witness)}
    (cursor : Cursor (Plan.positive (read := read) witness tail) erase source)
    {slot : Nat} {point : Point (host := host) erase slot}
    (available : points slot = some point) (payload : Source point code cursor.change)
    (matched : (positiveDomain (value := value) (witness := witness)).Matches
      (point := point) (positiveSite cursor payload)) (tokens : List Argument) :
    run points cursor (.positive slot :: tokens) =
      run points (cursor.positiveStep payload ((positiveDomain (value := value) (witness := witness)).lift
        payload (positiveSite cursor payload) (positive_site_read cursor payload) matched)) tokens := by
  let domain := positiveDomain (value := value) (witness := witness)
  have checked : checkSource point code cursor.change = some payload := by
    unfold checkSource
    cases host.identity.decide point.ordinaryCode (cursor.change.thenMap code.name) with
    | isTrue admitted =>
      cases payload
      rfl
    | isFalse refused => exact (refused payload.conversion).elim
  change withPositive cursor points slot (fun _ payload lift => run points (cursor.positiveStep payload lift) tokens) = _
  unfold withPositive
  rw [available]
  dsimp only
  rw (config := { transparency := .default }) [checked]
  dsimp only
  rw [domain.run_replays payload (positiveSite cursor payload) (positive_site_read cursor payload) matched]

end Replay

end Cursor
end Cursor

section Field

variable {host : Host.{u}} {scope : Scope.{u}} {written : RawType} {type : TypeForm scope.total}
  {P : Context.{u}} {over : Map P scope.total} {shape : Shape host scope written type}
  (plan : Plan shape (fieldValue type over))

abbrev generated : Formed (FieldContext type over) := .large plan.family

theorem compiled_family (other : OtherCodes host) (identities : CodeIdentities host) (locals : Locals host over)
    {step : Step (host := host) type over}
    (chosen : Plan.read other identities shape locals (fieldValue type over) = some plan)
    (accepted : compileField other identities locals shape.recipe = some step) :
    step.family = generated plan := by
  have discovered := (Plan.read_exact other identities shape locals (fieldValue type over)).symm.trans
    (congrArg (fun option => option.map (fun (candidate : Plan shape (fieldValue type over)) => Formed.large candidate.family)) chosen)
  cases shape with
  | done scope =>
    have same : compileField other identities locals (Shape.done (host := host) scope).recipe =
        some ⟨SignatureKaposiKovacsDisplayedUniverse.universeDisplay scope over, locals.bindUniverse⟩ := rfl
    have name : SignatureKaposiKovacsDisplayedUniverse.fieldCode scope over =
        Shape.codeAt (fieldValue .universeType over) := Map.equal_of_apply_eq fun _ => rfl
    have family := (congrArg Step.family (Option.some.inj (accepted.symm.trans same))).trans
      (congrArg (fun code => Formed.large (predicatesFor code)) name)
    cases plan
    exact family
  | external read tail =>
    have same : compileField other identities locals (Shape.external read tail).recipe =
        some ⟨generated plan, locals.bind (generated plan) none⟩ :=
      congrArg (fun option => option.map (fun family => (⟨family, locals.bind family none⟩ : Step _ _))) discovered
    exact congrArg Step.family (Option.some.inj (accepted.symm.trans same))
  | positive read tail =>
    have same : compileField other identities locals (Shape.positive read tail).recipe =
        some ⟨generated plan, locals.bind (generated plan) none⟩ :=
      congrArg (fun option => option.map (fun family => (⟨family, locals.bind family none⟩ : Step _ _))) discovered
    exact congrArg Step.family (Option.some.inj (accepted.symm.trans same))

variable {rest : List RawType} (tail : Fields host (scope.bind type) rest)
  (suffix : DisplayedFields tail (fieldErase (generated plan)))

def rootCursor : Cursor plan suffix.total.erase (.variable rest.length) := by
  let function := Value.boundTerm (TypeAt.here type)
  let parameter := baseProjection type
  have projects : Over type.formed.projection parameter function := Value.boundTerm_over (TypeAt.here type)
  refine ⟨(basePrefix tail).thenMap parameter, carryTerm tail function, carry_over tail projects, ?_,
    suffix.total.previous, ?_⟩
  · have original := carries_bound tail type parameter function projects (index := 0) rfl
    rw [Nat.zero_add] at original
    exact original
  · exact (congrArg (fun name => name.thenMap function.name) suffix.prefix_commutes).trans
      (congrArg suffix.total.erase.thenMap (carry_term_name tail function).symm)

def runField (family : Formed (FieldContext type over))
    (same : family = generated plan) (suffix : DisplayedFields tail (fieldErase family))
    (points : Points host suffix.total.erase) (tokens : List Argument) :
    Option (CheckedCode host suffix.total.erase (apply (.variable rest.length) tokens)) := by
  subst family
  exact Cursor.run points (rootCursor plan tail suffix) tokens

def runCompiled (other : OtherCodes host) (identities : CodeIdentities host) (locals : Locals host over)
    {step : Step (host := host) type over}
    (found : Plan.read other identities shape locals (fieldValue type over) = some plan)
    (accepted : compileField other identities locals shape.recipe = some step)
    (suffix : DisplayedFields tail (fieldErase step.family))
    (points : Points host suffix.total.erase) (tokens : List Argument) :
    Option (CheckedCode host suffix.total.erase (apply (.variable rest.length) tokens)) :=
  runField plan tail step.family (compiled_family plan other identities locals found accepted) suffix points tokens

end Field

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedMixedSpine

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedCompilationTrace

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCompiler (OtherCodes CodeIdentities)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe fieldValue)
open SignatureKaposiKovacsDisplayedMixedSpine (Shape Plan Argument Points apply runCompiled)

noncomputable section

variable {host : Host.{u}} {other : OtherCodes host} {identities : CodeIdentities host}
  {last : Scope.{u}} {context : Context.{u}} {erase : Map context last.total}

/-- Recover the exact mixed telescope from the accepted function
declaration and obtain its original displayed predicate at every cut.
The point reader selects the other decoded declarations. -/
def FieldSuffix.applyMixedSpine (reference : FieldSuffix other identities last context erase)
    (points : Points host erase) (tokens : List Argument) :
    Option (CheckedCode host erase (apply (.variable reference.rest.length) tokens)) := by
  rcases reference with ⟨field, rest, tail, display, nativeEnd, displayedEnd, erasure⟩
  cases nativeEnd
  cases displayedEnd
  cases erasure
  exact (Shape.ofRecipe (Recipe.ofDerives field.source)).bind fun shape =>
    match found : Plan.read other identities shape field.locals (fieldValue field.type field.over) with
    | none => none
    | some plan =>
      have same : Recipe.ofDerives field.source = shape.recipe := eq_of_heq (Recipe.source_unique _ _)
      runCompiled plan tail other identities field.locals found (same ▸ field.accepted) display points tokens

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedCompilationTrace
