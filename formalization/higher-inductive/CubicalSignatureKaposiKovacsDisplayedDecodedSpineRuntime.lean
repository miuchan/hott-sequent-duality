import CubicalSignatureKaposiKovacsDisplayedDecodedSpine
import CubicalSignatureKaposiKovacsDisplayedCodePathField

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedDecodedSpine

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term MemberAt)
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
open SignatureKaposiKovacsDisplayedMixedArgument (Domain)
open SignatureKaposiKovacsDisplayedCodePathField (CanonicalDisplay DeclaredPath readTerminal readTerminal_erases)
open SignatureKaposiKovacsDisplayedMixedSpine.Shape
open SignatureKaposiKovacsDisplayedExternal (Evaluation largeEvaluation)
open SignatureKaposiKovacsDisplayedTermApplications (Witness ordinary)
open SignatureKaposiKovacsDisplayedExternal (liftMap)
open SignatureLargeApplication (Over)
open SignatureKaposiKovacsDisplayedOlderApplication (carryTerm carry_term_name carry_over carries_bound)
open SignatureKaposiKovacsDisplayedNestedDerivedApplication
  (Input nativeCut native_cut_at nativeValue native_accepted originalArgument original_argument_at)

universe u v

noncomputable section

set_option genSizeOf false in
/-- A checked sequence of positive and external binders ending in
a decoded member or a universe identity. -/
inductive Shape (host : Host.{u}) : ∀ (scope : Scope.{u}), RawType → TypeForm scope.total → Type (u+2) where
  | done {scope : Scope.{u}} {token code} (read : RawTerm.code host scope token = some code) :
      Shape host scope (.decode token) (.decoded code)
  | identity {scope : Scope.{u}} {left right first next}
      (readFirst : RawTerm.code host scope left = some first) (readNext : RawTerm.code host scope right = some next) :
      Shape host scope (.codeIdentity left right) (.codeIdentity first next)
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
  | _, _, _, .done read => .decoded read
  | _, _, _, .identity first next => .identity first next
  | _, _, _, .external read tail => .external read (recipe tail)
  | _, _, _, .positive read tail => .positive read (recipe tail)

def ofRecipe : ∀ {scope : Scope.{u}} {written} {type : TypeForm scope.total},
    Recipe host scope written type → Option (Shape host scope written type)
  | _, _, _, .decoded read => some (.done read)
  | _, _, _, .identity first next => some (.identity first next)
  | _, _, _, .external read tail => (ofRecipe tail).map (.external read)
  | _, _, _, .positive read tail => (ofRecipe tail).map (.positive read)
  | _, _, _, _ => none

theorem of_recipe {scope : Scope.{u}} {written} {type : TypeForm scope.total} (shape : Shape host scope written type) :
    ofRecipe shape.recipe = some shape := by
  induction shape with
  | done => rfl
  | identity => rfl
  | external _ _ ih => simp only [recipe, ofRecipe, ih, Option.map_some]
  | positive _ _ ih => simp only [recipe, ofRecipe, ih, Option.map_some]

end Shape

set_option genSizeOf false in
/-- The plan retains the actual domain predicate selected by the
recursive declaration compiler. It never requests a product witness. -/
inductive Plan {host : Host.{u}} : ∀ {scope : Scope.{u}} {written} {type : TypeForm scope.total},
    Shape host scope written type → ∀ {P Q : Context.{u}} {over : Map P scope.total},
    ValueOver type over Q → Type (u+2) where
  | done {scope : Scope.{u}} {token code} {read : RawTerm.code host scope token = some code}
      {P Q : Context.{u}} {over : Map P scope.total} {value : ValueOver (.decoded code) over Q}
      (witness : CodeWitness (over.thenMap code.name)) : Plan (.done read) value
  | identity {scope : Scope.{u}} {left right first next}
      {readFirst : RawTerm.code host scope left = some first} {readNext : RawTerm.code host scope right = some next}
      {P Q : Context.{u}} {over : Map P scope.total} {value : ValueOver (.codeIdentity first next) over Q}
      (actual : Formed Q) (canonical : Option (CanonicalDisplay value actual)) : Plan (.identity readFirst readNext) value
  | external {scope : Scope.{u}} {token written domain body}
      {read : host.external.type scope.base token = some domain}
      {shape : Shape host (scope.underExternal domain) written body}
      {P Q : Context.{u}} {over : Map P scope.total}
      {value : ValueOver (.externalProduct (sourceDomain scope domain) body) over Q}
      (tail : Plan shape (externalNext value)) : Plan (.external read shape) value
  | positive {scope : Scope.{u}} {token written code body}
      {read : RawTerm.code host scope token = some code} {shape : Shape host (scope.decoded code) written body}
      {P Q : Context.{u}} {over : Map P scope.total}
      {value : ValueOver (.inductiveProduct code body) over Q}
      (witness : CodeWitness (over.thenMap code.name)) (tail : Plan shape (positiveNext value witness)) :
      Plan (.positive read shape) value

namespace Plan

variable {host : Host.{u}}

def externalFamily {scope : Scope.{u}} {domain : Fibrant.{u+1,u} scope.base}
    {body : TypeForm (scope.underExternal domain).total} {P Q : Context.{u}} {over : Map P scope.total}
    (value : ValueOver (.externalProduct (sourceDomain scope domain) body) over Q) :
    Formed (Evaluation.BodySite (domain := domain) (value.prior.thenMap over) body.formed) → Formed Q
  | .small family => .large ((externalEvaluation value).displayProduct family)
  | .large family => .large ((externalEvaluation value).displayProduct family)

def family : ∀ {scope : Scope.{u}} {written} {type : TypeForm scope.total} {shape : Shape host scope written type}
    {P Q : Context.{u}} {over : Map P scope.total} {value : ValueOver type over Q},
    Plan shape value → Formed Q
  | _, _, _, _, _, _, _, value, .done witness =>
    .small (Russell.decodeFibrant (Domain.ofValue value witness).codeAt)
  | _, _, _, _, _, _, _, _, .identity actual _ => actual
  | _, _, _, _, _, _, _, value, .external tail => externalFamily value (family tail)
  | _, _, _, _, _, _, _, value, .positive witness tail =>
    .large (⟨positiveFamily value witness, family tail⟩ : ContextualData (Term.named value.value)).displayed

abbrev positiveData {scope : Scope.{u}} {written code body}
    {shape : Shape host (scope.decoded code) written body}
    {P Q : Context.{u}} {over : Map P scope.total} {value : ValueOver (.inductiveProduct code body) over Q}
    (witness : CodeWitness (over.thenMap code.name)) (tail : Plan shape (positiveNext value witness)) :
    ContextualData (Term.named value.value) := ⟨positiveFamily value witness, tail.family⟩

variable (other : OtherCodes host) (identities : CodeIdentities host)

def read : ∀ {scope : Scope.{u}} {written} {type : TypeForm scope.total} (shape : Shape host scope written type)
    {P Q : Context.{u}} {over : Map P scope.total}, Locals host over → (value : ValueOver type over Q) →
    Option (Plan shape value)
  | _, _, _, .done read, _, _, _, locals, _ => (evaluatedCode other locals read).map .done
  | _, _, _, .identity first next, _, _, _, locals, value =>
    (readTerminal first next value other identities locals).map (fun selected => .identity selected.1 selected.2)
  | scope, _, _, .external (domain := domain) readDomain tail, _, _, over, locals, value =>
    let retained := retain scope domain (value.prior.thenMap over)
    let prefixMap := (arguments scope domain (value.prior.thenMap over)).family.projection.thenMap value.prior
    let inherited := (SignatureKaposiKovacsDisplayedLocalCompiler.rules other identities).enterExternal readDomain locals
      prefixMap retained.value (Map.equal_of_apply_eq retained.over)
    (read tail inherited (externalNext value)).map .external
  | _, _, _, .positive readCode tail, _, _, _, locals, value => do
    let witness ← evaluatedCode other locals readCode
    let inherited := (SignatureKaposiKovacsDisplayedLocalCompiler.rules other identities).enterPositive readCode
      locals (positiveArgument value) (positiveFamily value witness)
    (read tail inherited (positiveNext value witness)).map (.positive witness)

theorem read_exact {scope : Scope.{u}} {written} {type : TypeForm scope.total} (shape : Shape host scope written type)
    {P Q : Context.{u}} {over : Map P scope.total} (locals : Locals host over) (value : ValueOver type over Q) :
    (read other identities shape locals value).map (fun plan => plan.family) =
      (SignatureKaposiKovacsDisplayedLocalCompiler.rules other identities).display shape.recipe locals value := by
  let rules := SignatureKaposiKovacsDisplayedLocalCompiler.rules other identities
  induction shape generalizing P Q with
  | @done scope token code read =>
    change ((evaluatedCode other locals read).map Plan.done).map _ =
      SignatureKaposiKovacsDisplayedLocalCompiler.decoded other locals read value
    unfold SignatureKaposiKovacsDisplayedLocalCompiler.decoded
    cases evaluatedCode other locals read <;> rfl
  | @identity scope left right first next readFirst readNext =>
    have selected := readTerminal_erases readFirst readNext value other identities locals
    change ((readTerminal readFirst readNext value other identities locals).map _).map _ =
      identities readFirst readNext locals value
    rw [← selected]
    cases readTerminal readFirst readNext value other identities locals <;> rfl
  | @external scope token written domain body readDomain tail ih =>
    let retained := retain scope domain (value.prior.thenMap over)
    let inherited := rules.enterExternal readDomain locals
      ((arguments scope domain (value.prior.thenMap over)).family.projection.thenMap value.prior)
      retained.value (Map.equal_of_apply_eq retained.over)
    have reads := ih inherited (externalNext value)
    change ((read other identities tail inherited (externalNext value)).map _).map _ =
      (rules.display tail.recipe inherited (externalNext value)).map _
    rw [← reads]
    cases read other identities tail inherited (externalNext value) with
    | none => rfl
    | some result =>
      simp only [Option.map_some]
      change some (externalFamily value result.family) = _
      generalize result.family = selectedFamily
      cases selectedFamily <;> rfl
  | @positive scope token written code body readCode tail ih =>
    cases selected : evaluatedCode other locals readCode with
    | none =>
      simp only [read, selected, Option.bind_eq_bind, Option.bind_none, Option.map_none]
      change none = (rules.display (.positive readCode tail.recipe) locals value)
      change none = (match SignatureKaposiKovacsDisplayedLocalCompiler.decoded other locals readCode (positiveArgument value) with
        | none => none
        | some predicate => _)
      simp only [SignatureKaposiKovacsDisplayedLocalCompiler.decoded, selected, Option.map_none]
    | some witness =>
      let inherited := rules.enterPositive readCode locals (positiveArgument value) (positiveFamily value witness)
      have reads := ih inherited (positiveNext value witness)
      simp only [read, selected, Option.bind_eq_bind, Option.bind_some]
      change _ = (rules.display (.positive readCode tail.recipe) locals value)
      change _ = (match SignatureKaposiKovacsDisplayedLocalCompiler.decoded other locals readCode (positiveArgument value) with
        | none => none
        | some predicate => _)
      simp only [SignatureKaposiKovacsDisplayedLocalCompiler.decoded, selected, Option.map_some]
      change ((read other identities tail inherited (positiveNext value witness)).map _).map _ =
        (rules.display tail.recipe inherited (positiveNext value witness)).map _
      rw [← reads]
      cases read other identities tail inherited (positiveNext value witness) <;> rfl

end Plan
/-- A raw positive operand accepted as a member in the current
ordinary scope. The term is retained even when the operand is itself
a compound application. -/
structure PositiveInput (host : Host.{u}) {current : Scope.{u}} {Γ : Context.{u}}
    (code : Term Γ russellUniverse.{u}) (change : Map current.total Γ) (raw : RawTerm) where
  lexical : Value current.total
  checked : RawTerm.elaborate host current raw = some lexical
  codeAt : Map current.total russellUniverse.{u}
  ordinary : MemberAt codeAt
  erases : lexical.eraseCore = some (.member codeAt ordinary)
  member : MemberAt (change.thenMap code.name)
  converted : host.identity.member ordinary = some member

namespace PositiveInput

variable {host : Host.{u}} {current : Scope.{u}} {Γ : Context.{u}} {code : Term Γ russellUniverse.{u}}
  {change : Map current.total Γ} {raw : RawTerm} (input : PositiveInput host code change raw)

def argument : Term current.total (Russell.decodeFibrant code.name).family.total :=
  SignatureLargeApplication.decodedArgument change code input.member

theorem argument_over :
    Over (Russell.decodeFibrant code.name).family.projection change input.argument :=
  SignatureLargeApplication.decodedArgument_at change code input.member

end PositiveInput

namespace ContextualData

variable {Γ X : Context.{u}} {a : Fibrant.{u+1,u} Γ} {body : Formed a.family.total}
  {fn : Term X (Formed.product a body).total} (data : ContextualData fn)

def actualResult : Map data.evaluated.total data.result.total := by
  rcases data with ⟨argument, result⟩
  cases result with
  | small family =>
    exact (family.family.reindexFamilyMap (ContextualData.resultAtArgument ⟨argument, .small family⟩)).value
  | large family =>
    exact (family.family.reindexFamilyMap (ContextualData.resultAtArgument ⟨argument, .large family⟩)).value

theorem actual_result_projects :
    (actualResult data).thenMap data.result.projection = data.evaluated.projection.thenMap data.resultAtArgument := by
  rcases data with ⟨_, result⟩
  cases result <;> rfl

theorem actual_result_reads :
    (actualResult data).thenMap (data.result.projection.thenMap
      (body.projection.pullbackForget (data.argument.projection.thenMap (PositiveData.ordinaryValue fn)))) =
    data.ordinaryResult := by
  rcases data with ⟨_, result⟩
  cases result <;> rfl

end ContextualData

namespace ExternalApplication

variable {scope : Scope.{u}} {domain : Fibrant.{u+1,u} scope.base} {Q R : Context.{u}}
  {over : Map Q scope.total} {body : Formed (scope.underExternal domain).total}
  (function : Map Q (Formed.product (sourceDomain scope domain) body).total)
  (atBase : function.thenMap (Formed.product (sourceDomain scope domain) body).projection = over)

private def evaluate := largeEvaluation (domain := domain) (over := over) body function
  fun point => congrArg (fun name => name.apply point) atBase

variable (predicate : Fibrant.{u+1,v} (Evaluation.BodySite (domain := domain) over body))

private abbrev displayProduct := (evaluate function atBase).displayProduct predicate

variable (displayed : Map R (displayProduct function atBase predicate).family.total)
  (argument : Map R (sourceDomain scope domain).family.total)
  (fits : argument.thenMap (sourceDomain scope domain).family.projection =
    displayed.thenMap ((displayProduct function atBase predicate).family.projection.thenMap over))

private def liftArgument : Map R (arguments scope domain over).family.total :=
  liftMap ((sourceDomain scope domain).family.reindexLift over)
    (displayed.thenMap (displayProduct function atBase predicate).family.projection) argument
    (fun point => congrArg (fun name => name.apply point) fits)

private theorem lift_argument_value :
    (liftArgument function atBase predicate displayed argument fits).thenMap (retain scope domain over).value = argument :=
  Map.equal_of_apply_eq fun point =>
    ((sourceDomain scope domain).family.reindexLift over).lift_value _ _ (congrArg (fun name => name.apply point) fits)

private def applyDisplayed :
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

private theorem apply_displayed_value {current : Scope.{u}} (erase : Map R current.total)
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

private theorem source_fits {current : Scope.{u}} (erase : Map R current.total)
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

end ExternalApplication

section Cursor

variable {host : Host.{u}} {scope current : Scope.{u}} {written : RawType} {type : TypeForm scope.total}
  {P Q R : Context.{u}} {over : Map P scope.total}
  {shape : Shape host scope written type} {value : ValueOver type over Q}
  (plan : Plan shape value) (erase : Map R current.total) (source : RawTerm)

structure Cursor where
  change : Map current.total scope.total
  term : Term current.total type.formed.total
  atChange : Over type.formed.projection change term
  sourceRead : RawTerm.elaborate host current source = some (.bound ⟨scope.total, type, change⟩ term atChange)
  displayed : Map R plan.family.total
  reads : displayed.thenMap (plan.family.projection.thenMap value.value) = erase.thenMap term.name

namespace Cursor

variable {plan erase source}

/-- A saturated decoded cursor is the typed operand of a subsequent
positive application. The erased reading is the original source term. -/
def finish {scope : Scope.{u}} {Q : Context.{u}} {over : Map P scope.total} {token : RawTerm}
    {code : Term scope.total russellUniverse.{u}} {read : RawTerm.code host scope token = some code}
    {value : ValueOver (.decoded code) over Q} {witness : CodeWitness (over.thenMap code.name)}
    (cursor : Cursor (Plan.done (read := read) (value := value) witness) erase source) :
    Reading host erase source :=
  ⟨scope.total, code, cursor.change, cursor.term, cursor.atChange, .bound cursor.sourceRead, P, over, Q,
    Domain.ofValue value witness, cursor.displayed, cursor.reads⟩

/-- The saturated identity cursor retains the full applied proof and
the two displayed faces read at its actual argument tuple. -/
def finishPath {scope : Scope.{u}} {Q : Context.{u}} {over : Map P scope.total} {left right : RawTerm}
    {first next : Term scope.total russellUniverse.{u}}
    {readFirst : RawTerm.code host scope left = some first} {readNext : RawTerm.code host scope right = some next}
    {value : ValueOver (.codeIdentity first next) over Q} {actual : Formed Q} {known : CanonicalDisplay value actual}
    (cursor : Cursor (Plan.identity (readFirst := readFirst) (readNext := readNext) actual (some known)) erase source) :
    DeclaredPath (host := host) (over := erase) source :=
  known.appliedPath cursor.change cursor.term cursor.atChange cursor.sourceRead cursor.displayed cursor.reads

section External

variable {domain : Fibrant.{u+1,u} scope.base} {body : TypeForm (scope.underExternal domain).total}
  {typeToken : Nat} {read : host.external.type scope.base typeToken = some domain}
  {shape : Shape host (scope.underExternal domain) written body}
  {value : ValueOver (.externalProduct (sourceDomain scope domain) body) over Q}
  {tail : Plan shape (externalNext value)} (cursor : Cursor (Plan.external (read := read) tail) erase source)
  {token : Nat} (input : Input (host := host) current ((sourceDomain scope domain).reindex cursor.change) token)

private structure ExternalCut (result : Formed
    (Evaluation.BodySite (domain := domain) (value.prior.thenMap over) body.formed))
    (shown : Map R (Plan.externalFamily value result).total) where
  name : Map R result.total
  reads : name.thenMap (result.projection.thenMap (externalNext value).value) =
    erase.thenMap (nativeCut current (sourceDomain scope domain) cursor.change input cursor.term cursor.atChange).name
  prefixReads : name.thenMap (result.projection.thenMap ((externalNext value).prior.thenMap
    (arguments scope domain (value.prior.thenMap over)).family.projection)) =
    shown.thenMap (Plan.externalFamily value result).projection

private def externalFibrantCut
    (predicate : Fibrant.{u+1,v} (Evaluation.BodySite (domain := domain) (value.prior.thenMap over) body.formed))
    (shown : Map R (ExternalApplication.displayProduct value.value value.agrees predicate).family.total)
    (reproduces : shown.thenMap
      ((ExternalApplication.displayProduct value.value value.agrees predicate).family.projection.thenMap value.value) =
        erase.thenMap cursor.term.name) :
    Witness predicate.family.projection
      ((ExternalApplication.liftArgument value.value value.agrees predicate shown
        (erase.thenMap (originalArgument current (sourceDomain scope domain) cursor.change input).name)
        (ExternalApplication.source_fits value.value value.agrees predicate shown erase cursor.change
          cursor.term cursor.atChange input reproduces)).thenMap (ExternalApplication.evaluate value.value value.agrees).site) :=
  ExternalApplication.applyDisplayed value.value value.agrees predicate shown
    (erase.thenMap (originalArgument current (sourceDomain scope domain) cursor.change input).name)
    (ExternalApplication.source_fits value.value value.agrees predicate shown erase cursor.change
      cursor.term cursor.atChange input reproduces)

private theorem external_fibrant_cut_reads
    (predicate : Fibrant.{u+1,v} (Evaluation.BodySite (domain := domain) (value.prior.thenMap over) body.formed))
    (shown : Map R (ExternalApplication.displayProduct value.value value.agrees predicate).family.total)
    (reproduces : shown.thenMap
      ((ExternalApplication.displayProduct value.value value.agrees predicate).family.projection.thenMap value.value) =
        erase.thenMap cursor.term.name) :
    (externalFibrantCut cursor input predicate shown reproduces).name.thenMap
      (predicate.family.projection.thenMap (externalNext value).value) =
        erase.thenMap (nativeCut current (sourceDomain scope domain) cursor.change input cursor.term cursor.atChange).name :=
  ExternalApplication.apply_displayed_value value.value value.agrees predicate shown
    (erase.thenMap (originalArgument current (sourceDomain scope domain) cursor.change input).name)
    (ExternalApplication.source_fits value.value value.agrees predicate shown erase cursor.change
      cursor.term cursor.atChange input reproduces)
    erase cursor.change cursor.term cursor.atChange input reproduces rfl

private theorem external_fibrant_cut_prefix
    (predicate : Fibrant.{u+1,v} (Evaluation.BodySite (domain := domain) (value.prior.thenMap over) body.formed))
    (shown : Map R (ExternalApplication.displayProduct value.value value.agrees predicate).family.total)
    (reproduces : shown.thenMap
      ((ExternalApplication.displayProduct value.value value.agrees predicate).family.projection.thenMap value.value) =
        erase.thenMap cursor.term.name) :
    (externalFibrantCut cursor input predicate shown reproduces).name.thenMap
      (predicate.family.projection.thenMap ((externalNext value).prior.thenMap
        (arguments scope domain (value.prior.thenMap over)).family.projection)) =
      shown.thenMap (ExternalApplication.displayProduct value.value value.agrees predicate).family.projection := by
  have known := (externalFibrantCut cursor input predicate shown reproduces).reads
  exact congrArg (fun name => name.thenMap ((externalNext value).prior.thenMap
    (arguments scope domain (value.prior.thenMap over)).family.projection)) known

private def externalCut (result : Formed (Evaluation.BodySite (domain := domain) (value.prior.thenMap over) body.formed))
    (shown : Map R (Plan.externalFamily value result).total)
    (reproduces : shown.thenMap ((Plan.externalFamily value result).projection.thenMap value.value) =
      erase.thenMap cursor.term.name) : ExternalCut cursor input result shown := by
  cases result with
  | small predicate =>
    exact ⟨(externalFibrantCut cursor input predicate shown reproduces).name,
      external_fibrant_cut_reads cursor input predicate shown reproduces,
      external_fibrant_cut_prefix cursor input predicate shown reproduces⟩
  | large predicate =>
    exact ⟨(externalFibrantCut cursor input predicate shown reproduces).name,
      external_fibrant_cut_reads cursor input predicate shown reproduces,
      external_fibrant_cut_prefix cursor input predicate shown reproduces⟩

def externalStep : Cursor tail erase (.externalApply source token) where
  change := (originalArgument current (sourceDomain scope domain) cursor.change input).name
  term := nativeCut current (sourceDomain scope domain) cursor.change input cursor.term cursor.atChange
  atChange := native_cut_at current (sourceDomain scope domain) cursor.change input cursor.term cursor.atChange
  sourceRead := by
    rw [RawTerm.elaborate, cursor.sourceRead]
    exact native_accepted current (sourceDomain scope domain) cursor.change input cursor.term cursor.atChange
  displayed := (externalCut cursor input tail.family cursor.displayed cursor.reads).name
  reads := (externalCut cursor input tail.family cursor.displayed cursor.reads).reads

theorem external_step_prefix :
    (externalStep cursor input).displayed.thenMap (tail.family.projection.thenMap ((externalNext value).prior.thenMap
      (arguments scope domain (value.prior.thenMap over)).family.projection)) =
      cursor.displayed.thenMap (Plan.external (read := read) tail).family.projection :=
  (externalCut cursor input tail.family cursor.displayed cursor.reads).prefixReads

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
  {witness : CodeWitness (over.thenMap code.name)} {tail : Plan shape (positiveNext value witness)}
  (cursor : Cursor (Plan.positive (read := read) witness tail) erase source)
  {raw : RawTerm} (payload : PositiveInput host code cursor.change raw)

abbrev positiveDomain := Domain.ofValue (positiveArgument value) witness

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

def positiveStep : Cursor tail erase (.positiveApply source raw) where
  change := payload.argument.name
  term := positiveCut cursor payload
  atChange := SignatureLargeApplication.apply_at cursor.change body.formed cursor.term cursor.atChange
    payload.argument payload.argument_over
  sourceRead := (RawTerm.positive_apply_iff host current _ _ _).mpr
    ⟨_, _, cursor.sourceRead, payload.checked,
      (Value.positiveApply_product_iff host.identity cursor.change code body cursor.term cursor.atChange _ _).mpr
        ⟨payload.codeAt, payload.ordinary, payload.member, payload.erases, payload.converted, rfl⟩⟩
  displayed := (positiveOutput cursor payload lifted).thenMap
    (ContextualData.actualResult (Plan.positiveData witness tail))
  reads := by
    have projects := congrArg (positiveOutput cursor payload lifted).thenMap
      (ContextualData.actual_result_reads (Plan.positiveData witness tail))
    exact projects.trans (((Plan.positiveData witness tail).application_reads (shownFunction cursor) (shownArgument cursor payload lifted)).trans
      (application_name (Term.named value.value) (functionParameter cursor) (positiveSite cursor payload) rfl
        erase cursor.change cursor.term cursor.atChange payload.argument payload.argument_over cursor.reads (positive_site_read cursor payload)))

/-- The result remains over the exact lifted displayed argument after
the mixed positive cut. Its ordinary value is recorded by the cursor. -/
theorem positive_step_argument :
    (positiveStep cursor payload lifted).displayed.thenMap tail.family.projection =
      lifted.name.thenMap (Plan.positiveData witness tail).resultAtArgument := by
  have project := congrArg (positiveOutput cursor payload lifted).thenMap
    (ContextualData.actual_result_projects (Plan.positiveData witness tail))
  have argument := (Plan.positiveData witness tail).apply_at
    (shownFunction cursor) (shownArgument cursor payload lifted)
  exact project.trans (congrArg (fun map => map.thenMap (Plan.positiveData witness tail).resultAtArgument) argument)

end Positive
end Cursor
end Cursor

section Field

variable {host : Host.{u}} {scope : Scope.{u}} {written : RawType} {type : TypeForm scope.total}
  {P : Context.{u}} {over : Map P scope.total} {shape : Shape host scope written type}
  (plan : Plan shape (fieldValue type over))

abbrev generated : Formed (FieldContext type over) := plan.family

theorem compiled_family (other : OtherCodes host) (identities : CodeIdentities host) (locals : Locals host over)
    {step : Step (host := host) type over}
    (chosen : Plan.read other identities shape locals (fieldValue type over) = some plan)
    (accepted : compileField other identities locals shape.recipe = some step) :
    step.family = generated plan := by
  have discovered := (Plan.read_exact other identities shape locals (fieldValue type over)).symm.trans
    (congrArg (fun option => option.map (fun (candidate : Plan shape (fieldValue type over)) => candidate.family)) chosen)
  have actual : compileField other identities locals shape.recipe =
      ((SignatureKaposiKovacsDisplayedLocalCompiler.rules other identities).display shape.recipe locals
        (fieldValue type over)).map (fun family => ⟨family, locals.bind family none⟩) := by
    cases shape <;> rfl
  rw [discovered] at actual
  exact congrArg Step.family (Option.some.inj (accepted.symm.trans actual))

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


def withField {out : Type v} (family : Formed (FieldContext type over))
    (same : family = generated plan) (suffix : DisplayedFields tail (fieldErase family))
    (next : Cursor plan suffix.total.erase (.variable rest.length) → Option out) : Option out := by
  subst family
  exact next (rootCursor plan tail suffix)

end Field

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedDecodedSpine

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedCompilationTrace

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType)
open SignatureKaposiKovacsDisplayedLocalCompiler (OtherCodes CodeIdentities)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe ValueOver fieldValue)
open SignatureKaposiKovacsDisplayedDecodedSpine (Shape Plan Cursor)
open SignatureLexicalTypeClosure (TypeForm)

noncomputable section

variable {host : Host.{u}} {other : OtherCodes host} {identities : CodeIdentities host}
  {last : Scope.{u}} {context : Context.{u}} {erase : Map context last.total}

/-- Recover a cursor at a compiled function or decoded variable. The
continuation receives the original source slot and the exact displayed
family read from the accepted declaration. -/
def FieldSuffix.withDecodedSpine {out : Type v} (reference : FieldSuffix other identities last context erase)
    (next : ∀ {scope : Scope.{u}} {written : RawType} {type : TypeForm scope.total} {shape : Shape host scope written type}
      {P Q : Context.{u}} {over : Map P scope.total} {value : ValueOver type over Q}
      (plan : Plan shape value), Cursor plan erase (.variable reference.rest.length) → Option out) : Option out := by
  rcases reference with ⟨field, rest, tail, display, nativeEnd, displayedEnd, erasure⟩
  cases nativeEnd
  cases displayedEnd
  cases erasure
  exact (Shape.ofRecipe (Recipe.ofDerives field.source)).bind fun shape =>
    match found : Plan.read other identities shape field.locals (fieldValue field.type field.over) with
    | none => none
    | some plan =>
      have same : Recipe.ofDerives field.source = shape.recipe := eq_of_heq (Recipe.source_unique _ _)
      have exactDisplay := SignatureKaposiKovacsDisplayedDecodedSpine.compiled_family plan other identities field.locals
        found (same ▸ field.accepted)
      SignatureKaposiKovacsDisplayedDecodedSpine.withField plan tail field.generated.family exactDisplay display (next plan)

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedCompilationTrace
