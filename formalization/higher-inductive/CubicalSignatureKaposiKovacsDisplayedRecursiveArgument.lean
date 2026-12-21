import CubicalSignatureKaposiKovacsDisplayedRecursiveArgumentGeometry

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedRecursiveArgument

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureLexicalTypeClosure (TypeForm Value)
open SignatureKaposiKovacsSyntax (Scope Host RawType RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode CodeWitness)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe ValueOver fieldValue)
open SignatureKaposiKovacsDisplayedMixedSpine (Shape Plan Cursor compiled_family rootCursor)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open SignatureKaposiKovacsDisplayedMixedArgument (Domain)
open SignatureKaposiKovacsDisplayedNestedDerivedApplication (Input)
open SignatureKaposiKovacsDisplayedExternal (sourceDomain liftMap)
open SignatureKaposiKovacsDisplayedPositive (PositiveData ContextualData)
open SignatureLargeFormations (Formed)
open SignatureLargeApplication (Over)

universe u

noncomputable section

/-- A positive application records the entire written operand. -/
inductive Argument where
  | external (token : Nat)
  | positive (source : RawTerm)

def Argument.apply (head : RawTerm) : Argument → RawTerm
  | .external token => .externalApply head token
  | .positive source => .positiveApply head source

def apply : RawTerm → List Argument → RawTerm
  | head, [] => head
  | head, arg :: tail => apply (arg.apply head) tail

theorem apply_append (head : RawTerm) (args tail : List Argument) :
    apply head (args ++ tail) = apply (apply head args) tail := by
  induction args generalizing head with
  | nil => rfl
  | cons _ _ ih => exact ih _

def parse : RawTerm → Option (Nat × List Argument)
  | .variable slot => some (slot, [])
  | .externalApply function token => (parse function).map fun (slot, args) => (slot, args ++ [.external token])
  | .positiveApply function argument => (parse function).map fun (slot, args) => (slot, args ++ [.positive argument])
  | _ => none

theorem parse_exact (source : RawTerm) {slot : Nat} {args : List Argument} (found : parse source = some (slot, args)) :
    apply (.variable slot) args = source := by
  induction source generalizing slot args with
  | «variable» index =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj found)
    rfl
  | externalApply function argument ih =>
    obtain ⟨⟨index, history⟩, success, same⟩ := Option.map_eq_some_iff.mp found
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    rw [apply_append, ih success]
    rfl
  | positiveApply function argument ih _ =>
    obtain ⟨⟨index, history⟩, success, same⟩ := Option.map_eq_some_iff.mp found
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    rw [apply_append, ih success]
    rfl
  | _ => cases found

private theorem named_application {Γ X Y Δ : Context.{u}} {a : Fibrant.{u+1,u} Γ} {body : Formed a.family.total}
    (generic : Term X (Formed.product a body).total) (prefixMap : Map Y X)
    (arg : Map Y (PositiveData.ordinary generic).family.total)
    (projects : arg.thenMap (PositiveData.ordinary generic).family.projection = prefixMap)
    (erase : Map Y Δ) (change : Map Δ Γ)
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

section CodeStep

variable {host : Host.{u}} {scope current : Scope.{u}} {written : RawType}
  {P Q R : Context.{u}} {over : Map P scope.total} {erase : Map R current.total} {source argument : RawTerm}
  {code : Term scope.total russellUniverse.{u}} {body : TypeForm (scope.decoded code).total}
  {typeRead : RawTerm} {read : RawTerm.code host scope typeRead = some code}
  {shape : Shape host (scope.decoded code) written body}
  {value : ValueOver (.inductiveProduct code body) over Q}
  {witness : CodeWitness (over.thenMap code.name)} {tail : Plan shape (Shape.positiveNext value witness)}
  (cursor : Cursor (Plan.positive (read := read) witness tail) erase source)
  {reading : Reading host erase argument} (payload : Source reading code cursor.change)

private abbrev functionParameter := cursor.displayed.thenMap (Plan.positiveData witness tail).displayed.family.projection

private theorem argument_fits {d : Nat} (parameter : R.At d) :
    (Russell.decodeFibrant code.name).family.projection.apply (payload.argument.name.apply (erase.apply parameter)) =
      (PositiveData.parameter (Term.named value.value)).apply ((functionParameter cursor).apply parameter) :=
  (payload.argument_over (erase.apply parameter)).trans
    ((cursor.atChange (erase.apply parameter)).symm.trans
      ((congrArg (fun name => (TypeForm.inductiveProduct code body).formed.projection.apply (name.apply parameter))
        cursor.reads).symm))

def codePositiveSite : Map R (PositiveData.ordinary (Term.named value.value)).family.total :=
  liftMap ((Russell.decodeFibrant code.name).family.reindexLift (PositiveData.parameter (Term.named value.value)))
    (functionParameter cursor) (erase.thenMap payload.argument.name) (argument_fits cursor payload)

theorem code_positive_site_read :
    (codePositiveSite cursor payload).thenMap (PositiveData.ordinaryValue (Term.named value.value)) =
      erase.thenMap payload.argument.name :=
  Map.equal_of_apply_eq fun parameter =>
    ((Russell.decodeFibrant code.name).family.reindexLift (PositiveData.parameter (Term.named value.value))).lift_value
      ((functionParameter cursor).apply parameter) (payload.argument.name.apply (erase.apply parameter))
      (argument_fits cursor payload parameter)

private abbrev positiveDomain := Domain.ofValue (Shape.positiveArgument value) witness

theorem code_positive_site_parameter :
    (codePositiveSite cursor payload).thenMap (Shape.positiveArgument value).prior =
      (functionParameter cursor).thenMap value.prior :=
  Map.equal_of_apply_eq fun _ => rfl

variable (shown : (positiveDomain (value := value) (witness := witness)).Lift (codePositiveSite cursor payload))

theorem code_positive_argument_native :
    shown.name.thenMap ((Shape.positiveFamily value witness).projection.thenMap (Shape.positiveArgument value).value) =
      erase.thenMap payload.argument.name :=
  (congrArg (fun map => map.thenMap (Shape.positiveArgument value).value) shown.over).trans
    (code_positive_site_read cursor payload)

theorem code_positive_argument_prior :
    shown.name.thenMap ((Shape.positiveFamily value witness).projection.thenMap (Shape.positiveArgument value).prior) =
      (functionParameter cursor).thenMap value.prior :=
  (congrArg (fun map => map.thenMap (Shape.positiveArgument value).prior) shown.over).trans
    (code_positive_site_parameter cursor payload)

private def shownFunction : (Plan.positiveData witness tail).FunctionSection (functionParameter cursor) :=
  ⟨cursor.displayed, rfl⟩

private def shownArgument : (Plan.positiveData witness tail).DomainSection (functionParameter cursor) :=
  ⟨codePositiveSite cursor payload, rfl, shown.name, shown.over⟩

def codePositiveStep : Cursor tail erase (.positiveApply source argument) where
  change := payload.argument.name
  term := SignatureLargeApplication.apply cursor.change body.formed cursor.term cursor.atChange payload.argument payload.argument_over
  atChange := SignatureLargeApplication.apply_at cursor.change body.formed cursor.term cursor.atChange
    payload.argument payload.argument_over
  sourceRead := (RawTerm.positive_apply_iff host current _ _ _).mpr
    ⟨_, _, cursor.sourceRead, reading.checked,
      (Value.positiveApply_product_iff host.identity cursor.change code body cursor.term cursor.atChange _ _).mpr
        ⟨reading.ordinaryCode, reading.ordinaryMember, payload.member, reading.erases, payload.converted, rfl⟩⟩
  displayed := ((Plan.positiveData witness tail).apply (shownFunction cursor) (shownArgument cursor payload shown)).thenMap
    (tail.family.family.reindexFamilyMap (Plan.positiveData witness tail).resultAtArgument).value
  reads :=
    ((Plan.positiveData witness tail).application_reads (shownFunction cursor) (shownArgument cursor payload shown)).trans
      (named_application (Term.named value.value) (functionParameter cursor) (codePositiveSite cursor payload) rfl
        erase cursor.change cursor.term cursor.atChange payload.argument payload.argument_over cursor.reads
        (code_positive_site_read cursor payload))

/-- The produced displayed value retains the actual selected
argument in the original generic body site. -/
theorem code_positive_step_site :
    (codePositiveStep cursor payload shown).displayed.thenMap tail.family.family.projection =
      shown.name.thenMap (Plan.positiveData witness tail).resultAtArgument :=
  congrArg (fun name => name.thenMap (Plan.positiveData witness tail).resultAtArgument)
    ((Plan.positiveData witness tail).apply_at (shownFunction cursor) (shownArgument cursor payload shown))

theorem code_positive_step_argument :
    (codePositiveStep cursor payload shown).displayed.thenMap
        (tail.family.family.projection.thenMap (Shape.positiveNext value witness).prior) = shown.name :=
  congrArg (fun name => name.thenMap (Shape.positiveNext value witness).prior)
    (code_positive_step_site cursor payload shown)

end CodeStep

/-- Package an actual universe-ending cursor, retaining its type,
declaration and predicate as the rest of the term is read. -/
structure CodeStage (host : Host.{u}) {current : Scope.{u}} {R : Context.{u}}
    (erase : Map R current.total) (written : RawTerm) where
  scope : Scope.{u}
  sourceType : RawType
  type : TypeForm scope.total
  shape : Shape host scope sourceType type
  prefixContext : Context.{u}
  siteContext : Context.{u}
  over : Map prefixContext scope.total
  value : ValueOver type over siteContext
  plan : Plan shape value
  cursor : Cursor plan erase written

namespace CodeStage

variable {host : Host.{u}} {scope current : Scope.{u}} {R P Q : Context.{u}}
  {erase : Map R current.total} {source argument : RawTerm}
  {written : RawType} {type : TypeForm scope.total} {shape : Shape host scope written type}
  {over : Map P scope.total} {value : ValueOver type over Q} {plan : Plan shape value}

def ofCursor (cursor : Cursor plan erase source) : CodeStage host erase source :=
  ⟨scope, written, type, shape, P, Q, over, value, plan, cursor⟩

def finish (stage : CodeStage host erase source) : Option (CheckedCode host erase source) := by
  rcases stage with ⟨scope, written, type, shape, P, Q, over, value, plan, cursor⟩
  cases plan with
  | done => exact some cursor.finish
  | external _ => exact none
  | positive _ _ => exact none

def external (stage : CodeStage host erase source) (token : Nat) :
    Option (CodeStage host erase (.externalApply source token)) := by
  rcases stage with ⟨scope, written, type, shape, P, Q, over, value, plan, cursor⟩
  cases plan with
  | done => exact none
  | positive _ _ => exact none
  | @external scope typeToken written domain body read shape P Q over value tail =>
    exact (Input.find current host ((sourceDomain scope domain).reindex cursor.change) token).map
      fun input => ofCursor (cursor.externalStep input)

private def positiveAt
    {domain : Term scope.total russellUniverse.{u}} {body : TypeForm (scope.decoded domain).total}
    {typeRead : RawTerm} {read : RawTerm.code host scope typeRead = some domain}
    {shape : Shape host (scope.decoded domain) written body}
    {value : ValueOver (.inductiveProduct domain body) over Q}
    {witness : CodeWitness (over.thenMap domain.name)} {tail : Plan shape (Shape.positiveNext value witness)}
    (cursor : Cursor (Plan.positive (read := read) witness tail) erase source) (reading : Reading host erase argument) :
    Option (CodeStage host erase (.positiveApply source argument)) :=
  match Source.check reading domain cursor.change with
  | none => none
  | some payload =>
    (runLift (Domain.ofValue (Shape.positiveArgument value) witness) payload (codePositiveSite cursor payload)
      (code_positive_site_read cursor payload)).map fun shown =>
        ofCursor (codePositiveStep cursor payload shown)

private def dispatchPositive (reading : Reading host erase argument) :
    ∀ {scope : Scope.{u}} {written} {type : TypeForm scope.total}
      {shape : Shape host scope written type} {P Q : Context.{u}} {over : Map P scope.total}
      {value : ValueOver type over Q} {plan : Plan shape value},
      Cursor plan erase source → Option (CodeStage host erase (.positiveApply source argument))
  | _, _, _, _, _, _, _, _, .positive _ _, cursor => positiveAt cursor reading
  | _, _, _, _, _, _, _, _, _, _ => none

def positive (stage : CodeStage host erase source) (reading : Reading host erase argument) :
    Option (CodeStage host erase (.positiveApply source argument)) :=
  dispatchPositive reading stage.cursor

/-- At an actual positive binder the two independent checks are visible
    without exposing the staging dispatch. -/
theorem positive_ofCursor
    {domain : Term scope.total russellUniverse.{u}} {body : TypeForm (scope.decoded domain).total}
    {typeRead : RawTerm} {read : RawTerm.code host scope typeRead = some domain}
    {shape : Shape host (scope.decoded domain) written body}
    {value : ValueOver (.inductiveProduct domain body) over Q}
    {witness : CodeWitness (over.thenMap domain.name)} {tail : Plan shape (Shape.positiveNext value witness)}
    (cursor : Cursor (Plan.positive (read := read) witness tail) erase source)
    (reading : Reading host erase argument) :
    (ofCursor cursor).positive reading =
      match Source.check reading domain cursor.change with
      | none => none
      | some payload =>
        (runLift (Domain.ofValue (Shape.positiveArgument value) witness) payload (codePositiveSite cursor payload)
          (code_positive_site_read cursor payload)).map (fun shown =>
            ofCursor (codePositiveStep cursor payload shown)) := rfl

theorem positive_exact
    {domain : Term scope.total russellUniverse.{u}} {body : TypeForm (scope.decoded domain).total}
    {typeRead : RawTerm} {read : RawTerm.code host scope typeRead = some domain}
    {shape : Shape host (scope.decoded domain) written body}
    {value : ValueOver (.inductiveProduct domain body) over Q}
    {witness : CodeWitness (over.thenMap domain.name)} {tail : Plan shape (Shape.positiveNext value witness)}
    (cursor : Cursor (Plan.positive (read := read) witness tail) erase source) (reading : Reading host erase argument)
    (payload : Source reading domain cursor.change)
    (matched : Matches (reading := reading) (Domain.ofValue (Shape.positiveArgument value) witness)
      (codePositiveSite cursor payload)) :
    (ofCursor cursor).positive reading =
      some (ofCursor (codePositiveStep cursor payload (lift (Domain.ofValue (Shape.positiveArgument value) witness)
        payload (codePositiveSite cursor payload) (code_positive_site_read cursor payload) matched))) := by
  change positiveAt cursor reading = _
  unfold positiveAt
  rw [payload.check_exact]
  dsimp only
  rw [run_lift_exact _ payload (codePositiveSite cursor payload) (code_positive_site_read cursor payload) matched]
  rfl

theorem positive_byCode_exact
    {domain : Term scope.total russellUniverse.{u}} {body : TypeForm (scope.decoded domain).total}
    {typeRead : RawTerm} {read : RawTerm.code host scope typeRead = some domain}
    {shape : Shape host (scope.decoded domain) written body}
    {value : ValueOver (.inductiveProduct domain body) over Q}
    {witness : CodeWitness (over.thenMap domain.name)} {tail : Plan shape (Shape.positiveNext value witness)}
    (cursor : Cursor (Plan.positive (read := read) witness tail) erase source) (reading : Reading host erase argument)
    (payload : Source reading domain cursor.change)
    (same : (codePositiveSite cursor payload).thenMap (Domain.ofValue (Shape.positiveArgument value) witness).codeAt =
      reading.displayedCode) :
    (ofCursor cursor).positive reading =
      some (ofCursor (codePositiveStep cursor payload (liftByCode (Domain.ofValue (Shape.positiveArgument value) witness)
        (codePositiveSite cursor payload) same))) := by
  change positiveAt cursor reading = _
  unfold positiveAt
  rw [payload.check_exact]
  dsimp only
  rw [run_lift_code_exact _ payload (codePositiveSite cursor payload) (code_positive_site_read cursor payload) same]
  rfl

end CodeStage
end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedRecursiveArgument

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedCompilationTrace

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCompiler (OtherCodes CodeIdentities)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe fieldValue)
open SignatureKaposiKovacsDisplayedMixedSpine (Shape Plan rootCursor compiled_family)
open SignatureKaposiKovacsDisplayedRecursiveArgument (CodeStage)

universe u

variable {host : Host.{u}} {other : OtherCodes host} {identities : CodeIdentities host}
  {last : Scope.{u}} {R : Context.{u}} {erase : Map R last.total}

/-- Open the actual universe-ending function at its retained field,
before any of the written application operands are processed. -/
noncomputable def FieldSuffix.openCodeStage (ref : FieldSuffix other identities last R erase) :
    Option (CodeStage host erase (.variable ref.rest.length)) := by
  rcases ref with ⟨field, rest, tail, shown, nativeEnd, displayedEnd, erasure⟩
  cases nativeEnd
  cases displayedEnd
  cases erasure
  rcases field with ⟨scope, P, over, locals, written, type, source, step, accepted⟩
  exact (Shape.ofRecipe (Recipe.ofDerives source)).bind fun shape =>
    match found : Plan.read other identities shape locals (fieldValue type over) with
    | none => none
    | some plan => by
      have recipe : Recipe.ofDerives source = shape.recipe := eq_of_heq (Recipe.source_unique _ _)
      let generated := compiled_family plan other identities locals found (recipe ▸ accepted)
      have openField {family} (same : family = SignatureKaposiKovacsDisplayedMixedSpine.generated plan)
          (shown : SignatureKaposiKovacsDisplayedTelescope.DisplayedFields tail
            (SignatureKaposiKovacsDisplayedTelescope.fieldErase family)) :
          CodeStage host shown.total.erase (.variable rest.length) := by
        subst family
        exact CodeStage.ofCursor (rootCursor plan tail shown)
      exact some (openField generated shown)

end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedCompilationTrace
