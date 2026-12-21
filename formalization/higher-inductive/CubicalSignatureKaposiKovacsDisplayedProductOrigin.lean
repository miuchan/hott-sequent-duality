import CubicalSignatureKaposiKovacsDisplayedInfinitaryApplyKernel
import CubicalSignatureKaposiKovacsDisplayedInfinitaryOrigin

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedInfinitaryCodes

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term MemberAt)
open SignatureExternalProducts (Argument)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading Native)
open SignatureKaposiKovacsDisplayedMixedArgument (Domain)
open SignatureKaposiKovacsDisplayedProductRecursion (ValueOver)
open SignatureLargeApplication (Over)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType)
open SignatureKaposiKovacsDisplayedLocalCodes (Locals CheckedCode CodeWitness ScopeWeakening)
open SignatureKaposiKovacsDisplayedLocalCompiler (OtherCodes CodeIdentities selectCode)
open SignatureKaposiKovacsDisplayedCompilationTrace (FieldSuffix)
open SignatureKaposiKovacsDisplayedExternal (arguments retain localArgument local_argument sourceArgument)

universe u

noncomputable section

/-- The actual small product expression and its body predicate at the
prefix where the function was declared. -/
structure ProductOrigin (host : Host.{u}) where
  scope : Scope.{u}
  context : Context.{u}
  over : Map context scope.total
  domainToken : Nat
  source : RawTerm
  domain : Fibrant.{u+1,u} scope.base
  checkedDomain : host.external.type scope.base domainToken = some domain
  body : CheckedCode host (scope := scope.underExternal domain) (retain scope domain over).value source

namespace ProductOrigin

variable {host : Host.{u}}

abbrev code (origin : ProductOrigin host) : CheckedCode host origin.over (.infinitaryProduct origin.domainToken origin.source) :=
  compile origin.over origin.checkedDomain origin.body

variable {scope : Scope.{u}} {E : Context.{u}} {over : Map E scope.total}

private abbrev projection (domain : Fibrant.{u+1,u} scope.base) := (arguments scope domain over).family.projection

private theorem external_square (domain : Fibrant.{u+1,u} scope.base) :
    (projection (over := over) domain).thenMap over =
      (retain scope domain over).value.thenMap (ScopeWeakening.external scope domain).map :=
  (Map.equal_of_apply_eq (retain scope domain over).over).symm

/-- Read in the lexical prefix of the original field, using the same
lookup and predicate assignment as its accepted compilation. -/
def bodyAt (other : OtherCodes host) (locals : Locals host over)
    (domain : Fibrant.{u+1,u} scope.base) (source : RawTerm) :
    Option (CheckedCode host (scope := scope.underExternal domain) (retain scope domain over).value source) :=
  selectCode other (locals.weaken (ScopeWeakening.external scope domain) (projection (over := over) domain)
    (external_square (over := over) domain)) source

theorem body_variable (other : OtherCodes host) (locals : Locals host over)
    (domain : Fibrant.{u+1,u} scope.base) (slot : Nat)
    {code : CheckedCode host over (.variable slot)} (found : locals slot = some code) :
    bodyAt other locals domain (.variable slot) =
      some (code.weaken (ScopeWeakening.external scope domain) (projection (over := over) domain)
        (external_square (over := over) domain)) := by
  have read := locals.weaken_lookup (ScopeWeakening.external scope domain) (projection (over := over) domain)
    (external_square (over := over) domain) slot
  rw [found] at read
  exact read

variable {other : OtherCodes host} {identities : CodeIdentities host}
  {last : Scope.{u}} {P : Context.{u}} {erase : Map P last.total}
  (reference : FieldSuffix other identities last P erase)

/-- Recover original evidence only when the selected declaration
code is the exact compilation of this body, including its witness. -/
def ofFieldSuffix : Option (ProductOrigin host) := by
  classical
  exact match reference.field.written with
  | .decode (.infinitaryProduct token source) =>
    match (host.external.type reference.field.scope.base token).attach with
    | none => none
    | some domain =>
      match bodyAt other reference.field.locals domain.val source,
          selectCode other reference.field.locals (.infinitaryProduct token source) with
      | some body, some found =>
        let origin : ProductOrigin host :=
          ⟨reference.field.scope, reference.field.context, reference.field.over, token, source,
            domain.val, domain.property, body⟩
        if found = origin.code then some origin else none
      | _, _ => none
  | _ => none

theorem ofFieldSuffix_replays {token : Nat} {source : RawTerm}
    (written : reference.field.written = .decode (.infinitaryProduct token source))
    {domain : Fibrant.{u+1,u} reference.field.scope.base}
    (domainRead : host.external.type reference.field.scope.base token = some domain)
    {body : CheckedCode host (scope := reference.field.scope.underExternal domain)
        (retain reference.field.scope domain reference.field.over).value source}
    (bodyRead : bodyAt other reference.field.locals domain source = some body)
    (chosen : selectCode other reference.field.locals (.infinitaryProduct token source) =
      some (compile reference.field.over domainRead body)) :
    ofFieldSuffix reference =
      some ⟨reference.field.scope, reference.field.context, reference.field.over, token, source,
        domain, domainRead, body⟩ := by
  classical
  unfold ofFieldSuffix
  rw [written]
  dsimp only
  rw (config := { transparency := .default }) [Option.attach_eq_some _ ⟨domain, domainRead⟩]
  dsimp only
  rw (config := { transparency := .default }) [bodyRead, chosen]
  exact ite_eq_left rfl


section Operand

variable (origin : ProductOrigin host) {current : Scope.{u}} {E : Context.{u}} {over : Map E current.total}
  {source : RawTerm}

/-- A bound function aligned with the original declaration, including
the actual parameter, native member and displayed value. -/
structure Input (over : Map E current.total) (source : RawTerm) where
  change : Map current.total origin.scope.total
  term : Term current.total (Russell.decodeFibrant origin.code.code.name).family.total
  atChange : Over (Russell.decodeFibrant origin.code.code.name).family.projection change term
  checked : RawTerm.elaborate host current source =
    some (.bound ⟨origin.scope.total, .decoded origin.code.code, change⟩ term atChange)
  site : Context.{u}
  value : ValueOver (.decoded origin.code.code) origin.over site
  displayed : Map E (Domain.ofValue value origin.code.witness).family.total
  reads : displayed.thenMap ((Domain.ofValue value origin.code.witness).family.projection.thenMap value.value) =
    over.thenMap term.name

/-- Forget only the association with the declaration. All selected
ordinary and displayed data are retained in the old reading. -/
def Input.reading (input : Input origin over source) : Reading host over source :=
  ⟨origin.scope.total, origin.code.code, input.change, input.term, input.atChange, .bound input.checked,
    origin.context, origin.over, input.site, Domain.ofValue input.value origin.code.witness, input.displayed, input.reads⟩

/-- Check the original scope, code and predicate of the actual bound
reading before using the declaration's product. -/
def readInput (function : Reading host over source) : Option (Input origin over source) := by
  classical
  rcases function with ⟨nativeContext, code, change, term, atChange, native, shownContext, shownMap,
    site, domain, displayed, reads⟩
  by_cases oldContext : nativeContext = origin.scope.total
  · subst nativeContext
    by_cases oldCode : code = origin.code.code
    · subst code
      by_cases oldShown : shownContext = origin.context
      · subst shownContext
        by_cases oldMap : shownMap = origin.over
        · subst shownMap
          rcases domain with ⟨parameters, ordinary, fits, witness⟩
          by_cases oldWitness : witness = origin.code.witness
          · subst witness
            cases native with
            | bound checked =>
              exact some ⟨change, term, atChange, checked, site, ⟨parameters, ordinary, fits⟩, displayed, reads⟩
            | core => exact none
          · exact none
        · exact none
      · exact none
    · exact none
  · exact none

theorem readInput_replays (input : Input origin over source) :
    readInput origin input.reading = some input := by
  rcases input with ⟨change, term, atChange, checked, site, ⟨parameters, ordinary, fits⟩, displayed, reads⟩
  simp [Input.reading, readInput, Domain.ofValue]


/-- The actual displayed function, selected over the original product witness. -/
structure Selection (origin : ProductOrigin host) {current : Scope.{u}} {E : Context.{u}}
    (_over : Map E current.total) (_source : RawTerm) where
  site : Context.{u}
  value : ValueOver (.decoded origin.code.code) origin.over site
  displayed : Map E (Domain.ofValue value origin.code.witness).family.total

abbrev Input.selection (input : Input origin over source) : Selection origin over source :=
  ⟨input.site, input.value, input.displayed⟩

section Result

variable {origin}
variable (input : Selection origin over source) (argument : Argument origin.domain)

abbrev Selection.bodyParameter : Map E (arguments origin.scope origin.domain origin.over).family.total :=
  retainedArgument origin.over origin.domain origin.body.code origin.body.witness input.value input.displayed argument

abbrev Selection.bodyValue : Map E Russell.decoded.{u}.total :=
  (retainedOrdinary origin.over origin.domain origin.body.code origin.body.witness input.value input.displayed argument).thenMap
    (Russell.decoded.reindexFamilyMap origin.body.code.name).value

abbrev Selection.resultName : Map E russellUniverse.{u} :=
  (input.bodyParameter argument).thenMap (bodyCode origin.over origin.domain origin.body.code)

private def resultWitness (code : Map current.total russellUniverse.{u})
    (aligned : input.resultName argument = over.thenMap code) : CodeWitness (over.thenMap code) :=
  let earlier := origin.body.witness.reindex (input.bodyParameter argument)
  ⟨earlier.context, earlier.code, earlier.predicate, earlier.over.trans aligned⟩

private theorem predicate_same_value {A B : Context.{u}} {code : Map B russellUniverse.{u}}
    (witness : CodeWitness code) (parameter : Map A B) (old next : Map A Russell.decoded.{u}.total)
    (same : old = next)
    (fitsOld : old.thenMap Russell.decoded.projection = parameter.thenMap code)
    (fitsNext : next.thenMap Russell.decoded.projection = parameter.thenMap code) :
    witness.apply parameter old fitsOld = witness.apply parameter next fitsNext := by
  cases same
  rfl

variable {nativeCode : Map current.total russellUniverse.{u}} (member : MemberAt nativeCode)
  (aligned : input.resultName argument = over.thenMap nativeCode)

abbrev Selection.resultDomain :=
  Reading.coreDomain (Term.named nativeCode) (resultWitness input argument nativeCode aligned) member

/-- The transported display is determined by the original body
witness and the actual native cut at the same original argument. -/
theorem Selection.result_predicate (read : input.bodyValue argument =
      (input.resultDomain argument member aligned).universal) :
    applicationCode origin.over origin.domain origin.body.code origin.body.witness
        (retainedFunction origin.over origin.domain origin.body.code origin.body.witness input.value input.displayed) argument =
      (input.resultDomain argument member aligned).codeAt := by
  have nativeOver := (input.resultDomain argument member aligned).universal_over.trans aligned.symm
  refine (retained_application_code origin.over origin.domain origin.body.code origin.body.witness
    input.value input.displayed argument).trans ?_
  exact (predicate_same_value origin.body.witness (input.bodyParameter argument) _ _ read _ nativeOver).trans
    (Map.equal_of_apply_eq fun _ => rfl)

private def resultSection
    (agree : input.bodyValue argument = (input.resultDomain argument member aligned).universal) :
    MemberAt (input.resultDomain argument member aligned).codeAt :=
  let displayed := applyRetained origin.over origin.domain origin.body.code origin.body.witness
    input.value input.displayed argument
  input.result_predicate argument member aligned agree ▸ displayed

def Selection.result {token : Nat}
    (accepted : RawTerm.elaborate host current (.infinitaryApply source token) =
      some (.core (.member nativeCode member)))
    (agree : input.bodyValue argument = (input.resultDomain argument member aligned).universal) :
    Reading host over (.infinitaryApply source token) :=
  let sectionAt := resultSection input argument member aligned agree
  Reading.ofCoreSection (Term.named nativeCode) (resultWitness input argument nativeCode aligned)
    member accepted sectionAt.term.name (Map.equal_of_apply_eq sectionAt.atParameter)

theorem Selection.result_parameter {token : Nat}
    (accepted : RawTerm.elaborate host current (.infinitaryApply source token) =
      some (.core (.member nativeCode member)))
    (agree : input.bodyValue argument = (input.resultDomain argument member aligned).universal) :
    (input.result argument member aligned accepted agree).parameter = Map.identityMap E :=
  Map.equal_of_apply_eq (resultSection input argument member aligned agree).atParameter

theorem Selection.result_code {token : Nat}
    (accepted : RawTerm.elaborate host current (.infinitaryApply source token) =
      some (.core (.member nativeCode member)))
    (agree : input.bodyValue argument = (input.resultDomain argument member aligned).universal) :
    (input.result argument member aligned accepted agree).displayedCode =
      applicationCode origin.over origin.domain origin.body.code origin.body.witness
        (retainedFunction origin.over origin.domain origin.body.code origin.body.witness input.value input.displayed) argument := by
  exact (congrArg (fun map => map.thenMap (input.resultDomain argument member aligned).codeAt)
    (input.result_parameter argument member aligned accepted agree)).trans
    (input.result_predicate argument member aligned agree).symm

end Result

def originalArgument (token : Nat) : Option (Argument origin.domain) := by
  classical
  exact match host.external.term origin.scope.base token with
  | none => none
  | some ⟨domain, selected⟩ => if same : domain = origin.domain then some (same ▸ selected) else none

theorem originalArgument_reads {token : Nat} (argument : Argument origin.domain)
    (found : host.external.term origin.scope.base token = some ⟨origin.domain, argument⟩) :
    originalArgument origin token = some argument := by
  unfold originalArgument
  rw [found]
  exact dite_eq_left rfl

variable {origin}

/-- Read the actual native cut, then check that its code and its value
are those of the argument and body selected in the original product. -/
def Selection.readApplication (input : Selection origin over source) (token : Nat) :
    Option (Reading host over (.infinitaryApply source token)) := by
  classical
  exact match originalArgument origin token with
  | none => none
  | some argument =>
    match accepted : RawTerm.elaborate host current (.infinitaryApply source token) with
    | some (.core (.member native member)) =>
      if aligned : input.resultName argument = over.thenMap native then
        if agrees : input.bodyValue argument = (input.resultDomain argument member aligned).universal then
          some (input.result argument member aligned accepted agrees)
        else none
      else none
    | _ => none

theorem Selection.readApplication_replays (input : Selection origin over source) {token : Nat}
    (argument : Argument origin.domain)
    (argumentRead : host.external.term origin.scope.base token = some ⟨origin.domain, argument⟩)
    {native : Map current.total russellUniverse.{u}} (member : MemberAt native)
    (accepted : RawTerm.elaborate host current (.infinitaryApply source token) = some (.core (.member native member)))
    (aligned : input.resultName argument = over.thenMap native)
    (agrees : input.bodyValue argument = (input.resultDomain argument member aligned).universal) :
    input.readApplication token = some (input.result argument member aligned accepted agrees) := by
  unfold Selection.readApplication
  rw [originalArgument_reads origin argument argumentRead]
  dsimp only
  split
  · rename_i code value h
    have selected := SignatureSurface.Synthesized.member.inj
      (SignatureLexicalTypeClosure.Value.core.inj (Option.some.inj (h.symm.trans accepted)))
    rcases selected with ⟨rfl, same⟩
    cases same
    rw [dite_eq_left aligned, dite_eq_left agrees]
  · rename_i notAccepted
    exact (notAccepted _ _ accepted).elim

section BoundInput

variable (input : Input origin over source) (argument : Argument origin.domain)

abbrev Input.contextMap : Map E origin.context :=
  (input.displayed.thenMap (Domain.ofValue input.value origin.code.witness).family.projection).thenMap input.value.prior

theorem Input.context_commutes :
    input.contextMap.thenMap origin.over = over.thenMap input.change := by
  have sourceFits := congrArg (input.displayed.thenMap (Domain.ofValue input.value origin.code.witness).family.projection).thenMap
    input.value.agrees
  have nativeFits : input.term.name.thenMap (Russell.decodeFibrant origin.code.code.name).family.projection =
      input.change := Map.equal_of_apply_eq fun entry => input.atChange entry
  exact sourceFits.symm.trans
    ((congrArg (fun map => map.thenMap (Russell.decodeFibrant origin.code.code.name).family.projection) input.reads).trans
      (congrArg over.thenMap nativeFits))

theorem Input.function_reads :
    (retainedFunction origin.over origin.domain origin.body.code origin.body.witness input.value input.displayed).thenMap
        (SignatureLexical.decodedMap origin.over origin.code.code.name).value =
      (over.thenMap input.reading.ordinaryMember.term.name).thenMap
        (SignatureLexical.decodedMap input.change origin.code.code.name).value :=
  (retainedFunction_value origin.over origin.domain origin.body.code origin.body.witness input.value input.displayed).trans
    (input.reads.trans (congrArg over.thenMap input.reading.ordinary_reads).symm)

abbrev Input.bodyParameter := input.selection.bodyParameter argument

theorem Input.argument_reads :
    (input.bodyParameter argument).thenMap (retain origin.scope origin.domain origin.over).value =
      (over.thenMap input.change).thenMap (sourceArgument origin.scope origin.domain argument).term.name :=
  (congrArg input.contextMap.thenMap (local_argument origin.scope origin.domain origin.over argument)).trans
    (congrArg (fun map => map.thenMap (sourceArgument origin.scope origin.domain argument).term.name) input.context_commutes)

abbrev Input.bodyValue := input.selection.bodyValue argument

abbrev Input.resultName := input.selection.resultName argument

variable {nativeCode : Map current.total russellUniverse.{u}} (member : MemberAt nativeCode)
  (aligned : input.resultName argument = over.thenMap nativeCode)

abbrev Input.resultDomain := input.selection.resultDomain argument member aligned

abbrev Input.result_predicate (read : input.bodyValue argument =
    (input.resultDomain argument member aligned).universal) :=
  input.selection.result_predicate argument member aligned read

abbrev Input.result {token : Nat}
    (accepted : RawTerm.elaborate host current (.infinitaryApply source token) =
      some (.core (.member nativeCode member)))
    (agree : input.bodyValue argument = (input.resultDomain argument member aligned).universal) :=
  input.selection.result argument member aligned accepted agree

abbrev Input.result_code {token : Nat}
    (accepted : RawTerm.elaborate host current (.infinitaryApply source token) =
      some (.core (.member nativeCode member)))
    (agree : input.bodyValue argument = (input.resultDomain argument member aligned).universal) :=
  input.selection.result_code argument member aligned accepted agree

end BoundInput

abbrev Input.readApplication (input : Input origin over source) (token : Nat) :=
  input.selection.readApplication token

theorem Input.readApplication_replays (input : Input origin over source) {token : Nat}
    (argument : Argument origin.domain)
    (argumentRead : host.external.term origin.scope.base token = some ⟨origin.domain, argument⟩)
    {native : Map current.total russellUniverse.{u}} (member : MemberAt native)
    (accepted : RawTerm.elaborate host current (.infinitaryApply source token) = some (.core (.member native member)))
    (aligned : input.resultName argument = over.thenMap native)
    (agrees : input.bodyValue argument = (input.resultDomain argument member aligned).universal) :
    input.readApplication token = some (input.result argument member aligned accepted agrees) :=
  input.selection.readApplication_replays argument argumentRead member accepted aligned agrees

def readApplication (origin : ProductOrigin host) (selected : Reading host over source) (token : Nat) :
    Option (Reading host over (.infinitaryApply source token)) :=
  (readInput origin selected).bind fun input => input.readApplication token

theorem readApplication_replays (input : Input origin over source) {token : Nat} {result : Reading host over (.infinitaryApply source token)}
    (found : input.readApplication token = some result) :
    readApplication origin input.reading token = some result := by
  unfold readApplication
  rw [readInput_replays, Option.bind_some, found]

end Operand

end ProductOrigin
end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedInfinitaryCodes
