import CubicalSignatureKaposiKovacsDisplayedRecursiveArgumentRuntime
import CubicalSignatureKaposiKovacsDisplayedRecursiveIdentity
import CubicalSignatureKaposiKovacsDisplayedCompoundJ
import CubicalSignatureKaposiKovacsDisplayedBetaReadingDerived

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedCompoundJHistory

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureLexicalTypeClosure (TypeForm Value)
open SignatureKaposiKovacsSyntax (Scope Host RawType RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode CodeWitness)
open SignatureKaposiKovacsDisplayedProductRecursion (ValueOver)
open SignatureKaposiKovacsDisplayedMixedSpine (Shape Plan Cursor)
open SignatureKaposiKovacsDisplayedRecursiveArgument (CodeStage predicate_agreement tryLiftAtCompatible)
open SignatureKaposiKovacsDisplayedOlderPositive (PredicateAt)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open SignatureKaposiKovacsDisplayedPositive (ContextualData PositiveData)
open SignatureKaposiKovacsDisplayedSmallIdentity (LiftedMember relativeAmbient readRelativeMember readRelativeMember_parameter)
open SignatureKaposiKovacsDisplayedDerivedJ (relativePointed pointPredicate)
open SignatureKaposiKovacsDisplayedCompoundJ (Head DisplayedHead nativeArgument nativeArgument_member nativeArgument_over)
open SignatureKaposiKovacsDisplayedVaryingJ (universalPredicates promote)
open SignatureKaposiKovacsDisplayedRules (predicatesFor)
open SignatureKaposiKovacsDisplayedExternal (liftMap)
open SignatureLargeFormations (Formed)
open SignatureLargeApplication (Over)

universe u

noncomputable section

abbrev functionType {scope : Scope.{u}} (code : Term scope.total russellUniverse.{u}) :=
  TypeForm.inductiveProduct code .universeType

section Data

variable {scope : Scope.{u}} {P Q : Context.{u}} {over : Map P scope.total}
  {code : Term scope.total russellUniverse.{u}} (value : ValueOver (functionType code) over Q)
  (witness : CodeWitness (over.thenMap code.name))

abbrev data : ContextualData (Term.named value.value) :=
  ⟨Shape.positiveFamily value witness, .large (predicatesFor (Shape.codeAt (Shape.positiveNext value witness)))⟩

end Data

variable {scope : Scope.{u}} {host : Host.{u}} {P : Context.{u}} {over : Map P scope.total}
  {domainSource pointSource : RawTerm} (domain : CheckedCode host over domainSource) {slot : Nat}

/-- A source head is accompanied by the actual predicate and
displayed member inherited from its accepted positive declaration. -/
structure Selected where
  origin : Scope.{u}
  code : Term origin.total russellUniverse.{u}
  change : Map scope.total origin.total
  term : Term scope.total (functionType code).formed.total
  projects : Over (functionType code).formed.projection change term
  checked : RawTerm.elaborate host scope (.variable slot) =
    some (.bound ⟨origin.total, functionType code, change⟩ term projects)
  compares : change.thenMap code.name = domain.code.name
  previousContext : Context.{u}
  fieldContext : Context.{u}
  previousOver : Map previousContext origin.total
  value : ValueOver (functionType code) previousOver fieldContext
  witness : CodeWitness (previousOver.thenMap code.name)
  displayed : Map P (data value witness).displayed.family.total
  reads : displayed.thenMap ((data value witness).displayed.family.projection.thenMap value.value) =
    over.thenMap term.name

namespace Selected

variable {domain} (chosen : Selected (slot := slot) domain)

def head : Head domain slot :=
  ⟨chosen.origin.total, chosen.code, chosen.change, chosen.term, chosen.projects, chosen.checked, chosen.compares⟩

abbrev data := SignatureKaposiKovacsDisplayedCompoundJHistory.data chosen.value chosen.witness
abbrev earlier := chosen.displayed.thenMap chosen.data.displayed.family.projection
abbrev retained := PredicateAt.ofWitness chosen.witness (chosen.earlier.thenMap chosen.value.prior)

def function : chosen.data.FunctionSection chosen.earlier := ⟨chosen.displayed, rfl⟩

variable (point : LiftedMember over domain.code domain.witness host pointSource)

abbrev relativeType := (relativePointed domain point).total
abbrev relativeProjection := (relativePointed domain point).over

private theorem argument_fits {d : Nat} (entry : (relativeType point).At d) :
    (Russell.decodeFibrant chosen.code.name).family.projection.apply ((nativeArgument domain point chosen.head).apply entry) =
      (PositiveData.parameter (Term.named chosen.value.value)).apply
        (chosen.earlier.apply ((relativeProjection point).apply entry)) := by
  have native := congrArg (fun name => name.apply entry) (nativeArgument_over domain point chosen.head)
  have actual := chosen.projects (over.apply ((relativeProjection point).apply entry))
  have retained := congrArg (fun name => (functionType chosen.code).formed.projection.apply
      (name.apply ((relativeProjection point).apply entry))) chosen.reads
  exact native.trans (actual.symm.trans retained.symm)

def site : Map (relativeType point) (PositiveData.ordinary (Term.named chosen.value.value)).family.total :=
  liftMap ((Russell.decodeFibrant chosen.code.name).family.reindexLift
    (PositiveData.parameter (Term.named chosen.value.value)))
    ((relativeProjection point).thenMap chosen.earlier) (nativeArgument domain point chosen.head)
    (chosen.argument_fits point)

theorem site_reads :
    (chosen.site point).thenMap (PositiveData.ordinaryValue (Term.named chosen.value.value)) =
      nativeArgument domain point chosen.head :=
  Map.equal_of_apply_eq fun entry =>
    ((Russell.decodeFibrant chosen.code.name).family.reindexLift
      (PositiveData.parameter (Term.named chosen.value.value))).lift_value
      (chosen.earlier.apply ((relativeProjection point).apply entry))
      ((nativeArgument domain point chosen.head).apply entry) (chosen.argument_fits point entry)

private def pullPredicate {A B : Context.{u}} (map : Map A B) (chosen : PredicateAt B) : PredicateAt A :=
  ⟨chosen.context, chosen.code, map.thenMap chosen.name⟩

private theorem argument_code (agreement : chosen.retained = PredicateAt.ofWitness domain.witness (Map.identityMap P)) :
    (chosen.site point).thenMap (Shape.positiveCode chosen.value chosen.witness) =
      domain.witness.apply (relativeProjection point) (readRelativeMember over domain.code)
        (readRelativeMember_parameter over domain.code) := by
  let generic := Shape.positiveArgument chosen.value
  let original := Shape.positiveMember chosen.value
  have member :
      (chosen.site point).thenMap original = readRelativeMember over domain.code :=
    (congrArg (fun name => name.thenMap (Russell.decoded.reindexFamilyMap chosen.code.name).value)
      (chosen.site_reads point)).trans (nativeArgument_member domain point chosen.head)
  have same : PredicateAt.ofWitness chosen.witness ((chosen.site point).thenMap generic.prior) =
      PredicateAt.ofWitness domain.witness (relativeProjection point) :=
    congrArg (pullPredicate (relativeProjection point)) agreement
  exact (chosen.witness.apply_substitute (chosen.site point) generic.prior original
      (Shape.positive_member_at chosen.value)).symm.trans
    (predicate_agreement chosen.witness domain.witness ((chosen.site point).thenMap generic.prior)
      (relativeProjection point) ((chosen.site point).thenMap original) (readRelativeMember over domain.code)
      same member (congrArg (chosen.site point).thenMap (Shape.positive_member_at chosen.value))
      (readRelativeMember_parameter over domain.code))

private def relabel {X : Context.{u}} {left right : Map X russellUniverse.{u}} (same : left = right) :
    Map (Russell.decodeFibrant left).family.total (Russell.decodeFibrant right).family.total :=
  same ▸ Map.identityMap _

private theorem relabel_at {X : Context.{u}} {left right : Map X russellUniverse.{u}} (same : left = right) :
    (relabel same).thenMap (Russell.decodeFibrant right).family.projection = (Russell.decodeFibrant left).family.projection := by
  cases same
  rfl

variable (agreement : chosen.retained = PredicateAt.ofWitness domain.witness (Map.identityMap P))

def argument : chosen.data.DomainSection
    (((pointPredicate domain).family.projection.thenMap (relativeProjection point)).thenMap chosen.earlier) := by
  let actual := SignatureLexical.decodedMap (chosen.site point) (Shape.positiveCode chosen.value chosen.witness)
  let compare := relabel (chosen.argument_code point agreement).symm
  let map := compare.thenMap actual.value
  have aligns : map.thenMap (Shape.positiveFamily chosen.value chosen.witness).projection =
      (pointPredicate domain).family.projection.thenMap (chosen.site point) := by
    have pull : actual.value.thenMap (Shape.positiveFamily chosen.value chosen.witness).projection =
        ((Russell.decodeFibrant ((chosen.site point).thenMap (Shape.positiveCode chosen.value chosen.witness))).family.projection).thenMap
          (chosen.site point) := Map.equal_of_apply_eq fun input => actual.over input
    exact (congrArg compare.thenMap pull).trans
      (congrArg (fun name => name.thenMap (chosen.site point)) (relabel_at (chosen.argument_code point agreement).symm))
  exact ⟨(pointPredicate domain).family.projection.thenMap (chosen.site point), rfl, map, aligns⟩

private def output : Map chosen.data.evaluated.total (universalPredicates.{u}).family.total :=
  (SignatureKaposiKovacsDisplayedDecodedSpine.ContextualData.actualResult chosen.data).thenMap
    (promote (Shape.codeAt (Shape.positiveNext chosen.value chosen.witness))).value

private theorem output_reads :
    chosen.output.thenMap (universalPredicates.{u}).family.projection =
      chosen.data.ordinaryResult.thenMap (Shape.universeCode (scope := chosen.origin.decoded chosen.code)) := by
  let bodyCode := Shape.codeAt (Shape.positiveNext chosen.value chosen.witness)
  let carried := SignatureKaposiKovacsDisplayedDecodedSpine.ContextualData.actualResult chosen.data
  have projects : (promote bodyCode).value.thenMap (universalPredicates.{u}).family.projection =
      (predicatesFor bodyCode).family.projection.thenMap bodyCode :=
    Map.equal_of_apply_eq fun value => (promote bodyCode).over value
  exact (congrArg carried.thenMap projects).trans
    (congrArg (fun name => name.thenMap (Shape.universeCode (scope := chosen.origin.decoded chosen.code)))
      (SignatureKaposiKovacsDisplayedDecodedSpine.ContextualData.actual_result_reads chosen.data))

/-- Apply the retained field to every actual displayed argument,
using its independently selected domain predicate. -/
def displayedHead : DisplayedHead domain point chosen.head :=
  DisplayedHead.ofPositive domain point chosen.head (Term.named chosen.value.value) chosen.data chosen.earlier
    chosen.function (chosen.argument point agreement) chosen.reads
    (congrArg (pointPredicate domain).family.projection.thenMap (chosen.site_reads point)) chosen.output chosen.output_reads

def readDisplayed : Option (DisplayedHead domain point chosen.head) := by
  classical
  exact if matched : chosen.retained = PredicateAt.ofWitness domain.witness (Map.identityMap P)
    then some (chosen.displayedHead point matched)
    else none

theorem read_displayed_exact :
    chosen.readDisplayed point = some (chosen.displayedHead point agreement) := by
  classical
  unfold readDisplayed
  exact dite_eq_left agreement

/-- At reflexivity the same retained function supplies the actual
code expected from the native method. -/
def atPoint (shown : DisplayedHead domain point chosen.head) :
    CheckedCode host over (SignatureKaposiKovacsDisplayedCompoundJ.atPointSource slot pointSource) :=
  SignatureKaposiKovacsDisplayedCompoundJ.atPointChecked domain point chosen.head shown

/-- The method may be an earlier declaration or a computed compound
member. Its original checker read and displayed proof are verified at
the family selected by the actual positive application. -/
def readBetaAt {methodSource : RawTerm}
    (method : Reading host over methodSource)
    (reflexive : host.identity.converts
      (SignatureKaposiKovacsDisplayedCompoundJ.openedDomainCode domain point)
      (SignatureKaposiKovacsDisplayedCompoundJ.openedDomainCode domain point)) :
    Option (Reading host over (.memberBeta domainSource pointSource (SignatureKaposiKovacsDisplayedCompoundJ.motiveSource slot)
      methodSource)) :=
  match chosen.readDisplayed point with
  | none => none
  | some shown => do
    let lifted ← tryLiftAtCompatible (chosen.atPoint point shown) method
    let verified := SignatureKaposiKovacsDisplayedCompoundJ.native_at domain point chosen.head
      (chosen.atPoint point shown) lifted reflexive
    return SignatureKaposiKovacsDisplayedBetaReading.CompoundMember.reading domain point chosen.head shown lifted verified

def readBeta {methodSource : RawTerm}
    (method : Reading host over methodSource)
    (reflexive : ∀ code : Map (SignatureKaposiKovacsDisplayedCompoundJ.opened domain point).total russellUniverse.{u},
      host.identity.converts code code) :
    Option (Reading host over (.memberBeta domainSource pointSource (SignatureKaposiKovacsDisplayedCompoundJ.motiveSource slot)
      methodSource)) :=
  chosen.readBetaAt point method (reflexive (SignatureKaposiKovacsDisplayedCompoundJ.openedDomainCode domain point))

theorem read_beta_exact {methodSource : RawTerm}
    (method : Reading host over methodSource)
    (reflexive : ∀ code : Map (SignatureKaposiKovacsDisplayedCompoundJ.opened domain point).total russellUniverse.{u},
      host.identity.converts code code)
    {lifted : LiftedMember over (chosen.atPoint point (chosen.displayedHead point agreement)).code
      (chosen.atPoint point (chosen.displayedHead point agreement)).witness host methodSource}
    (methodRead : tryLiftAtCompatible (chosen.atPoint point (chosen.displayedHead point agreement)) method = some lifted) :
    chosen.readBeta point method reflexive =
      some (SignatureKaposiKovacsDisplayedBetaReading.CompoundMember.reading domain point chosen.head
        (chosen.displayedHead point agreement) lifted
        (SignatureKaposiKovacsDisplayedCompoundJ.native domain point chosen.head
          (chosen.atPoint point (chosen.displayedHead point agreement)) lifted reflexive)) := by
  simp only [readBeta, readBetaAt, Option.bind_eq_bind, chosen.read_displayed_exact point agreement,
    Option.bind_some, methodRead, Option.pure_def]
  rfl

end Selected

section Select

variable {origin : Scope.{u}} {written : RawType} {type : TypeForm origin.total}
  {O Q : Context.{u}} {previousMap : Map O origin.total}
  {shape : Shape host origin written type} {value : ValueOver type previousMap Q} {plan : Plan shape value}

def ofPositive {code : Term origin.total russellUniverse.{u}} {raw : RawTerm}
    {read : RawTerm.code host origin raw = some code}
    {value : ValueOver (functionType code) previousMap Q}
    (witness : CodeWitness (previousMap.thenMap code.name))
    (cursor : Cursor (Plan.positive (read := read) witness
        (.done (Shape.positiveNext value witness))) over (.variable slot)) (compares : cursor.change.thenMap code.name = domain.code.name) :
    Selected (slot := slot) domain :=
  ⟨origin, code, cursor.change, cursor.term, cursor.atChange, cursor.sourceRead, compares, O, Q, previousMap,
    value, witness, cursor.displayed, cursor.reads⟩

private def acceptPositive {code : Term origin.total russellUniverse.{u}} {raw : RawTerm}
    {read : RawTerm.code host origin raw = some code}
    {value : ValueOver (functionType code) previousMap Q}
    (witness : CodeWitness (previousMap.thenMap code.name))
    (cursor : Cursor (Plan.positive (read := read) witness
        (.done (Shape.positiveNext value witness))) over (.variable slot)) : Option (Selected (slot := slot) domain) := by
  classical
  exact if compares : cursor.change.thenMap code.name = domain.code.name
    then some (ofPositive domain witness cursor compares)
    else none

def select :
    ∀ {origin : Scope.{u}} {written : RawType} {type : TypeForm origin.total}
      {shape : Shape host origin written type} {O Q : Context.{u}} {previousMap : Map O origin.total}
      {value : ValueOver type previousMap Q} {plan : Plan shape value},
    Cursor plan over (.variable slot) → Option (Selected (slot := slot) domain)
  | _, _, _, _, _, _, _, _, .positive witness (.done _), cursor => acceptPositive domain witness cursor
  | _, _, _, _, _, _, _, _, _, _ => none

def fromStage (stage : CodeStage host over (.variable slot)) : Option (Selected (slot := slot) domain) :=
  select domain stage.cursor

theorem select_positive {code : Term origin.total russellUniverse.{u}} {raw : RawTerm}
    {read : RawTerm.code host origin raw = some code}
    {value : ValueOver (functionType code) previousMap Q}
    (witness : CodeWitness (previousMap.thenMap code.name))
    (cursor : Cursor (Plan.positive (read := read) witness
        (.done (Shape.positiveNext value witness))) over (.variable slot))
    (compares : cursor.change.thenMap code.name = domain.code.name) :
    select domain cursor = some (ofPositive domain witness cursor compares) := by
  classical
  change acceptPositive domain witness cursor = _
  unfold acceptPositive
  exact dite_eq_left compares

end Select
end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedCompoundJHistory
