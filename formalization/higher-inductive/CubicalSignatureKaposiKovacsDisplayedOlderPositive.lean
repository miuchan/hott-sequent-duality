import CubicalSignatureKaposiKovacsDisplayedPositiveArgumentSuffix
import CubicalSignatureKaposiKovacsDisplayedTraceSuffix

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedOlderPositive

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term MemberAt)
open SignatureKaposiKovacsSyntax
open SignatureKaposiKovacsBinding (Fields)
open SignatureKaposiKovacsDisplayedTelescope
open SignatureKaposiKovacsDisplayedLocalCodes
open SignatureKaposiKovacsDisplayedLocalCompiler (OtherCodes CodeIdentities Step evaluatedCode compileField)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe fieldValue)
open SignatureKaposiKovacsDisplayedRules (predicatesFor predicateCodeFor)
open SignatureKaposiKovacsDisplayedUniverse (readPredicateArgument readPredicateArgument_injective)
open SignatureKaposiKovacsDisplayedExternal (liftMap)
open SignatureKaposiKovacsDisplayedPositive (PositiveData)
open SignatureKaposiKovacsDisplayedOlderApplication (carryTerm carry_term_name carry_over carries_bound)
open SignatureLargeApplication (Over decodedArgument decodedArgument_at)
open SignatureLexicalTypeClosure (TypeAt TypeForm Value)
open SignatureLargeFormations (Formed)
open SignatureKaposiKovacsDisplayedDerivedPositive
  (formation boundScope sourceProjection sourceFunction source_function_at generated baseFn ordinary domainCoordinate
    domainCode bodyPredicates bodyCodes data)

universe u

noncomputable section

variable {host : Host.{u}} {last : Scope.{u}} {E : Context.{u}} {erase : Map E last.total}

abbrev Application (f x : Nat) : RawTerm := .positiveApply (.variable f) (.variable x)

abbrev pointFormation {scope : Scope.{u}} (code : Term scope.total russellUniverse.{u}) :=
  TypeForm.decoded code

/-- Independent projections to a declared decoded point, with its
actual lexical read at the current ordinary scope. -/
structure Point (erase : Map E last.total) (slot : Nat) where
  scope : Scope.{u}
  context : Context.{u}
  prefixMap : Map context scope.total
  code : Term scope.total russellUniverse.{u}
  predicate : CodeWitness (prefixMap.thenMap code.name)
  ordinaryProjection : Map last.total (scope.bind (pointFormation code)).total
  shown : Map E (decodedField prefixMap code predicate).total
  square : shown.thenMap (fieldErase (decodedField prefixMap code predicate)) = erase.thenMap ordinaryProjection
  term : Term last.total (Russell.decodeFibrant code.name).family.total
  reads : term.name = ordinaryProjection.thenMap (Value.boundTerm (TypeAt.here (pointFormation code))).name
  over : Over (Russell.decodeFibrant code.name).family.projection
    (ordinaryProjection.thenMap (baseProjection (pointFormation code))) term
  checked : RawTerm.elaborate host last (.variable slot) =
    some (.bound ⟨scope.total, pointFormation code, ordinaryProjection.thenMap (baseProjection (pointFormation code))⟩ term over)

namespace Point

variable {slot : Nat} (point : Point (host := host) erase slot)

abbrev ordinaryCode := (point.ordinaryProjection.thenMap (baseProjection (pointFormation point.code))).thenMap point.code.name

abbrev lexical := Value.bound ⟨point.scope.total, pointFormation point.code,
  point.ordinaryProjection.thenMap (baseProjection (pointFormation point.code))⟩ point.term point.over

def ordinaryMember : MemberAt point.ordinaryCode :=
  SignatureLexical.member (point.ordinaryProjection.thenMap (baseProjection (pointFormation point.code)))
    point.code.name point.term.name point.over

abbrev previous := point.shown.thenMap (fieldPrefix (decodedField point.prefixMap point.code point.predicate))
abbrev displaySite := point.shown.thenMap (decodedField point.prefixMap point.code point.predicate).projection

abbrev fieldCode := point.predicate.apply (memberParameter point.prefixMap point.code)
  (memberValue point.prefixMap point.code) (memberValue_over point.prefixMap point.code)

abbrev universal := point.displaySite.thenMap (memberValue point.prefixMap point.code)

def displayedMember : MemberAt (point.displaySite.thenMap point.fieldCode) :=
  SignatureLexical.member point.displaySite point.fieldCode point.shown (fun _ => rfl)

theorem universal_reads :
    point.universal = (erase.thenMap point.term.name).thenMap (Russell.decoded.reindexFamilyMap point.code.name).value := by
  have native := congrArg (fun name => (erase.thenMap name).thenMap (Russell.decoded.reindexFamilyMap point.code.name).value)
    point.reads
  have raw := congrArg
    (fun name => (name.thenMap (Value.boundTerm (TypeAt.here (pointFormation point.code))).name).thenMap
      (Russell.decoded.reindexFamilyMap point.code.name).value) point.square
  exact raw.trans native.symm

def fromSuffix {scope : Scope.{u}} {P : Context.{u}} (over : Map P scope.total)
    (code : Term scope.total russellUniverse.{u}) (predicate : CodeWitness (over.thenMap code.name))
    {rest : RawSignature} (tail : Fields host (scope.bind (pointFormation code)) rest)
    (suffix : DisplayedFields tail (fieldErase (decodedField over code predicate))) :
    Point (host := host) suffix.total.erase rest.length := by
  let term := carryTerm tail (Value.boundTerm (TypeAt.here (pointFormation code)))
  have ordinary : Over (Russell.decodeFibrant code.name).family.projection
      ((basePrefix tail).thenMap (baseProjection (pointFormation code))) term :=
    carry_over tail (Value.boundTerm_over (TypeAt.here (pointFormation code)))
  have check := carries_bound tail (pointFormation code) (baseProjection (pointFormation code))
    (Value.boundTerm (TypeAt.here (pointFormation code))) (Value.boundTerm_over (TypeAt.here (pointFormation code)))
    (index := 0) rfl
  rw [Nat.zero_add] at check
  exact ⟨scope, P, over, code, predicate, basePrefix tail, suffix.total.previous, suffix.prefix_commutes,
    term, carry_term_name tail _, ordinary, check⟩

end Point


/-- The shared origin and actual predicate at the current displayed
scope. This forgets the separate typing proof for each original code. -/
structure PredicateAt (E : Context.{u}) where
  context : Context.{u}
  code : Map context russellUniverse.{u}
  name : Map E (predicatesFor code).family.total

def PredicateAt.ofWitness {X : Context.{u}} {actual : Map X russellUniverse.{u}}
    (witness : CodeWitness actual) (read : Map E X) : PredicateAt E :=
  ⟨witness.context, witness.code, read.thenMap witness.predicate⟩

private theorem predicate_agreement {A B : Context.{u}} {first : Map A russellUniverse.{u}} {next : Map B russellUniverse.{u}}
    (old : CodeWitness first) (new : CodeWitness next)
    (atOld : Map E A) (atNew : Map E B)
    (memberOld memberNew : Map E Russell.decoded.{u}.total)
    (samePredicate : PredicateAt.ofWitness old atOld = PredicateAt.ofWitness new atNew)
    (sameMember : memberOld = memberNew)
    (fitsOld : memberOld.thenMap Russell.decoded.projection = atOld.thenMap first)
    (fitsNew : memberNew.thenMap Russell.decoded.projection = atNew.thenMap next) :
    old.apply atOld memberOld fitsOld = new.apply atNew memberNew fitsNew := by
  have origin : old.context = new.context := congrArg PredicateAt.context samePredicate
  have code : HEq old.code new.code := by
    exact PredicateAt.mk.inj samePredicate |>.2.1
  have chosen : HEq (atOld.thenMap old.predicate) (atNew.thenMap new.predicate) := by
    exact PredicateAt.mk.inj samePredicate |>.2.2
  rcases old with ⟨oldContext, oldCode, oldPredicate, oldFits⟩
  rcases new with ⟨newContext, newCode, newPredicate, newFits⟩
  cases origin
  cases code
  let old : CodeWitness first := ⟨oldContext, oldCode, oldPredicate, oldFits⟩
  let new : CodeWitness next := ⟨oldContext, oldCode, newPredicate, newFits⟩
  apply Map.equal_of_apply_eq
  intro d point
  apply congrArg (predicateCodeFor oldCode).apply
  apply readPredicateArgument_injective oldCode
  · exact congrArg (fun name => name.apply point) (eq_of_heq chosen)
  · exact (congrArg (fun name => name.apply point) (old.argument_reads atOld memberOld fitsOld)).trans
      ((congrArg (fun name => name.apply point) sameMember).trans
        (congrArg (fun name => name.apply point) (new.argument_reads atNew memberNew fitsNew)).symm)

section Application

variable {scope : Scope.{u}} {P : Context.{u}} (over : Map P scope.total)
  (code : Term scope.total russellUniverse.{u}) (witness : CodeWitness (over.thenMap code.name))
  {rest : RawSignature} (tail : Fields host (boundScope code) rest)
  (suffix : DisplayedFields tail (fieldErase (generated over code witness)))
  {slot : Nat} (point : Point (host := host) suffix.total.erase slot)

abbrev baseChange := (basePrefix tail).thenMap (sourceProjection code)

def function : Term tail.finish.total (formation code).formed.total :=
  carryTerm tail (sourceFunction code)

theorem function_over : Over (formation code).formed.projection (baseChange code tail) (function code tail) :=
  carry_over tail (source_function_at code)

theorem function_checked :
    RawTerm.elaborate host tail.finish (.variable rest.length) = some
      (.bound ⟨scope.total, formation code, baseChange code tail⟩ (function code tail) (function_over code tail)) := by
  have found := carries_bound tail (formation code) (sourceProjection code) (sourceFunction code)
    (source_function_at code) (index := 0) rfl
  rw [Nat.zero_add] at found
  exact found

variable (conversion : host.identity.converts point.ordinaryCode ((baseChange code tail).thenMap code.name))

def checkedArgument : MemberAt ((baseChange code tail).thenMap code.name) :=
  (host.identity.sound conversion) ▸ point.ordinaryMember

theorem argument_converts :
    host.identity.member point.ordinaryMember = some (checkedArgument over code witness tail suffix point conversion) :=
  (host.identity.member_eq_some _ _).mpr ⟨conversion, rfl⟩

abbrev sourceArg := decodedArgument (baseChange code tail) code (checkedArgument over code witness tail suffix point conversion)

theorem sourceArg_over : Over (Russell.decodeFibrant code.name).family.projection (baseChange code tail)
    (sourceArg over code witness tail suffix point conversion) :=
  decodedArgument_at (baseChange code tail) code (checkedArgument over code witness tail suffix point conversion)

def cut :=
  SignatureLargeApplication.apply (baseChange code tail) (TypeForm.universeType (Γ := (scope.decoded code).total)).formed
    (function code tail) (function_over code tail) (sourceArg over code witness tail suffix point conversion)
    (sourceArg_over over code witness tail suffix point conversion)

private def universeCode {X : Context.{u}} : Map (TypeForm.universeType (Γ := X)).formed.total russellUniverse.{u} :=
  ⟨fun point => point.2, fun _ _ => rfl⟩

def sourceCode := (cut over code witness tail suffix point conversion).follow universeCode

theorem source_checks :
    RawTerm.code host tail.finish (Application rest.length slot) =
      some (sourceCode over code witness tail suffix point conversion) := by
  let actual := Value.applyAt (baseChange code tail) .universeType (function code tail) (function_over code tail)
    (sourceArg over code witness tail suffix point conversion) (sourceArg_over over code witness tail suffix point conversion)
  have app : RawTerm.elaborate host tail.finish (Application rest.length slot) = some actual := by
    rw [Application, RawTerm.elaborate, function_checked, point.checked]
    exact (Value.positiveApply_product_iff host.identity (baseChange code tail) code .universeType
      (function code tail) (function_over code tail) point.lexical actual).mpr
      ⟨point.ordinaryCode, point.ordinaryMember, checkedArgument over code witness tail suffix point conversion,
        rfl, argument_converts over code witness tail suffix point conversion, rfl⟩
  change (RawTerm.elaborate host tail.finish (Application rest.length slot)).bind Host.asCode = _
  rw [app]
  rfl

abbrev functionParameter := suffix.total.previous.thenMap (generated over code witness).projection
abbrev functionPrefix := suffix.total.previous.thenMap (fieldPrefix (generated over code witness))

theorem prefix_square :
    (functionPrefix over code witness tail suffix).thenMap over =
      suffix.total.erase.thenMap (baseChange code tail) :=
  (congrArg suffix.total.previous.thenMap (field_commutes (generated over code witness))).trans
    (congrArg (fun map => map.thenMap (sourceProjection code)) suffix.prefix_commutes)

private theorem fits {d : Nat} (pointNow : suffix.total.context.At d) :
    (Russell.decodeFibrant code.name).family.projection.apply
      ((sourceArg over code witness tail suffix point conversion).name.apply (suffix.total.erase.apply pointNow)) =
      (PositiveData.parameter (baseFn over code)).apply ((functionParameter over code witness tail suffix).apply pointNow) :=
  (sourceArg_over over code witness tail suffix point conversion (suffix.total.erase.apply pointNow)).trans
    ((congrArg (fun map => map.apply pointNow) (prefix_square over code witness tail suffix)).symm.trans
      (congrArg (fun map => map.apply ((functionParameter over code witness tail suffix).apply pointNow))
        (fieldValue (formation code) over).agrees).symm)

def argumentAtField : Map suffix.total.context (ordinary over code).total :=
  let lift := (Russell.decodeFibrant code.name).family.reindexLift (PositiveData.parameter (baseFn over code))
  liftMap lift (functionParameter over code witness tail suffix)
    (suffix.total.erase.thenMap (sourceArg over code witness tail suffix point conversion).name)
    (fits over code witness tail suffix point conversion)

theorem argument_at_field :
    (argumentAtField over code witness tail suffix point conversion).thenMap (domainCoordinate over code).value =
      suffix.total.erase.thenMap (sourceArg over code witness tail suffix point conversion).name := by
  apply Map.equal_of_apply_eq
  intro d pointNow
  exact ((Russell.decodeFibrant code.name).family.reindexLift (PositiveData.parameter (baseFn over code))).lift_value
    ((functionParameter over code witness tail suffix).apply pointNow)
    ((sourceArg over code witness tail suffix point conversion).name.apply (suffix.total.erase.apply pointNow))
    (fits over code witness tail suffix point conversion pointNow)

private theorem function_at_field :
    (functionParameter over code witness tail suffix).thenMap (baseFn over code).name =
      suffix.total.erase.thenMap (function code tail).name :=
  (congrArg (fun map => map.thenMap (sourceFunction code).name) suffix.prefix_commutes).trans
    (congrArg suffix.total.erase.thenMap (carry_term_name tail (sourceFunction code)).symm)

private theorem decodedMap_universal {Γ Δ : Context.{u}} (change : Map Δ Γ) (code : Map Γ russellUniverse.{u}) :
    (SignatureLexical.decodedMap change code).value.thenMap (Russell.decoded.reindexFamilyMap code).value =
      (Russell.decoded.reindexFamilyMap (change.thenMap code)).value := by
  apply Map.equal_of_apply_eq
  intro d member
  have agree : (Russell.decodeFibrant code).family.reindex change =
      (Russell.decodeFibrant (change.thenMap code)).family :=
    congrArg Fibrant.family ((⟨Russell.decoded, Russell.decodedKan⟩ : Fibrant.{u+1,u} russellUniverse.{u}).reindex_compose code change)
  exact Sigma.ext (congrArg code.apply ((SignatureLexical.decodedMap change code).over member))
    ((Russell.decodeFibrant code).family.realizedMap_value change agree member)

private theorem castMember_universal {Γ : Context.{u}} {first next : Map Γ russellUniverse.{u}}
    (same : first = next) (member : MemberAt first) :
    (show MemberAt next from same ▸ member).term.name.thenMap (Russell.decoded.reindexFamilyMap next).value =
      member.term.name.thenMap (Russell.decoded.reindexFamilyMap first).value := by
  cases same
  rfl

private theorem argument_universal :
    let actual := (argumentAtField over code witness tail suffix point conversion).thenMap (domainCoordinate over code).value
    actual.thenMap (Russell.decoded.reindexFamilyMap code.name).value = point.universal := by
  dsimp only
  have fnRead := congrArg (fun name => name.thenMap (Russell.decoded.reindexFamilyMap code.name).value)
    (argument_at_field over code witness tail suffix point conversion)
  refine fnRead.trans (Eq.trans ?_ (point.universal_reads).symm)
  change suffix.total.erase.thenMap ((sourceArg over code witness tail suffix point conversion).name.thenMap
    (Russell.decoded.reindexFamilyMap code.name).value) =
    suffix.total.erase.thenMap (point.term.name.thenMap (Russell.decoded.reindexFamilyMap point.code.name).value)
  apply congrArg suffix.total.erase.thenMap
  let a := checkedArgument over code witness tail suffix point conversion
  let c := point.ordinaryProjection.thenMap (baseProjection (pointFormation point.code))
  have earlier : point.ordinaryMember.term.name.thenMap (SignatureLexical.decodedMap c point.code.name).value =
      point.term.name :=
    Map.equal_of_apply_eq fun q => SignatureLexical.member_reads c point.code.name point.term.name point.over q
  exact (congrArg a.term.name.thenMap (decodedMap_universal (baseChange code tail) code.name)).trans
    ((castMember_universal (host.identity.sound conversion) point.ordinaryMember).trans
      ((congrArg point.ordinaryMember.term.name.thenMap (decodedMap_universal c point.code.name)).symm.trans
        (congrArg (fun name => name.thenMap (Russell.decoded.reindexFamilyMap point.code.name).value) earlier)))

variable (matching : PredicateAt.ofWitness witness (functionPrefix over code witness tail suffix) =
  PredicateAt.ofWitness point.predicate point.previous)

abbrev argumentCode :=
  (argumentAtField over code witness tail suffix point conversion).thenMap (domainCode over code witness)

/-- A common earlier universe predicate and the actual retained point
determine precisely the expected displayed argument code. -/
theorem displayed_argument_code (matching : PredicateAt.ofWitness witness (functionPrefix over code witness tail suffix) =
    PredicateAt.ofWitness point.predicate point.previous) :
    argumentCode over code witness tail suffix point conversion = point.displaySite.thenMap point.fieldCode := by
  let arg := argumentAtField over code witness tail suffix point conversion
  let member := (domainCoordinate over code).value.thenMap (Russell.decoded.reindexFamilyMap code.name).value
  have memberFits : member.thenMap Russell.decoded.projection =
      (domainCoordinate over code).prior.thenMap (over.thenMap code.name) :=
    congrArg (fun map => map.thenMap code.name) (domainCoordinate over code).agrees
  let earlier := memberValue point.prefixMap point.code
  have first := (witness.apply_substitute arg (domainCoordinate over code).prior member memberFits).symm
  have last := point.predicate.apply_substitute point.displaySite (memberParameter point.prefixMap point.code) earlier
    (memberValue_over point.prefixMap point.code)
  exact first.trans ((predicate_agreement witness point.predicate
    (functionPrefix over code witness tail suffix) point.previous (arg.thenMap member) point.universal
    matching (argument_universal over code witness tail suffix point conversion) _ _).trans last)

def displayedMember : MemberAt (argumentCode over code witness tail suffix point conversion) :=
  (displayed_argument_code over code witness tail suffix point conversion matching).symm ▸ point.displayedMember

def displayedArgument : (data over code witness).DomainSection (functionParameter over code witness tail suffix) := by
  let ordinary := argumentAtField over code witness tail suffix point conversion
  let selected := displayedMember over code witness tail suffix point conversion matching
  let lift := SignatureLexical.decodedMap ordinary (domainCode over code witness)
  exact ⟨ordinary, rfl, selected.term.name.thenMap lift.value,
    Map.equal_of_apply_eq fun q => (lift.over (selected.term.name.apply q)).trans
      (congrArg ordinary.apply (selected.atParameter q))⟩

def displayedFunction : (data over code witness).FunctionSection (functionParameter over code witness tail suffix) :=
  ⟨suffix.total.previous, rfl⟩

def applied : Map suffix.total.context (bodyPredicates over code witness).family.total :=
  ((data over code witness).apply (displayedFunction over code witness tail suffix)
    (displayedArgument over code witness tail suffix point conversion matching)).thenMap
    (((bodyPredicates over code witness).family.reindexFamilyMap (data over code witness).resultAtArgument).value)

theorem application_value :
    (argumentAtField over code witness tail suffix point conversion).thenMap
      (PositiveData.underlyingApplication (baseFn over code)).name =
    suffix.total.erase.thenMap (cut over code witness tail suffix point conversion).name := by
  apply Map.equal_of_apply_eq
  intro d q
  have rd := congrArg (fun name => name.apply q) (argument_at_field over code witness tail suffix point conversion)
  have fn := congrArg (fun name => name.apply q) (function_at_field over code witness tail suffix)
  let input := suffix.total.erase.apply q
  have fit := (sourceArg_over over code witness tail suffix point conversion input).trans (function_over code tail input).symm
  have shownFit : (Russell.decodeFibrant code.name).family.projection.apply
      ((domainCoordinate over code).value.apply ((argumentAtField over code witness tail suffix point conversion).apply q)) =
      ((baseFn over code).name.apply ((functionParameter over code witness tail suffix).apply q)).1 :=
    ((congrArg (Russell.decodeFibrant code.name).family.projection.apply rd).trans fit).trans
      (congrArg (fun value => value.1) fn).symm
  exact DependentProduct.evaluate_eq fn rd shownFit fit

theorem applied_code_at :
    (applied over code witness tail suffix point conversion matching).thenMap
      ((bodyPredicates over code witness).family.projection.thenMap (bodyCodes over code witness)) =
    suffix.total.erase.thenMap (sourceCode over code witness tail suffix point conversion).name :=
  congrArg (fun name => name.thenMap universeCode)
    (((data over code witness).application_reads (displayedFunction over code witness tail suffix)
      (displayedArgument over code witness tail suffix point conversion matching)).trans
      (application_value over code witness tail suffix point conversion))

/-- Form the checked code by applying the actual older function to the
actual older point, in the current native and displayed scope. -/
def checkedCode : CheckedCode host suffix.total.erase (Application rest.length slot) :=
  ⟨sourceCode over code witness tail suffix point conversion, source_checks over code witness tail suffix point conversion,
    ⟨_, bodyCodes over code witness, applied over code witness tail suffix point conversion matching,
      applied_code_at over code witness tail suffix point conversion matching⟩⟩

/-- Decide conversion using the source host and compare only the
retained universe predicate. The instantiated displayed argument is
then recovered from the point declaration by the theorem above. -/
def run : Option (CheckedCode host suffix.total.erase (Application rest.length slot)) := by
  let left := point.ordinaryCode
  let right := (baseChange code tail).thenMap code.name
  haveI : Decidable (host.identity.converts left right) := host.identity.decide left right
  classical
  exact if converted : host.identity.converts left right then
    if same : PredicateAt.ofWitness witness (functionPrefix over code witness tail suffix) =
        PredicateAt.ofWitness point.predicate point.previous then
      some (checkedCode over code witness tail suffix point converted same)
    else none
  else none

theorem run_replays :
    run over code witness tail suffix point =
      some (checkedCode over code witness tail suffix point conversion matching) := by
  unfold run
  dsimp only
  rw [dite_eq_left conversion, dite_eq_left matching]

theorem run_iff :
    (run over code witness tail suffix point).isSome ↔
      host.identity.converts point.ordinaryCode ((baseChange code tail).thenMap code.name) ∧
      PredicateAt.ofWitness witness (functionPrefix over code witness tail suffix) =
        PredicateAt.ofWitness point.predicate point.previous := by
  constructor
  · intro accepted
    unfold run at accepted
    dsimp only at accepted
    split at accepted
    · rename_i converted
      split at accepted
      · rename_i same
        exact ⟨converted, same⟩
      · cases accepted
    · cases accepted
  · rintro ⟨converted, same⟩
    rw [run_replays over code witness tail suffix point converted same]
    rfl

end Application

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedOlderPositive
