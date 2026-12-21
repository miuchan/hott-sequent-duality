import CubicalSignatureKaposiKovacsDisplayedMemberWeakening
import CubicalSignatureKaposiKovacsDisplayedMixedSpine
import CubicalSignatureKaposiKovacsDisplayedTrackedOlder

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedPathProduct

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term MemberAt)
open SignatureKaposiKovacsSyntax (Scope Host RawTerm RawType)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode CodeWitness Locals ScopeWeakening)
open SignatureKaposiKovacsDisplayedLocalCompiler (OtherCodes Step compileField noCodeIdentities selectCode evaluatedCode)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open SignatureKaposiKovacsDisplayedMixedArgument (Domain)
open SignatureKaposiKovacsDisplayedProductRecursion (ValueOver Rules Recipe fieldValue)
open SignatureKaposiKovacsDisplayedMixedSpine (Shape Plan generated)
open SignatureKaposiKovacsDisplayedRecursiveArgument (Source Matches identityDomain tryLiftAt tryLiftAt_accepts)
open SignatureKaposiKovacsDisplayedOlderPositive (PredicateAt)
open SignatureKaposiKovacsDisplayedSmallIdentity (LiftedMember memberIdentityChecked memberInPrefix memberInPrefix_parameter)
open SignatureKaposiKovacsDisplayedCompilationTrace (Trace)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureLargeFormations (Formed)

universe u

noncomputable section

private def pullPredicate {X Y : Context.{u}} (change : Map Y X) (selected : PredicateAt X) : PredicateAt Y :=
  ⟨selected.context, selected.code, change.thenMap selected.name⟩

section Binder

variable {host : Host.{u}} {scope : Scope.{u}} {P Q : Context.{u}} {over : Map P scope.total}
  {code : Term scope.total russellUniverse.{u}}
  (argument : ValueOver (.decoded code) over Q) (witness : CodeWitness (over.thenMap code.name))

abbrev selectedDomain := Domain.ofValue argument witness
abbrev opened := (selectedDomain argument witness).family.total
abbrev prior : Map (opened argument witness) P := (selectedDomain argument witness).family.projection.thenMap argument.prior
abbrev openErase : Map (opened argument witness) (scope.decoded code).total :=
  (selectedDomain argument witness).family.projection.thenMap argument.value

theorem binder_square :
    (prior argument witness).thenMap over =
      (openErase argument witness).thenMap (ScopeWeakening.decoded scope code).map :=
  congrArg (selectedDomain argument witness).family.projection.thenMap argument.agrees.symm

private abbrev nativeProjection := (Russell.decodeFibrant code.name).family.projection

/-- This member is the exact source variable introduced by the
ordinary decoded binder. -/
def genericMember : MemberAt (nativeProjection (code := code) |>.thenMap code.name) :=
  SignatureLexical.member (nativeProjection (code := code)) code.name (Map.identityMap _) (fun _ => rfl)

theorem generic_reads :
    RawTerm.elaborate host (scope.decoded code) (.variable 0) =
      some (.core (.member _ (genericMember (code := code)))) := rfl

theorem generic_argument :
    (SignatureLargeApplication.decodedArgument (nativeProjection (code := code)) code (genericMember (code := code))).name =
      Map.identityMap (scope.decoded code).total :=
  Map.equal_of_apply_eq fun point =>
    SignatureLexical.member_reads (nativeProjection (code := code)) code.name (Map.identityMap _)
      (fun _ => rfl) point

/-- The displayed witness of the bound variable is the generic
member of the very same selected domain predicate. -/
def boundVariable : Reading host (openErase argument witness) (.variable 0) :=
  Reading.ofCore (selectedDomain argument witness) (nativeProjection (code := code)) (genericMember (code := code))
    (generic_reads (host := host) (code := code)) (Map.identityMap _)
    (congrArg (openErase argument witness).thenMap (generic_argument (code := code)).symm)

variable {pointSlot : Nat} (point : Reading host over (.variable pointSlot))

def olderVariable : Reading host (openErase argument witness) (.variable (pointSlot+1)) :=
  point.weakenVariable (ScopeWeakening.decoded scope code) (prior argument witness) (binder_square argument witness)

end Binder

section Identity

variable {host : Host.{u}} {scope : Scope.{u}} {P Q : Context.{u}} {over : Map P scope.total}
  {typeSlot pointSlot : Nat} (annotation : CheckedCode host over (.variable typeSlot))
  (point : Reading host over (.variable pointSlot))

abbrev pathSource (typeSlot pointSlot : Nat) : RawTerm :=
  .memberIdentity (.variable (typeSlot+1)) (.variable (pointSlot+1)) (.variable 0)

variable (argument : ValueOver (.decoded annotation.code) over Q)

def codeAtBinder : CheckedCode host (openErase argument annotation.witness) (.variable (typeSlot+1)) :=
  annotation.weaken (ScopeWeakening.decoded scope annotation.code)
    (prior argument annotation.witness) (binder_square argument annotation.witness)

theorem code_at_binder_name :
    (codeAtBinder annotation argument).code.name =
      (nativeProjection (code := annotation.code)).thenMap annotation.code.name :=
  (Classical.choose_spec ((ScopeWeakening.decoded scope annotation.code).variable_code annotation.checked)).2

abbrev oldRead := olderVariable argument annotation.witness point
abbrev newRead := boundVariable (host := host) argument annotation.witness

/-- The binder code and two endpoints come from their actual lexical
positions. Any failure is a native conversion or a displayed
predicate mismatch at the original selected members. -/
def readPath : Option (CheckedCode host (openErase argument annotation.witness) (pathSource typeSlot pointSlot)) := do
  let previous ← tryLiftAt (codeAtBinder annotation argument) (oldRead annotation point argument)
  let generic ← tryLiftAt (codeAtBinder annotation argument) (newRead (host := host) annotation argument)
  return memberIdentityChecked (codeAtBinder annotation argument) previous generic

theorem read_path_exact
    {previous : LiftedMember (openErase argument annotation.witness) (codeAtBinder annotation argument).code
      (codeAtBinder annotation argument).witness host (.variable (pointSlot+1))}
    {generic : LiftedMember (openErase argument annotation.witness) (codeAtBinder annotation argument).code
      (codeAtBinder annotation argument).witness host (.variable 0)}
    (first : tryLiftAt (codeAtBinder annotation argument) (oldRead annotation point argument) = some previous)
    (next : tryLiftAt (codeAtBinder annotation argument) (newRead (host := host) annotation argument) = some generic) :
    readPath annotation point argument = some (memberIdentityChecked (codeAtBinder annotation argument) previous generic) := by
  simp only [readPath, Option.bind_eq_bind, first, next, Option.bind_some, Option.pure_def]

theorem read_path_endpoints
    {result : CheckedCode host (openErase argument annotation.witness) (pathSource typeSlot pointSlot)}
    (checked : readPath annotation point argument = some result) :
    ∃ (older : LiftedMember (openErase argument annotation.witness) (codeAtBinder annotation argument).code
          (codeAtBinder annotation argument).witness host (.variable (pointSlot+1)))
      (newer : LiftedMember (openErase argument annotation.witness) (codeAtBinder annotation argument).code
          (codeAtBinder annotation argument).witness host (.variable 0)),
      result = memberIdentityChecked (codeAtBinder annotation argument) older newer := by
  unfold readPath at checked
  rw [Option.bind_eq_bind] at checked
  obtain ⟨older, _, afterOlder⟩ := Option.bind_eq_some_iff.mp checked
  rw [Option.bind_eq_bind] at afterOlder
  obtain ⟨newer, _, same⟩ := Option.bind_eq_some_iff.mp afterOlder
  exact ⟨older, newer, (Option.some.inj same).symm⟩

theorem read_path_endpoint_reads
    {result : CheckedCode host (openErase argument annotation.witness) (pathSource typeSlot pointSlot)}
    (checked : readPath annotation point argument = some result) :
    ∃ (older : LiftedMember (openErase argument annotation.witness) (codeAtBinder annotation argument).code
          (codeAtBinder annotation argument).witness host (.variable (pointSlot+1)))
      (newer : LiftedMember (openErase argument annotation.witness) (codeAtBinder annotation argument).code
          (codeAtBinder annotation argument).witness host (.variable 0)),
      tryLiftAt (codeAtBinder annotation argument) (oldRead annotation point argument) = some older ∧
      tryLiftAt (codeAtBinder annotation argument) (newRead (host := host) annotation argument) = some newer ∧
      result = memberIdentityChecked (codeAtBinder annotation argument) older newer := by
  unfold readPath at checked
  rw [Option.bind_eq_bind] at checked
  obtain ⟨older, before, afterOlder⟩ := Option.bind_eq_some_iff.mp checked
  rw [Option.bind_eq_bind] at afterOlder
  obtain ⟨newer, after, same⟩ := Option.bind_eq_some_iff.mp afterOlder
  exact ⟨older, newer, before, after, (Option.some.inj same).symm⟩

/-- Both endpoints inherit the same selected predicate, evaluated at
the new prefix, when the older point came from that predicate. -/
theorem lifted_paths_exist
    (oldRetained : point.predicateAt = PredicateAt.ofWitness annotation.witness (Map.identityMap P))
    (oldConversion : host.identity.converts (oldRead annotation point argument).ordinaryCode
      (codeAtBinder annotation argument).code.name)
    (newConversion : host.identity.converts (newRead (host := host) annotation argument).ordinaryCode
      (codeAtBinder annotation argument).code.name) :
    ∃ chosen, readPath annotation point argument = some chosen := by
  let old := oldRead annotation point argument
  let new := newRead (host := host) annotation argument
  let code := codeAtBinder annotation argument
  let base := openErase argument annotation.witness
  let left : Source old code.code (Map.identityMap _) := ⟨oldConversion⟩
  let right : Source new code.code (Map.identityMap _) := ⟨newConversion⟩
  have leftRetained : old.predicateAt =
      PredicateAt.ofWitness annotation.witness (prior argument annotation.witness) :=
    congrArg (pullPredicate (prior argument annotation.witness)) oldRetained
  have rightRetained : new.predicateAt =
      PredicateAt.ofWitness annotation.witness (prior argument annotation.witness) := rfl
  have atSite {written : RawTerm} {member : Reading host base written} (transport : Source member code.code (Map.identityMap _))
      (retained : member.predicateAt = PredicateAt.ofWitness annotation.witness (prior argument annotation.witness)) :
      Matches (reading := member) (identityDomain code) (memberInPrefix base code.code transport.member) := by
    have agrees : (memberInPrefix base code.code transport.member).thenMap (identityDomain code).parameters =
        Map.identityMap _ := Map.equal_of_apply_eq fun point => memberInPrefix_parameter base code.code transport.member point
    change PredicateAt.ofWitness code.witness
      ((memberInPrefix base code.code transport.member).thenMap (identityDomain code).parameters) = _
    rw [agrees]
    exact retained.symm
  obtain ⟨olderLift, oldReadAt⟩ := Option.isSome_iff_exists.mp (tryLiftAt_accepts left (atSite left leftRetained))
  obtain ⟨genericLift, newReadAt⟩ := Option.isSome_iff_exists.mp (tryLiftAt_accepts right (atSite right rightRetained))
  exact ⟨_, read_path_exact annotation point argument oldReadAt newReadAt⟩

end Identity
/-- The actual raw dependent product has the newly bound endpoint in
its inner domain code, and the universe as its body. -/
def written (typeSlot pointSlot : Nat) : RawType :=
  .positiveProduct (.variable typeSlot) (.positiveProduct (pathSource typeSlot pointSlot) .typeUniverse)

section Compilation

variable {host : Host.{u}} {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total}
  {typeSlot pointSlot : Nat} (annotation : CheckedCode host over (.variable typeSlot))
  (pathCode : Term (scope.decoded annotation.code).total russellUniverse.{u})

abbrev pathType := TypeForm.inductiveProduct pathCode .universeType
abbrev formation := TypeForm.inductiveProduct annotation.code (pathType annotation pathCode)
abbrev value := fieldValue (formation annotation pathCode) over
abbrev coordinates := Rules.ordinaryArgument (value annotation pathCode)
abbrev entered := openErase (coordinates annotation pathCode) annotation.witness

def shape (reads : RawTerm.code host (scope.decoded annotation.code) (pathSource typeSlot pointSlot) = some pathCode) :
    Shape host scope (written typeSlot pointSlot) (formation annotation pathCode) :=
  .positive annotation.checked (.positive reads (.done _))

variable (observed : CheckedCode host (entered annotation pathCode) (pathSource typeSlot pointSlot))

/-- Record exactly the compound query made at the actual opened
argument context. Ordinary local-variable queries retain their
native lexical readings. -/
def reader : OtherCodes host := by
  classical
  let lookup : OtherCodes host := Trace.atScope (scope := scope.decoded annotation.code) (entered annotation pathCode) fun text =>
    if same : pathSource typeSlot pointSlot = text then
      some (cast (congrArg (CheckedCode host (entered annotation pathCode)) same) observed)
    else none
  exact fun {requested C base} localCodes text => @lookup requested C base localCodes text

theorem reader_exact (locals : Locals host (entered annotation pathCode)) :
    selectCode (reader annotation pathCode observed) locals (pathSource typeSlot pointSlot) = some observed := by
  classical
  change reader annotation pathCode observed locals (pathSource typeSlot pointSlot) = some observed
  exact (Trace.atScope_here
    (fun text => if same : pathSource typeSlot pointSlot = text then
      some (cast (congrArg (CheckedCode host (entered annotation pathCode)) same) observed) else none)
    locals (pathSource typeSlot pointSlot)).trans (dite_eq_left (rfl : pathSource typeSlot pointSlot = pathSource typeSlot pointSlot))

def pathWitness (reads : RawTerm.code host (scope.decoded annotation.code) (pathSource typeSlot pointSlot) = some pathCode) :
    CodeWitness ((entered annotation pathCode).thenMap pathCode.name) :=
  cast (congrArg (fun term => CodeWitness ((entered annotation pathCode).thenMap term.name))
    (Option.some.inj (observed.checked.symm.trans reads))) observed.witness

theorem witness_exact (locals : Locals host (entered annotation pathCode))
    (reads : RawTerm.code host (scope.decoded annotation.code) (pathSource typeSlot pointSlot) = some pathCode) :
    evaluatedCode (reader annotation pathCode observed) locals reads =
      some (pathWitness annotation pathCode observed reads) := by
  unfold evaluatedCode
  rw [reader_exact annotation pathCode observed locals]
  rfl

def displayPlan (reads : RawTerm.code host (scope.decoded annotation.code) (pathSource typeSlot pointSlot) = some pathCode) :
    Plan (shape annotation pathCode reads) (value annotation pathCode) :=
  .positive annotation.witness (.positive (pathWitness annotation pathCode observed reads) (.done _))

theorem plan_exact (locals : Locals host over) (known : locals typeSlot = some annotation)
    (reads : RawTerm.code host (scope.decoded annotation.code) (pathSource typeSlot pointSlot) = some pathCode) :
    Plan.read (reader annotation pathCode observed) noCodeIdentities (shape annotation pathCode reads)
      locals (value annotation pathCode) = some (displayPlan annotation pathCode observed reads) := by
  have outer : evaluatedCode (reader annotation pathCode observed) locals annotation.checked = some annotation.witness := by
    unfold evaluatedCode
    change (locals typeSlot).map _ = _
    rw [known]
    rfl
  let nested := (SignatureKaposiKovacsDisplayedLocalCompiler.rules (reader annotation pathCode observed) noCodeIdentities).enterPositive annotation.checked
    locals (coordinates annotation pathCode)
    (Shape.positiveFamily (value annotation pathCode) annotation.witness)
  have inner := witness_exact annotation pathCode observed nested reads
  simp only [shape, Plan.read, Option.bind_eq_bind]
  rw (config := { transparency := .default }) [outer, Option.bind_some]
  change ((evaluatedCode (reader annotation pathCode observed) nested reads).bind _).map _ = _
  rw (config := { transparency := .default }) [inner]
  rfl

/-- The ordinary declaration compiler generates the two actual
dependent products using only the recovered identity code in the
inner scope. No displayed product or path family is supplied. -/
theorem compile_exact (locals : Locals host over) (known : locals typeSlot = some annotation)
    (reads : RawTerm.code host (scope.decoded annotation.code) (pathSource typeSlot pointSlot) = some pathCode) :
    let family := generated (displayPlan annotation pathCode observed reads)
    compileField (reader annotation pathCode observed) noCodeIdentities locals (shape annotation pathCode reads).recipe =
      some ⟨family, locals.bind family none⟩ := by
  let selected : OtherCodes host := reader annotation pathCode observed
  let plan := displayPlan annotation pathCode observed reads
  have witness := Plan.read_exact selected noCodeIdentities (shape annotation pathCode reads) locals (value annotation pathCode)
  rw [plan_exact annotation pathCode observed locals known reads] at witness
  exact congrArg (fun output => output.map (fun family =>
      (⟨family, locals.bind family none⟩ : Step (host := host) (formation annotation pathCode) over))) witness.symm

end Compilation

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedPathProduct
