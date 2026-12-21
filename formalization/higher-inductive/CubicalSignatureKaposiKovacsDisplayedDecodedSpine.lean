import CubicalSignatureKaposiKovacsDisplayedMixedSpine

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedDecodedSpine

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term MemberAt)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedOlderPositive (Point PredicateAt pointFormation)
open SignatureKaposiKovacsDisplayedMixedArgument (Domain)
open SignatureKaposiKovacsDisplayedLocalCodes (CodeWitness)
open SignatureKaposiKovacsDisplayedProductRecursion (fieldValue)
open SignatureKaposiKovacsDisplayedTelescope (baseProjection)
open SignatureLargeApplication (Over decodedArgument decodedArgument_at)
open SignatureLexicalTypeClosure (TypeForm Value)

universe u

noncomputable section

variable {current : Scope.{u}} {E : Context.{u}}

/-- The two genuine ways a native member can be represented by the
lexical checker. Both retain the actual term and its ordinary reading. -/
inductive Native (host : Host.{u}) (source : RawTerm)
    {origin : Context.{u}} (code : Term origin russellUniverse.{u})
    (change : Map current.total origin)
    (term : Term current.total (Russell.decodeFibrant code.name).family.total)
    (atChange : Over (Russell.decodeFibrant code.name).family.projection change term) where
  | bound (checked : RawTerm.elaborate host current source =
      some (.bound ⟨origin, .decoded code, change⟩ term atChange))
  | core (member : MemberAt (change.thenMap code.name))
      (checked : RawTerm.elaborate host current source = some (.core (.member _ member)))
      (termReads : member.term.name.thenMap (SignatureLexical.decodedMap change code.name).value = term.name)

namespace Native

variable {host : Host.{u}} {source : RawTerm} {origin : Context.{u}} {code : Term origin russellUniverse.{u}}
  {change : Map current.total origin}
  {term : Term current.total (Russell.decodeFibrant code.name).family.total}
  {atChange : Over (Russell.decodeFibrant code.name).family.projection change term}
  (native : Native host source code change term atChange)

def lexical : Value current.total :=
  match native with
  | .bound _ => .bound ⟨origin, .decoded code, change⟩ term atChange
  | .core member _ _ => .core (.member _ member)

theorem checked : RawTerm.elaborate host current source = some native.lexical := by
  cases native with
  | bound read => exact read
  | core _ read _ => exact read

def ordinaryMember : MemberAt (change.thenMap code.name) :=
  match native with
  | .bound _ => SignatureLexical.member change code.name term.name atChange
  | .core member _ _ => member

theorem erases :
    native.lexical.eraseCore = some (.member (change.thenMap code.name) native.ordinaryMember) := by
  cases native <;> rfl

theorem ordinary_reads :
    native.ordinaryMember.term.name.thenMap (SignatureLexical.decodedMap change code.name).value = term.name := by
  cases native with
  | bound _ => exact Map.equal_of_apply_eq fun q =>
      SignatureLexical.member_reads change code.name term.name atChange q
  | core _ _ read => exact read

end Native

/-- An actual checked decoded source value and the displayed value
over the same ordinary member. Its domain and selected code remain
available for further positive application. -/
structure Reading (host : Host.{u}) (erase : Map E current.total) (source : RawTerm) where
  origin : Context.{u}
  code : Term origin russellUniverse.{u}
  change : Map current.total origin
  term : Term current.total (Russell.decodeFibrant code.name).family.total
  atChange : Over (Russell.decodeFibrant code.name).family.projection change term
  native : Native host source code change term atChange
  parameters : Context.{u}
  main : Map parameters origin
  site : Context.{u}
  domain : Domain (D := site) code main
  displayed : Map E domain.family.total
  reads : displayed.thenMap (domain.family.projection.thenMap domain.ordinary) = erase.thenMap term.name

namespace Reading

variable {host : Host.{u}} {erase : Map E current.total} {source : RawTerm}
  (reading : Reading host erase source)

abbrev lexical := reading.native.lexical

theorem checked : RawTerm.elaborate host current source = some reading.lexical :=
  reading.native.checked

abbrev ordinaryCode := reading.change.thenMap reading.code.name

abbrev ordinaryMember : MemberAt reading.ordinaryCode := reading.native.ordinaryMember

theorem ordinary_reads :
    reading.ordinaryMember.term.name.thenMap (SignatureLexical.decodedMap reading.change reading.code.name).value =
      reading.term.name := reading.native.ordinary_reads

theorem erases :
    reading.lexical.eraseCore = some (.member reading.ordinaryCode reading.ordinaryMember) := reading.native.erases

abbrev parameter := reading.displayed.thenMap reading.domain.family.projection

abbrev predicateAt := PredicateAt.ofWitness reading.domain.witness (reading.parameter.thenMap reading.domain.parameters)

abbrev universal := reading.parameter.thenMap reading.domain.universal

abbrev displayedCode := reading.parameter.thenMap reading.domain.codeAt

def displayedMember : MemberAt reading.displayedCode :=
  SignatureLexical.member reading.parameter reading.domain.codeAt reading.displayed (fun _ => rfl)

theorem universal_reads :
    reading.universal = (erase.thenMap reading.term.name).thenMap (Russell.decoded.reindexFamilyMap reading.code.name).value :=
  congrArg (fun map => map.thenMap (Russell.decoded.reindexFamilyMap reading.code.name).value) reading.reads

/-- The same interface reads an independently retained variable field
and an evaluated compound operand. -/
def ofPoint {slot : Nat} (point : Point (host := host) erase slot) :
    Reading host erase (.variable slot) where
  origin := point.scope.total
  code := point.code
  change := point.ordinaryProjection.thenMap (baseProjection (pointFormation point.code))
  term := point.term
  atChange := point.over
  native := .bound point.checked
  parameters := point.context
  main := point.prefixMap
  site := SignatureKaposiKovacsDisplayedTelescope.FieldContext (pointFormation point.code) point.prefixMap
  domain := Domain.ofValue (fieldValue (pointFormation point.code) point.prefixMap) point.predicate
  displayed := point.shown
  reads := ((congrArg (fun name => name.thenMap (Value.boundTerm (TypeForm.decoded point.code |> SignatureLexicalTypeClosure.TypeAt.here)).name)
    point.square)).trans (congrArg erase.thenMap point.reads.symm)

/-- Use the original core member itself. Decoding interprets its same
term in the formed family without replacing the lexical value. -/
def ofCore {origin P D : Context.{u}} {base : Map P origin} {code : Term origin russellUniverse.{u}}
    (domain : Domain (D := D) code base) (change : Map current.total origin)
    (member : MemberAt (change.thenMap code.name))
    (accepted : RawTerm.elaborate host current source = some (.core (.member _ member)))
    (displayed : Map E domain.family.total)
    (reads : displayed.thenMap (domain.family.projection.thenMap domain.ordinary) =
      erase.thenMap (decodedArgument change code member).name) : Reading host erase source :=
  ⟨origin, code, change, decodedArgument change code member, decodedArgument_at change code member,
    .core member accepted rfl, P, base, D, domain, displayed, reads⟩

/-- Interpret an ambient native member at its exact ordinary value.
The remaining coordinate is the predicate chosen by its type read. -/
def coreDomain {erase : Map E current.total} (code : Term current.total russellUniverse.{u})
    (witness : CodeWitness (erase.thenMap code.name)) (member : MemberAt code.name) :
    Domain (D := E) code erase where
  parameters := Map.identityMap E
  ordinary := erase.thenMap (decodedArgument (Map.identityMap current.total) code member).name
  fits := Map.equal_of_apply_eq fun entry =>
    decodedArgument_at (Map.identityMap current.total) code member (erase.apply entry)
  witness := witness

/-- Package an ambient native member and an independently constructed
displayed section over the same exact evaluation point. -/
def ofCoreSection {host : Host.{u}} {erase : Map E current.total} {source : RawTerm}
    (code : Term current.total russellUniverse.{u})
    (witness : CodeWitness (erase.thenMap code.name)) (member : MemberAt code.name)
    (accepted : RawTerm.elaborate host current source = some (.core (.member _ member)))
    (shown : Map E (coreDomain code witness member).family.total)
    (projects : shown.thenMap (coreDomain code witness member).family.projection = Map.identityMap E) :
    Reading host erase source :=
  ofCore (coreDomain code witness member) (Map.identityMap current.total) member accepted shown
    (congrArg (fun map => map.thenMap (coreDomain code witness member).ordinary) projects)

end Reading

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedDecodedSpine
