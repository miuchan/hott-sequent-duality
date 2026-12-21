import CubicalSignatureKaposiKovacsDisplayedDecodedSpine
import CubicalSignatureKaposiKovacsDisplayedMixedArgument

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedRecursiveArgument

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term MemberAt)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open SignatureKaposiKovacsDisplayedOlderPositive (PredicateAt)
open SignatureKaposiKovacsDisplayedLocalCodes (CodeWitness)
open SignatureKaposiKovacsDisplayedMixedArgument (Domain)
open SignatureKaposiKovacsDisplayedUniverse (readPredicateArgument_injective)
open SignatureKaposiKovacsDisplayedRules (predicateCodeFor)
open SignatureLargeApplication (Over decodedArgument decodedArgument_at)

universe u

noncomputable section

variable {host : Host.{u}} {current : Scope.{u}} {E A : Context.{u}} {erase : Map E current.total} {written : RawTerm}

private theorem decoded_universal {Γ Δ : Context.{u}} (change : Map Δ Γ) (code : Map Γ russellUniverse.{u}) :
    (SignatureLexical.decodedMap change code).value.thenMap (Russell.decoded.reindexFamilyMap code).value =
      (Russell.decoded.reindexFamilyMap (change.thenMap code)).value := by
  apply Map.equal_of_apply_eq
  intro d member
  have agree : (Russell.decodeFibrant code).family.reindex change =
      (Russell.decodeFibrant (change.thenMap code)).family :=
    congrArg Fibrant.family ((⟨Russell.decoded, Russell.decodedKan⟩ : Fibrant.{u+1,u} russellUniverse.{u}).reindex_compose code change)
  exact Sigma.ext (congrArg code.apply ((SignatureLexical.decodedMap change code).over member))
    ((Russell.decodeFibrant code).family.realizedMap_value change agree member)

private theorem cast_universal {Γ : Context.{u}} {first next : Map Γ russellUniverse.{u}}
    (same : first = next) (member : MemberAt first) :
    (show MemberAt next from same ▸ member).term.name.thenMap (Russell.decoded.reindexFamilyMap next).value =
      member.term.name.thenMap (Russell.decoded.reindexFamilyMap first).value := by
  cases same
  rfl

/-- The raw operand may itself be a compound checked member. Conversion
is the original host's exact comparison at the requested function domain. -/
structure Source (reading : Reading host erase written)
    (code : Term A russellUniverse.{u}) (change : Map current.total A) : Type where
  conversion : host.identity.converts reading.ordinaryCode (change.thenMap code.name)

namespace Source

variable {reading : Reading host erase written} {code : Term A russellUniverse.{u}} {change : Map current.total A}
  (source : Source reading code change)

def member : MemberAt (change.thenMap code.name) := (host.identity.sound source.conversion) ▸ reading.ordinaryMember

def argument : Term current.total (Russell.decodeFibrant code.name).family.total :=
  decodedArgument change code source.member

theorem argument_over : Over (Russell.decodeFibrant code.name).family.projection change source.argument :=
  decodedArgument_at change code source.member

theorem converted : host.identity.member reading.ordinaryMember = some source.member :=
  (host.identity.member_eq_some _ _).mpr ⟨source.conversion, rfl⟩

theorem universal_read :
    (erase.thenMap source.argument.name).thenMap (Russell.decoded.reindexFamilyMap code.name).value =
      reading.universal := by
  refine Eq.trans ?_ reading.universal_reads.symm
  change erase.thenMap (source.argument.name.thenMap (Russell.decoded.reindexFamilyMap code.name).value) =
    erase.thenMap (reading.term.name.thenMap (Russell.decoded.reindexFamilyMap reading.code.name).value)
  apply congrArg erase.thenMap
  have read : reading.ordinaryMember.term.name.thenMap (SignatureLexical.decodedMap reading.change reading.code.name).value =
      reading.term.name := reading.ordinary_reads
  exact (congrArg source.member.term.name.thenMap (decoded_universal change code.name)).trans
    ((cast_universal (host.identity.sound source.conversion) reading.ordinaryMember).trans
      ((congrArg reading.ordinaryMember.term.name.thenMap (decoded_universal reading.change reading.code.name)).symm.trans
        (congrArg (fun name => name.thenMap (Russell.decoded.reindexFamilyMap reading.code.name).value) read)))

def check (reading : Reading host erase written) (code : Term A russellUniverse.{u})
    (change : Map current.total A) : Option (Source reading code change) :=
  match host.identity.decide reading.ordinaryCode (change.thenMap code.name) with
  | .isTrue admitted => some ⟨admitted⟩
  | .isFalse _ => none

theorem check_exact : check reading code change = some source := by
  unfold check
  cases host.identity.decide reading.ordinaryCode (change.thenMap code.name) with
  | isTrue _ => cases source; rfl
  | isFalse denied => exact (denied source.conversion).elim

end Source

theorem predicate_agreement {X Y : Context.{u}} {first : Map X russellUniverse.{u}}
    {next : Map Y russellUniverse.{u}} (left : CodeWitness first) (right : CodeWitness next)
    (leftAt : Map E X) (rightAt : Map E Y)
    (leftMember rightMember : Map E Russell.decoded.{u}.total)
    (predicate : PredicateAt.ofWitness left leftAt = PredicateAt.ofWitness right rightAt)
    (member : leftMember = rightMember)
    (leftFits : leftMember.thenMap Russell.decoded.projection = leftAt.thenMap first)
    (rightFits : rightMember.thenMap Russell.decoded.projection = rightAt.thenMap next) :
    left.apply leftAt leftMember leftFits = right.apply rightAt rightMember rightFits := by
  have context := congrArg PredicateAt.context predicate
  have code := (PredicateAt.mk.inj predicate).2.1
  have selected := (PredicateAt.mk.inj predicate).2.2
  rcases left with ⟨leftContext, leftCode, leftPredicate, leftFit⟩
  rcases right with ⟨rightContext, rightCode, rightPredicate, rightFit⟩
  cases context
  cases code
  let left : CodeWitness first := ⟨leftContext, leftCode, leftPredicate, leftFit⟩
  let right : CodeWitness next := ⟨leftContext, leftCode, rightPredicate, rightFit⟩
  apply Map.equal_of_apply_eq
  intro d point
  apply congrArg (predicateCodeFor leftCode).apply
  apply readPredicateArgument_injective leftCode
  · exact congrArg (fun name => name.apply point) (eq_of_heq selected)
  · exact (congrArg (fun name => name.apply point) (left.argument_reads leftAt leftMember leftFits)).trans
      ((congrArg (fun name => name.apply point) member).trans
        (congrArg (fun name => name.apply point) (right.argument_reads rightAt rightMember rightFits)).symm)

section Lift

variable {P D : Context.{u}} {code : Term A russellUniverse.{u}} {base : Map P A}
  (domain : Domain (D := D) code base)
  {reading : Reading host erase written} {change : Map current.total A} (source : Source reading code change)
  (site : Map E D) (exactRead : site.thenMap domain.ordinary = erase.thenMap source.argument.name)

abbrev Matches :=
  PredicateAt.ofWitness domain.witness (site.thenMap domain.parameters) = reading.predicateAt

include source exactRead in
theorem code_matches (retained : Matches (reading := reading) domain site) :
    site.thenMap domain.codeAt = reading.displayedCode := by
  have same := (congrArg (fun name => name.thenMap (Russell.decoded.reindexFamilyMap code.name).value) exactRead).trans
    source.universal_read
  exact (domain.witness.apply_substitute site domain.parameters domain.universal domain.universal_over).symm.trans
    ((predicate_agreement domain.witness reading.domain.witness (site.thenMap domain.parameters)
      (reading.parameter.thenMap reading.domain.parameters) (site.thenMap domain.universal)
      reading.universal retained same _ _).trans
      (reading.domain.witness.apply_substitute reading.parameter reading.domain.parameters reading.domain.universal
        reading.domain.universal_over))

def liftByCode (equal : site.thenMap domain.codeAt = reading.displayedCode) : domain.Lift site := by
  let member : MemberAt (site.thenMap domain.codeAt) :=
    equal.symm ▸ reading.displayedMember
  let decoded := SignatureLexical.decodedMap site domain.codeAt
  exact ⟨member.term.name.thenMap decoded.value,
    Map.equal_of_apply_eq fun point => (decoded.over (member.term.name.apply point)).trans
      (congrArg site.apply (member.atParameter point))⟩

def lift (retained : Matches (reading := reading) domain site) : domain.Lift site :=
  liftByCode domain site (code_matches domain source site exactRead retained)

def runLift : Option (domain.Lift site) := by
  classical
  exact if retained : Matches (reading := reading) domain site then some (lift domain source site exactRead retained) else
    if equal : site.thenMap domain.codeAt = reading.displayedCode then some (liftByCode domain site equal) else none

theorem run_lift_exact (retained : Matches (reading := reading) domain site) :
    runLift domain source site exactRead = some (lift domain source site exactRead retained) := by
  unfold runLift
  exact dite_eq_left retained

/-- Independent presentations can supply the same actual displayed
argument when their instantiated Russell codes agree strictly. -/
theorem run_lift_code_exact (equal : site.thenMap domain.codeAt = reading.displayedCode) :
    runLift domain source site exactRead = some (liftByCode domain site equal) := by
  unfold runLift
  split <;> rfl

end Lift
end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedRecursiveArgument
