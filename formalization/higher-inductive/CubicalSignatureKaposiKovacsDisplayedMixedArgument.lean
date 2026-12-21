import CubicalSignatureKaposiKovacsDisplayedOlderPositiveTracked

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedMixedArgument

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term MemberAt)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedOlderPositive (Point PredicateAt pointFormation)
open SignatureKaposiKovacsDisplayedLocalCodes (CodeWitness Locals memberParameter memberValue memberValue_over)
open SignatureKaposiKovacsDisplayedLocalCompiler (OtherCodes evaluatedCode decoded)
open SignatureKaposiKovacsDisplayedPositive (PositiveData)
open SignatureKaposiKovacsDisplayedUniverse (readPredicateArgument readPredicateArgument_injective)
open SignatureKaposiKovacsDisplayedRules (predicateCodeFor)
open SignatureKaposiKovacsDisplayedProductRecursion (ValueOver Rules)
open SignatureLargeApplication (Over decodedArgument decodedArgument_at)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureLargeFormations (Formed)

universe u

noncomputable section

variable {host : Host.{u}} {last : Scope.{u}} {E : Context.{u}} {erase : Map E last.total}
  {slot : Nat} {A : Context.{u}}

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

/-- The native argument comes from the previously declared point.
Its only check at the current function domain is ordinary source conversion. -/
structure Source (point : Point (host := host) erase slot)
    (code : Term A russellUniverse.{u}) (change : Map last.total A) : Type where
  conversion : host.identity.converts point.ordinaryCode (change.thenMap code.name)

namespace Source

variable {point : Point (host := host) erase slot}
  {code : Term A russellUniverse.{u}} {change : Map last.total A} (checkedSource : Source point code change)

def member : MemberAt (change.thenMap code.name) :=
  (host.identity.sound checkedSource.conversion) ▸ point.ordinaryMember

def argument : Term last.total (Russell.decodeFibrant code.name).family.total :=
  decodedArgument change code checkedSource.member

theorem argument_over : Over (Russell.decodeFibrant code.name).family.projection change checkedSource.argument :=
  decodedArgument_at change code checkedSource.member

theorem checked (_ : Source point code change) :
    RawTerm.elaborate host last (.variable slot) = some point.lexical :=
  point.checked

theorem erases (_ : Source point code change) :
    point.lexical.eraseCore = some (.member point.ordinaryCode point.ordinaryMember) := rfl

theorem converted : host.identity.member point.ordinaryMember = some checkedSource.member :=
  (host.identity.member_eq_some _ _).mpr ⟨checkedSource.conversion, rfl⟩

/-- The source transport does not alter the decoded point. The actual
displayed prefix reads the same member through either native code. -/
theorem universal_read :
    (erase.thenMap checkedSource.argument.name).thenMap (Russell.decoded.reindexFamilyMap code.name).value =
      point.universal := by
  refine Eq.trans ?_ point.universal_reads.symm
  change erase.thenMap (checkedSource.argument.name.thenMap (Russell.decoded.reindexFamilyMap code.name).value) =
    erase.thenMap (point.term.name.thenMap (Russell.decoded.reindexFamilyMap point.code.name).value)
  apply congrArg erase.thenMap
  let before := point.ordinaryProjection.thenMap
    (SignatureKaposiKovacsDisplayedTelescope.baseProjection (pointFormation point.code))
  have read : point.ordinaryMember.term.name.thenMap (SignatureLexical.decodedMap before point.code.name).value =
      point.term.name := Map.equal_of_apply_eq fun q =>
    SignatureLexical.member_reads before point.code.name point.term.name point.over q
  exact (congrArg checkedSource.member.term.name.thenMap (decodedMap_universal change code.name)).trans
    ((castMember_universal (host.identity.sound checkedSource.conversion) point.ordinaryMember).trans
      ((congrArg point.ordinaryMember.term.name.thenMap (decodedMap_universal before point.code.name)).symm.trans
        (congrArg (fun name => name.thenMap (Russell.decoded.reindexFamilyMap point.code.name).value) read)))

end Source

def checkSource (point : Point (host := host) erase slot) (code : Term A russellUniverse.{u})
    (change : Map last.total A) : Option (Source point code change) :=
  match host.identity.decide point.ordinaryCode (change.thenMap code.name) with
  | .isTrue admitted => some ⟨admitted⟩
  | .isFalse _ => none

theorem check_source_exact (point : Point (host := host) erase slot) (code : Term A russellUniverse.{u})
    (change : Map last.total A) :
    (checkSource point code change).isSome ↔ host.identity.converts point.ordinaryCode (change.thenMap code.name) := by
  unfold checkSource
  cases host.identity.decide point.ordinaryCode (change.thenMap code.name) with
  | isTrue admitted => exact ⟨fun _ => admitted, fun _ => rfl⟩
  | isFalse refused =>
    constructor
    · intro impossible
      cases impossible
    · intro admitted
      exact False.elim (refused admitted)

/-- The decoded atomic premise of a positive product in its actual
ordinary argument context. Its chosen predicate is retained for
displayed evaluation at later spaces. -/
structure Domain (code : Term A russellUniverse.{u}) {P D : Context.{u}} (base : Map P A) where
  parameters : Map D P
  ordinary : Map D (Russell.decodeFibrant code.name).family.total
  fits : ordinary.thenMap (Russell.decodeFibrant code.name).family.projection = parameters.thenMap base
  witness : CodeWitness (base.thenMap code.name)

namespace Domain

variable {P D : Context.{u}} {code : Term A russellUniverse.{u}} {base : Map P A}

def ofValue {scope : Scope.{u}} {over : Map P scope.total} {code : Term scope.total russellUniverse.{u}}
    (value : ValueOver (.decoded code) over D) (witness : CodeWitness (over.thenMap code.name)) : Domain (D := D) code over :=
  ⟨value.prior, value.value, value.agrees, witness⟩

variable (domain : Domain (D := D) code base)

abbrev universal := domain.ordinary.thenMap (Russell.decoded.reindexFamilyMap code.name).value

theorem universal_over :
    domain.universal.thenMap Russell.decoded.projection = domain.parameters.thenMap (base.thenMap code.name) :=
  congrArg (fun name => name.thenMap code.name) domain.fits

def codeAt : Map D russellUniverse.{u} :=
  domain.witness.apply domain.parameters domain.universal domain.universal_over

abbrev family := (Russell.decodeFibrant domain.codeAt).family

/-- The result is a section in the displayed argument family actually
selected by the decoded atom. It remembers its exact ordinary argument. -/
structure Lift (site : Map E D) where
  name : Map E domain.family.total
  over : name.thenMap domain.family.projection = site

private theorem predicate_agreement {C C' : Context.{u}} {first : Map C russellUniverse.{u}}
    {next : Map C' russellUniverse.{u}} (old : CodeWitness first) (new : CodeWitness next)
    (atOld : Map E C) (atNew : Map E C')
    (memberOld memberNew : Map E Russell.decoded.{u}.total)
    (samePredicate : PredicateAt.ofWitness old atOld = PredicateAt.ofWitness new atNew)
    (sameMember : memberOld = memberNew)
    (fitsOld : memberOld.thenMap Russell.decoded.projection = atOld.thenMap first)
    (fitsNew : memberNew.thenMap Russell.decoded.projection = atNew.thenMap next) :
    old.apply atOld memberOld fitsOld = new.apply atNew memberNew fitsNew := by
  have origin : old.context = new.context := congrArg PredicateAt.context samePredicate
  have code : HEq old.code new.code := PredicateAt.mk.inj samePredicate |>.2.1
  have chosen : HEq (atOld.thenMap old.predicate) (atNew.thenMap new.predicate) :=
    PredicateAt.mk.inj samePredicate |>.2.2
  rcases old with ⟨context, code, oldPredicate, oldFits⟩
  rcases new with ⟨nextContext, nextCode, newPredicate, newFits⟩
  cases origin
  cases code
  let old : CodeWitness first := ⟨context, code, oldPredicate, oldFits⟩
  let new : CodeWitness next := ⟨context, code, newPredicate, newFits⟩
  apply Map.equal_of_apply_eq
  intro d point
  apply congrArg (predicateCodeFor code).apply
  apply readPredicateArgument_injective code
  · exact congrArg (fun name => name.apply point) (eq_of_heq chosen)
  · exact (congrArg (fun name => name.apply point) (old.argument_reads atOld memberOld fitsOld)).trans
      ((congrArg (fun name => name.apply point) sameMember).trans
        (congrArg (fun name => name.apply point) (new.argument_reads atNew memberNew fitsNew)).symm)

variable {point : Point (host := host) erase slot} {change : Map last.total A} (source : Source point code change)
  (site : Map E D) (exactRead : site.thenMap domain.ordinary = erase.thenMap source.argument.name)

abbrev Matches :=
  PredicateAt.ofWitness domain.witness (site.thenMap domain.parameters) =
    PredicateAt.ofWitness point.predicate point.previous

include source exactRead in
/-- Compare the original predicate and the original point separately.
Their equalities identify the resulting displayed type code. -/
theorem code_matches (retained : domain.Matches (point := point) site) :
    site.thenMap domain.codeAt = point.displaySite.thenMap point.fieldCode := by
  have member : site.thenMap domain.universal = point.universal :=
    (congrArg (fun name => name.thenMap (Russell.decoded.reindexFamilyMap code.name).value) exactRead).trans
      source.universal_read
  exact (domain.witness.apply_substitute site domain.parameters domain.universal domain.universal_over).symm.trans
    ((predicate_agreement domain.witness point.predicate (site.thenMap domain.parameters) point.previous
      (site.thenMap domain.universal) point.universal retained member _ _).trans
      (point.predicate.apply_substitute point.displaySite (memberParameter point.prefixMap point.code)
        (memberValue point.prefixMap point.code) (memberValue_over point.prefixMap point.code)))

def member (retained : domain.Matches (point := point) site) : MemberAt (site.thenMap domain.codeAt) :=
  (code_matches domain source site exactRead retained).symm ▸ point.displayedMember

/-- Pull the actual previously declared displayed member into the
domain of the current mixed-spine application. -/
def lift (retained : domain.Matches (point := point) site) : domain.Lift site := by
  let member := domain.member source site exactRead retained
  let decoded := SignatureLexical.decodedMap site domain.codeAt
  exact ⟨member.term.name.thenMap decoded.value,
    Map.equal_of_apply_eq fun q => (decoded.over (member.term.name.apply q)).trans
      (congrArg site.apply (member.atParameter q))⟩

/-- The displayed lift retains the actual universal member of the
earlier field after reindexing into the selected argument domain. -/
theorem lift_universal (retained : domain.Matches (point := point) site) :
    (domain.lift source site exactRead retained).name.thenMap (Russell.decoded.reindexFamilyMap domain.codeAt).value =
      point.shown.thenMap (Russell.decoded.reindexFamilyMap point.fieldCode).value := by
  let selected := domain.member source site exactRead retained
  let obtained := point.displayedMember
  let ahead := (Russell.decoded.reindexFamilyMap domain.codeAt).value
  let earlier := (Russell.decoded.reindexFamilyMap point.fieldCode).value
  let fromAhead := (Russell.decoded.reindexFamilyMap (site.thenMap domain.codeAt)).value
  let fromEarlier := (Russell.decoded.reindexFamilyMap (point.displaySite.thenMap point.fieldCode)).value
  let alongAhead := (SignatureLexical.decodedMap site domain.codeAt).value
  let alongEarlier := (SignatureLexical.decodedMap point.displaySite point.fieldCode).value
  change selected.term.name.thenMap (alongAhead.thenMap ahead) = point.shown.thenMap earlier
  have first : selected.term.name.thenMap (alongAhead.thenMap ahead) = selected.term.name.thenMap fromAhead :=
    congrArg selected.term.name.thenMap (decodedMap_universal site domain.codeAt)
  have same : selected.term.name.thenMap fromAhead = obtained.term.name.thenMap fromEarlier :=
    castMember_universal (code_matches domain source site exactRead retained).symm obtained
  have next : obtained.term.name.thenMap fromEarlier = obtained.term.name.thenMap (alongEarlier.thenMap earlier) :=
    (congrArg obtained.term.name.thenMap (decodedMap_universal point.displaySite point.fieldCode)).symm
  have final : obtained.term.name.thenMap alongEarlier = point.shown :=
    Map.equal_of_apply_eq fun q =>
      SignatureLexical.member_reads point.displaySite point.fieldCode point.shown (fun _ => rfl) q
  exact first.trans (same.trans (next.trans (congrArg (fun name => name.thenMap earlier) final)))

/-- Reuse the declared point when its retained base predicate matches.
The option branch is independent of the proof of the instantiated
codomain and takes no displayed member as an input. -/
def run : Option (domain.Lift site) := by
  classical
  exact if retained : domain.Matches (point := point) site then some (domain.lift source site exactRead retained) else none

theorem run_replays (retained : domain.Matches (point := point) site) :
    domain.run source site exactRead = some (domain.lift source site exactRead retained) := by
  unfold run
  rw [dite_eq_left retained]

theorem run_iff : (domain.run source site exactRead).isSome ↔ domain.Matches (point := point) site := by
  classical
  by_cases retained : domain.Matches (point := point) site
  · rw [run_replays domain source site exactRead retained]
    exact ⟨fun _ => retained, fun _ => rfl⟩
  · unfold run
    rw [dite_eq_right retained]
    constructor
    · intro impossible
      cases impossible
    · intro proof
      exact False.elim (retained proof)

section Reader

variable {scope : Scope.{u}} {over : Map P scope.total} {domainCode : Term scope.total russellUniverse.{u}}
  {token : RawTerm} (tokenRead : RawTerm.code host scope token = some domainCode)

def read (other : OtherCodes host) (locals : Locals host over)
    (value : ValueOver (.decoded domainCode) over D) : Option (Domain (D := D) domainCode over) :=
  (evaluatedCode other locals tokenRead).map (ofValue value)

theorem read_replays (other : OtherCodes host) (locals : Locals host over)
    (value : ValueOver (.decoded domainCode) over D)
    (witness : CodeWitness (over.thenMap domainCode.name))
    (selected : evaluatedCode other locals tokenRead = some witness) :
    read tokenRead other locals value = some (ofValue value witness) := by
  unfold read
  rw [selected]
  rfl

/-- The displayed shape here is the actual atomic premise of the
recursive declaration compiler, with its selected Russell code. -/
theorem compiler_domain (other : OtherCodes host) (locals : Locals host over)
    (value : ValueOver (.decoded domainCode) over D) :
    decoded other locals tokenRead value = (read tokenRead other locals value).map
      (fun selected => Formed.small (Russell.decodeFibrant selected.codeAt)) := by
  unfold decoded read
  cases evaluatedCode other locals tokenRead <;> rfl

/-- Recover the domain and chosen code of a positive product directly
from the recursive compiler's actual argument coordinate. -/
def readPositive {Q : Context.{u}} {body : TypeForm (Russell.decodeFibrant domainCode.name).family.total}
    (other : OtherCodes host) (locals : Locals host over)
    (value : ValueOver (.inductiveProduct domainCode body) over Q) :
    Option (Domain (D := (PositiveData.ordinary (Term.named value.value)).family.total) domainCode over) :=
  read tokenRead other locals (Rules.ordinaryArgument value)

end Reader

end Domain

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedMixedArgument
