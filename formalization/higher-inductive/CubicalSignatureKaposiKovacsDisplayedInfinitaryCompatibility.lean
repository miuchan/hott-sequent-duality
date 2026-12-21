import CubicalSignatureKaposiKovacsDisplayedProductOrigin
import CubicalSignatureKaposiKovacsDeclarativeProvenance

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedInfinitaryCodes

open SignatureIdentityCompiler (Context)
open SignatureSurface (MemberAt)
open SignatureExternalProducts (Argument)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDeclarativeProvenance (Derives elaborate_iff)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode)
open SignatureKaposiKovacsDisplayedExternal (retain smallProduct)

universe u

namespace ProductOrigin

variable {host : Host.{u}} {origin : ProductOrigin host}

/-- A successful original argument read names the actual host argument
    in the original external base. Its transported presentation is exact. -/
theorem originalArgument_eq_some_iff {token : Nat} {argument : Argument origin.domain} :
    originalArgument origin token = some argument ↔
      host.external.term origin.scope.base token = some ⟨origin.domain, argument⟩ := by
  classical
  constructor
  · intro read
    unfold originalArgument at read
    cases actual : host.external.term origin.scope.base token with
    | none =>
      rw [actual] at read
      cases read
    | some candidate =>
      obtain ⟨domain, selected⟩ := candidate
      rw [actual] at read
      dsimp only at read
      by_cases same : domain = origin.domain
      · subst domain
        rw [dite_eq_left rfl] at read
        cases Option.some.inj read
        rfl
      · rw [dite_eq_right same] at read
        cases read
  · exact originalArgument_reads origin argument

variable {current : Scope.{u}} {E : Context.{u}} {over : Map E current.total} {source : RawTerm}

/-- Exact acceptance of a displayed cut along an original product. The
    entire reconstructed result is indexed by the independently derived
    native member and the two exact alignments at the selected argument. -/
theorem Selection.readApplication_eq_some_iff (input : Selection origin over source) {token : Nat}
    {selected : Reading host over (.infinitaryApply source token)} :
    input.readApplication token = some selected ↔
      ∃ (argument : Argument origin.domain)
        (native : Map current.total russellUniverse.{u}) (member : MemberAt native)
        (typed : Derives host current (.infinitaryApply source token) (.core (.member native member)))
        (aligned : input.resultName argument = over.thenMap native)
        (agrees : input.bodyValue argument = (input.resultDomain argument member aligned).universal),
        host.external.term origin.scope.base token = some ⟨origin.domain, argument⟩ ∧
          selected = input.result argument member aligned (elaborate_iff.mpr typed) agrees := by
  classical
  constructor
  · intro found
    unfold Selection.readApplication at found
    cases argumentAt : originalArgument origin token with
    | none =>
      rw [argumentAt] at found
      cases found
    | some argument =>
      rw [argumentAt] at found
      dsimp only at found
      split at found
      · rename_i native member accepted
        by_cases aligned : input.resultName argument = over.thenMap native
        · rw [dite_eq_left aligned] at found
          by_cases agrees : input.bodyValue argument = (input.resultDomain argument member aligned).universal
          · rw [dite_eq_left agrees] at found
            exact ⟨argument, native, member, elaborate_iff.mp accepted, aligned, agrees,
              originalArgument_eq_some_iff.mp argumentAt, (Option.some.inj found).symm⟩
          · rw [dite_eq_right agrees] at found
            cases found
        · rw [dite_eq_right aligned] at found
          cases found
      · cases found
  · rintro ⟨argument, native, member, typed, aligned, agrees, argumentRead, rfl⟩
    exact input.readApplication_replays argument argumentRead member (elaborate_iff.mpr typed) aligned agrees

end ProductOrigin

section Canonical

variable {host : Host.{u}} {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total}
  {functionSource : RawTerm} (readBody : HistoricalBodyReader host over) (function : Reading host over functionSource)

/-- The current-head route succeeds precisely on its actual formation,
    registered head, argument, and selected displayed function code.
    The result is the original canonical cut at those premises. -/
theorem readCanonicalInfinitaryApplyFrom_eq_some_iff (product : ProductSource) (token : Nat)
    {selected : Reading host over (.infinitaryApply functionSource token)} :
    readCanonicalInfinitaryApplyFrom readBody function product token = some selected ↔
      ∃ (domain : Fibrant.{u+1,u} scope.base)
        (body : CheckedCode host (scope := scope.underExternal domain) (retain scope domain over).value product.body)
        (formed : (sourceCode (scope := scope) domain body.code).name = function.ordinaryCode)
        (head : host.smallProduct scope.total function.ordinaryCode = some ⟨smallProduct (scope := scope) (domain := domain) body.code, formed⟩)
        (argument : Argument domain) (argumentRead : host.external.term scope.base token = some ⟨domain, argument⟩)
        (shown : functionDisplayMatches function domain body.code body.witness formed),
        host.external.type scope.base product.domainToken = some domain ∧ readBody domain product.body = some body ∧
          selected = applyCanonical function domain body.code body.witness formed argument argumentRead head shown := by
  classical
  constructor
  · intro found
    unfold readCanonicalInfinitaryApplyFrom at found
    obtain ⟨external, _, pending⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨body, bodyRead, pending⟩ := Option.bind_eq_some_iff.mp pending
    dsimp only at pending
    by_cases formed : (sourceCode (scope := scope) external.val body.code).name = function.ordinaryCode
    · rw (config := { transparency := .default }) [dite_eq_left formed] at pending
      by_cases head : host.smallProduct scope.total function.ordinaryCode =
          some ⟨smallProduct (scope := scope) (domain := external.val) body.code, formed⟩
      · rw (config := { transparency := .default }) [dite_eq_left head] at pending
        obtain ⟨argument, _, selectedAt⟩ := Option.bind_eq_some_iff.mp pending
        obtain ⟨value, argumentRead⟩ := argument
        by_cases shown : functionDisplayMatches function external.val body.code body.witness formed
        · rw (config := { transparency := .default }) [dite_eq_left shown] at selectedAt
          exact ⟨external.val, body, formed, head, value, argumentRead, shown, external.property, bodyRead,
            (Option.some.inj selectedAt).symm⟩
        · rw (config := { transparency := .default }) [dite_eq_right shown] at selectedAt
          cases selectedAt
      · rw (config := { transparency := .default }) [dite_eq_right head] at pending
        cases pending
    · rw (config := { transparency := .default }) [dite_eq_right formed] at pending
      cases pending
  · rintro ⟨domain, body, formed, head, argument, argumentRead, shown, domainRead, bodyRead, rfl⟩
    exact readCanonicalInfinitaryApplyFrom_replays readBody function product token domainRead bodyRead formed head
      argument argumentRead shown

end Canonical

end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedInfinitaryCodes
