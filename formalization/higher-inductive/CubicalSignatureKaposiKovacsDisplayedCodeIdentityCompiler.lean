import CubicalSignatureKaposiKovacsDisplayedCodeRebase
import CubicalSignatureKaposiKovacsDisplayedLocalCompiler
import CubicalSignatureKaposiKovacsDisplayedRelativeIdentity

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedCodeIdentityCompiler

open SignatureIdentityCompiler (Context CodeIdentity)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax
open SignatureKaposiKovacsDisplayedRules (predicatesFor Endpoints displayedIdentity)
open SignatureKaposiKovacsDisplayedRelativeIdentity (relativePath endpoint_exact liftProof proofProjection liftProof_exact)
open SignatureKaposiKovacsDisplayedLocalCompiler (OtherCodes CodeIdentities evaluatedCode)
open SignatureKaposiKovacsDisplayedLocalCodes (Locals CodeWitness)
open SignatureKaposiKovacsDisplayedProductRecursion (ValueOver)
open SignatureLargeFormations (Formed)

universe u

variable {host : Host.{u}} {scope : Scope.{u}} {P Q : Context.{u}} (over : Map P scope.total)
  (identity : CodeIdentity scope.total)

private noncomputable abbrev ambient := Formed.universeFamily scope.total

private noncomputable def codeName : Map (ambient (scope := scope)).family.total russellUniverse.{u} :=
  ⟨fun point => point.2, fun _ _ => rfl⟩

noncomputable def relativeCode : Map ((ambient (scope := scope)).reindex over).family.total russellUniverse.{u} :=
  ((ambient (scope := scope)).family.reindexFamilyMap over).value.thenMap codeName

noncomputable abbrev line :=
  relativePath over (ambient (scope := scope)) identity.line (fun _ => rfl)

def endpointCode (side : Bool) : Map scope.total russellUniverse.{u} :=
  if side then identity.next else identity.first

theorem endpoint_code (side : Bool) :
    ((line over identity).endpoint side).thenMap (relativeCode over) = over.thenMap (endpointCode identity side) := by
  apply Map.equal_of_apply_eq
  intro d point
  have old := endpoint_exact over (ambient (scope := scope)) identity.line (fun _ => rfl) side point
  cases side <;> exact congrArg codeName.apply old

variable (predicates : ∀ side, CodeWitness (over.thenMap (endpointCode identity side)))

/-- Recover both displayed endpoints of a code equality from the
existing predicate witnesses, rebased at the actual endpoint codes. -/
noncomputable def ends : Endpoints (line over identity) (predicatesFor (relativeCode over)) where
  lift side := (predicates side).rebase (relativeCode over) ((line over identity).endpoint side)
    (endpoint_code over identity side)
  projects side point := congrArg (fun map => map.apply point)
    ((predicates side).rebase_at (relativeCode over) ((line over identity).endpoint side)
      (endpoint_code over identity side))

section Values

variable (first next : Term scope.total russellUniverse.{u})

private abbrev chosen : CodeIdentity scope.total := ⟨first.name, next.name⟩

variable (value : ValueOver (.codeIdentity first next) over Q)

noncomputable def proof :
    Map Q (line over (chosen first next)).displayed.total :=
  liftProof over (ambient (scope := scope)) (chosen first next).line (fun _ => rfl)
    value.prior value.value (fun point => congrArg (fun map => map.apply point) value.agrees)

theorem proof_exact :
    (proof over first next value).thenMap
      (proofProjection over (ambient (scope := scope)) (chosen first next).line (fun _ => rfl)).value =
      value.value :=
  liftProof_exact over (ambient (scope := scope)) (chosen first next).line (fun _ => rfl)
    value.prior value.value (fun point => congrArg (fun map => map.apply point) value.agrees)

/-- Form the displayed family at the actual proof of a checked code
identity. No separate endpoint predicate or comparison is supplied. -/
noncomputable def display
    (left : CodeWitness (over.thenMap first.name)) (right : CodeWitness (over.thenMap next.name)) : Formed Q :=
  let witnesses : ∀ side, CodeWitness (over.thenMap (endpointCode (chosen first next) side))
    | false => left
    | true => right
  .large ((displayedIdentity (line over (chosen first next)) (predicatesFor (relativeCode over))
    (ends over (chosen first next) witnesses)).reindex (proof over first next value))

end Values

/-- Use actual original code readings and the same recursive term
reader as decoding. The output is the display of the checked path. -/
noncomputable def fromCodes (other : OtherCodes host) : CodeIdentities host :=
  fun {_ _ _ first next} readFirst readNext {_ _ over} locals value => do
    let left ← evaluatedCode other locals readFirst
    let right ← evaluatedCode other locals readNext
    return display over first next value left right

theorem fromCodes_iff (other : OtherCodes host) {first next : Term scope.total russellUniverse.{u}}
    {rawFirst rawNext : RawTerm} (readFirst : RawTerm.code host scope rawFirst = some first)
    (readNext : RawTerm.code host scope rawNext = some next)
    (locals : Locals host over) (value : ValueOver (.codeIdentity first next) over Q)
    (result : Formed Q) :
    fromCodes other readFirst readNext locals value = some result ↔
      ∃ left right, evaluatedCode other locals readFirst = some left ∧
        evaluatedCode other locals readNext = some right ∧ display over first next value left right = result := by
  simp only [fromCodes, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq]
  exact ⟨fun ⟨left, firstRead, right, nextRead, equals⟩ => ⟨left, right, firstRead, nextRead, equals⟩,
    fun ⟨left, right, firstRead, nextRead, equals⟩ => ⟨left, firstRead, right, nextRead, equals⟩⟩

theorem fromCodes_isSome (other : OtherCodes host) {first next : Term scope.total russellUniverse.{u}}
    {rawFirst rawNext : RawTerm} (readFirst : RawTerm.code host scope rawFirst = some first)
    (readNext : RawTerm.code host scope rawNext = some next)
    (locals : Locals host over) (value : ValueOver (.codeIdentity first next) over Q) :
    (fromCodes other readFirst readNext locals value).isSome =
      ((evaluatedCode other locals readFirst).isSome && (evaluatedCode other locals readNext).isSome) := by
  unfold fromCodes
  cases firstResult : evaluatedCode other locals readFirst <;> cases nextResult : evaluatedCode other locals readNext <;> rfl

end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedCodeIdentityCompiler
