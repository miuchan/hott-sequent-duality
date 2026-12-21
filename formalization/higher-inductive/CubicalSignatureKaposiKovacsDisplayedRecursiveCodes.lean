import CubicalSignatureKaposiKovacsDisplayedInfinitaryCodes
import CubicalSignatureKaposiKovacsDisplayedCodeIdentityCompiler
import CubicalSignatureKaposiKovacsDisplayedSmallIdentity

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedRecursiveCodes

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax
open SignatureKaposiKovacsDisplayedExternal (arguments retain)
open SignatureKaposiKovacsDisplayedLocalCodes (Locals CheckedCode ScopeWeakening)
open SignatureKaposiKovacsDisplayedLocalCompiler (OtherCodes noOtherCodes)
open SignatureKaposiKovacsDisplayedInfinitaryCodes (compile)
open SignatureKaposiKovacsDisplayedSmallIdentity (LiftedMember memberIdentityChecked)

universe u

variable {host : Host.{u}} {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total}

/-- Lift the actual lexical predicate table along the pullback of the
external domain. The original signature variables keep their indices. -/
noncomputable def enter (domain : Fibrant.{u+1,u} scope.base) (locals : Locals host over) :
    Locals host (scope := scope.underExternal domain) (retain scope domain over).value :=
  locals.weaken (ScopeWeakening.external scope domain) (arguments scope domain over).family.projection
    (Map.equal_of_apply_eq (fun point => ((retain scope domain over).over point).symm))

abbrev MemberReads (host : Host.{u}) :=
  ∀ {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total},
    Locals host over → {source : RawTerm} → (domain : CheckedCode host over source) →
    (written : RawTerm) → Option (LiftedMember over domain.code domain.witness host written)

def noMemberReads : MemberReads host := fun {_ _ _} _ {_} _ _ => none

/-- Recursively compute code witnesses. Small external products
enter their actual external scope. Member identities first read
their annotated domain recursively, then construct the displayed
code from the two member readings at that same domain. -/
noncomputable def readWithMembers (other : OtherCodes host) (members : MemberReads host) :
    ∀ {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total}, Locals host over →
      (written : RawTerm) → Option (CheckedCode host over written)
    | _, _, _, locals, .variable index => locals index
    | scope, _, over, locals, .infinitaryProduct token body =>
      match found : host.external.type scope.base token with
      | none => none
      | some domain =>
        (readWithMembers other members (enter domain locals) body).map (compile over found)
    | _, _, _, locals, .memberIdentity type first next => do
      let domain ← readWithMembers other members locals type
      let lower ← members locals domain first
      let upper ← members locals domain next
      return memberIdentityChecked domain lower upper
    | _, _, _, locals, terminal => other locals terminal
termination_by structural _scope _P _over _locals written => written

noncomputable def read (other : OtherCodes host) : OtherCodes host := readWithMembers other noMemberReads

theorem member_identity_iff (other : OtherCodes host) (members : MemberReads host)
    (locals : Locals host over) {type first next : RawTerm}
    (checked : CheckedCode host over (.memberIdentity type first next)) :
    readWithMembers other members locals (.memberIdentity type first next) = some checked ↔
      ∃ domain, readWithMembers other members locals type = some domain ∧
        ∃ lower upper, members locals domain first = some lower ∧
          members locals domain next = some upper ∧ memberIdentityChecked domain lower upper = checked := by
  simp only [readWithMembers, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq]
  exact ⟨fun ⟨domain, typeRead, lower, firstRead, upper, nextRead, same⟩ =>
    ⟨domain, typeRead, lower, upper, firstRead, nextRead, same⟩,
    fun ⟨domain, typeRead, lower, upper, firstRead, nextRead, same⟩ =>
    ⟨domain, typeRead, lower, firstRead, upper, nextRead, same⟩⟩

theorem product_exact (other : OtherCodes host) (locals : Locals host over) {domain : Fibrant.{u+1,u} scope.base}
    {token : Nat} {body : RawTerm} (found : host.external.type scope.base token = some domain) :
    read other locals (.infinitaryProduct token body) =
      (read other (enter domain locals) body).map (compile over found) := by
  rw (config := { transparency := .default }) [read, readWithMembers]
  split
  · rename_i missing
    rw [found] at missing
    contradiction
  · rename_i actual success
    have same := Option.some.inj (success.symm.trans found)
    subst actual
    rfl

theorem product_iff (other : OtherCodes host) (locals : Locals host over) {domain : Fibrant.{u+1,u} scope.base}
    {token : Nat} {body : RawTerm} (found : host.external.type scope.base token = some domain)
    (checked : CheckedCode host over (.infinitaryProduct token body)) :
    read other locals (.infinitaryProduct token body) = some checked ↔
      ∃ result, read other (enter domain locals) body = some result ∧ compile over found result = checked := by
  rw [product_exact other locals found]
  exact Option.map_eq_some_iff

theorem enter_lookup (domain : Fibrant.{u+1,u} scope.base) (locals : Locals host over) (index : Nat) :
    (enter domain locals index).isSome = (locals index).isSome := by
  have square : (arguments scope domain over).family.projection.thenMap over =
      (retain scope domain over).value.thenMap (ScopeWeakening.external scope domain).map :=
    Map.equal_of_apply_eq fun point => ((retain scope domain over).over point).symm
  have exactRead := locals.weaken_lookup (ScopeWeakening.external scope domain) (arguments scope domain over).family.projection
    (nextOver := (retain scope domain over).value) square index
  have status := congrArg Option.isSome exactRead
  rw [Option.isSome_map] at status
  exact status

end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedRecursiveCodes
