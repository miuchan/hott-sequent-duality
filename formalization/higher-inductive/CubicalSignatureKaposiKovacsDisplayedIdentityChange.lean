import CubicalSignatureKaposiKovacsDisplayedPathPredicateChange

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedSmallIdentity

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode CodeWitness ScopeWeakening)
open SignatureKaposiKovacsDisplayedOlderPositive (PredicateAt)
open SignatureKaposiKovacsDisplayedRules (predicatesFor)
open SignatureSurface (Term MemberAt)

universe u

noncomputable section

private abbrev universeFamily : Fibrant.{u+1,u} russellUniverse.{u} :=
  ⟨Russell.decoded, Russell.decodedKan⟩

theorem weakened_predicate_at {host : Host.{u}} {scope next : Scope.{u}} {P Q E : Context.{u}}
    {before : Map P scope.total} {after : Map Q next.total} {slot : Nat}
    (code : CheckedCode host before (.variable slot)) (native : ScopeWeakening scope next) (display : Map Q P)
    (square : display.thenMap before = after.thenMap native.map) (atSite : Map E Q) :
    PredicateAt.ofWitness (code.weaken native display square).witness atSite =
      PredicateAt.ofWitness code.witness (atSite.thenMap display) := rfl

def predicateNativeName {E : Context.{u}} (select : PredicateAt E) : Map E russellUniverse.{u} :=
  select.name.thenMap ((predicatesFor select.code).family.projection.thenMap select.code)

theorem predicate_native_name {P E : Context.{u}} {code : Map P russellUniverse.{u}} (witness : CodeWitness code)
    (parameter : Map E P) : predicateNativeName (PredicateAt.ofWitness witness parameter) = parameter.thenMap code :=
  congrArg parameter.thenMap witness.over

variable {scope next : Scope.{u}} {P Q : Context.{u}}
  (before : Map P scope.total) (after : Map Q next.total)
  (beforeCode : Term scope.total russellUniverse.{u}) (afterCode : Term next.total russellUniverse.{u})
  (parameter : Map Q P)

abbrev beforeName := before.thenMap beforeCode.name
abbrev afterName := after.thenMap afterCode.name

variable (same : parameter.thenMap (beforeName before beforeCode) = afterName after afterCode)

include same

/-- Compare relative decoded families by equality of their selected
Russell names in the new displayed parameter context. -/
theorem relative_ambient_names :
    (relativeAmbient before beforeCode).reindex parameter = relativeAmbient after afterCode :=
  ((ambient beforeCode).reindex_compose before parameter).trans
    ((universeFamily.reindex_compose beforeCode.name (parameter.thenMap before)).trans
      ((congrArg Russell.decodeFibrant same).trans (universeFamily.reindex_compose afterCode.name after).symm))

abbrev relative_ambient_family := congrArg Fibrant.family (relative_ambient_names before after beforeCode afterCode parameter same)

def relative_ambient_map : FamilyMap (relativeAmbient after afterCode).family.projection
    (relativeAmbient before beforeCode).family.projection parameter :=
  (relativeAmbient before beforeCode).family.realizedMap parameter
    (relative_ambient_family before after beforeCode afterCode parameter same)

def relative_ambient_lift : (relative_ambient_map before after beforeCode afterCode parameter same).Lift :=
  (relativeAmbient before beforeCode).family.realizedLift parameter
    (relative_ambient_family before after beforeCode afterCode parameter same)

theorem relative_ambient_parameter : (relative_ambient_map before after beforeCode afterCode parameter same).value.thenMap
      (relativeAmbient before beforeCode).family.projection =
    (relativeAmbient after afterCode).family.projection.thenMap parameter :=
  Map.equal_of_apply_eq fun entry => (relative_ambient_map before after beforeCode afterCode parameter same).over entry

/-- The projected member retains its original universe element and
its complete fibre coordinate. -/
theorem ambient_member_exact : (relative_ambient_map before after beforeCode afterCode parameter same).value.thenMap
      (readRelativeMember before beforeCode) = readRelativeMember after afterCode := by
  apply Map.equal_of_apply_eq
  intro d entry
  let projection := relative_ambient_map before after beforeCode afterCode parameter same
  have parameterAt := projection.over entry
  have name := congrArg (fun name => name.apply entry.1) same
  have fibre := (relativeAmbient before beforeCode).family.realizedMap_value parameter
    (relative_ambient_family before after beforeCode afterCode parameter same) entry
  exact Sigma.ext ((congrArg (beforeName before beforeCode).apply parameterAt).trans name) fibre

theorem relative_named_predicate
    (beforeWitness : CodeWitness (beforeName before beforeCode)) (afterWitness : CodeWitness (afterName after afterCode))
    (samePredicate : PredicateAt.ofWitness beforeWitness parameter = PredicateAt.ofWitness afterWitness (Map.identityMap Q)) :
    (relativePredicate before beforeCode beforeWitness).reindex
      (relative_ambient_map before after beforeCode afterCode parameter same).value =
        relativePredicate after afterCode afterWitness :=
  relative_predicate_change beforeCode afterCode beforeWitness afterWitness parameter
    (relative_ambient_map before after beforeCode afterCode parameter same).value
    (relative_ambient_parameter before after beforeCode afterCode parameter same)
    (ambient_member_exact before after beforeCode afterCode parameter same) samePredicate

omit same in
/-- A relative member is determined by its displayed parameter and
the complete original member in the Russell universe. -/
theorem relative_member_ext {d : Nat} {x y : (relativeAmbient before beforeCode).family.total.At d}
    (parameterEq : x.1 = y.1)
    (memberEq : (readRelativeMember before beforeCode).apply x = (readRelativeMember before beforeCode).apply y) : x = y :=
  Sigma.ext parameterEq (Sigma.mk.inj memberEq).2

theorem member_in_prefix_change (left : MemberAt beforeCode.name) (right : MemberAt afterCode.name)
    (memberEq : (memberInPrefix after afterCode right).thenMap (readRelativeMember after afterCode) =
      (parameter.thenMap (memberInPrefix before beforeCode left)).thenMap (readRelativeMember before beforeCode)) :
    (memberInPrefix after afterCode right).thenMap (relative_ambient_map before after beforeCode afterCode parameter same).value =
      parameter.thenMap (memberInPrefix before beforeCode left) := by
  apply Map.equal_of_apply_eq
  intro d entry
  apply relative_member_ext before beforeCode
  · exact ((relative_ambient_map before after beforeCode afterCode parameter same).over
      ((memberInPrefix after afterCode right).apply entry)).trans
      ((congrArg parameter.apply (memberInPrefix_parameter after afterCode right entry)).trans
        (memberInPrefix_parameter before beforeCode left (parameter.apply entry)).symm)
  · exact (congrArg (fun name => name.apply ((memberInPrefix after afterCode right).apply entry))
      (ambient_member_exact before after beforeCode afterCode parameter same)).trans
      (congrArg (fun name => name.apply entry) memberEq)

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedSmallIdentity
