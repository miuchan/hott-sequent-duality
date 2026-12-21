import CubicalSignatureKaposiKovacsDisplayedLocalCodes
import CubicalPresheafPiBaseChange

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedLocalCodes.CodeWitness

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsDisplayedRules (predicatesFor)
open SignatureLargeFormations (Formed)

universe u

variable {P X : Context.{u}} {actual : Map P russellUniverse.{u}} (witness : CodeWitness actual)
  (codes : Map X russellUniverse.{u}) (parameter : Map P X)
  (aligned : parameter.thenMap codes = actual)

private abbrev domain := Russell.decodeFibrant codes

private abbrev argumentMap := (domain codes).family.reindexFamilyMap parameter

private noncomputable abbrev universeBody := Formed.universeFamily (domain codes).family.total

private noncomputable abbrev bodyMap :=
  (universeBody codes).family.reindexFamilyMap (argumentMap codes parameter).value

private def readArgument : Map ((domain codes).reindex parameter).family.total Russell.decoded.{u}.total :=
  (argumentMap codes parameter).value.thenMap (Russell.decoded.reindexFamilyMap codes).value

include aligned in
private theorem argument_over :
    (readArgument codes parameter).thenMap Russell.decoded.projection =
      (((domain codes).reindex parameter).family.projection.thenMap actual) :=
  congrArg ((domain codes).reindex parameter).family.projection.thenMap aligned

/-- Evaluate the existing predicate on the actual members of the
reindexed code. The original witness is used at that member and
parameter, with its full fibre rather than only a boundary value. -/
noncomputable def rebaseBody : Map ((domain codes).reindex parameter).family.total russellUniverse.{u} :=
  witness.apply ((domain codes).reindex parameter).family.projection (readArgument codes parameter)
    (argument_over codes parameter aligned)

private noncomputable def body :
    Map ((domain codes).reindex parameter).family.total ((universeBody codes).reindex (argumentMap codes parameter).value).family.total where
  apply member := ⟨member, (rebaseBody witness codes parameter aligned).apply member⟩
  natural member sub := Sigma.ext rfl (heq_of_eq ((rebaseBody witness codes parameter aligned).natural member sub))

private noncomputable def localPredicate :=
  DependentProduct.abstract
    (a := ((domain codes).reindex parameter).family.projection)
    (b := ((universeBody codes).reindex (argumentMap codes parameter).value).family.projection)
    (body witness codes parameter aligned) (fun _ => rfl)

private noncomputable def comparison :=
  DependentProduct.productMap (argumentMap codes parameter) (bodyMap codes parameter)
    ((domain codes).family.reindexLift parameter)

/-- Express the given predicate as a term in the chosen universe
predicate family at the indicated parameter map. Dependent abstraction
and its Cartesian product comparison produce the term. -/
noncomputable def rebase : Map P (predicatesFor codes).family.total :=
  (localPredicate witness codes parameter aligned).thenMap (comparison codes parameter).value

theorem rebase_at : (rebase witness codes parameter aligned).thenMap (predicatesFor codes).family.projection = parameter :=
  Map.equal_of_apply_eq fun point => (comparison codes parameter).over ((localPredicate witness codes parameter aligned).apply point)

/-- Evaluating the rebased predicate on any actual pulled argument
returns exactly the old code evaluated at that argument. -/
theorem rebase_evaluates {d : Nat} (member : ((domain codes).reindex parameter).family.total.At d)
    (atArgument : (domain codes).family.projection.apply ((argumentMap codes parameter).value.apply member) =
      ((rebase witness codes parameter aligned).apply member.1).1) :
    (DependentProduct.evaluate ((rebase witness codes parameter aligned).apply member.1)
      ((argumentMap codes parameter).value.apply member) atArgument).2 =
      (rebaseBody witness codes parameter aligned).apply member := by
  have read := DependentProduct.productMap_evaluate (argumentMap codes parameter) (bodyMap codes parameter)
    ((domain codes).family.reindexLift parameter) ((localPredicate witness codes parameter aligned).apply member.1)
    member rfl atArgument
  exact congrArg Sigma.snd read.symm

end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedLocalCodes.CodeWitness
