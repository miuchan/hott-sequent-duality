import CubicalSignatureKaposiKovacsDisplayedVaryingJ
import CubicalSignatureKaposiKovacsDisplayedCodeWeakening

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedVaryingJ

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (CodeWitness CheckedCode)
open SignatureKaposiKovacsDisplayedInfinitaryCodes (abstractWitness abstractWitness_apply)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open SignatureKaposiKovacsDisplayedCodeWeakening (recheck)

universe u

noncomputable section

def promoteWitness {P : Context.{u}} {code : Map P russellUniverse.{u}} (witness : CodeWitness code) :
    Map P (universalPredicates.{u}).family.total :=
  witness.predicate.thenMap (promote witness.code).value

def universalBody {P : Context.{u}} (code : Map P russellUniverse.{u})
    (values : Map P (universalPredicates.{u}).family.total)
    (names : values.thenMap (universalPredicates.{u}).family.projection = code) :
    Map (Russell.decodeFibrant code).family.total russellUniverse.{u} :=
  let decode := Russell.decodeFibrant code
  evaluateUniversal (decode.family.projection.thenMap values) (Russell.decoded.reindexFamilyMap code).value
    (congrArg decode.family.projection.thenMap names.symm)

private theorem witness_apply_equal {P E : Context.{u}} {code : Map P russellUniverse.{u}} (witness : CodeWitness code)
    (parameter : Map E P) {before after : Map E Russell.decoded.{u}.total} (members : before = after)
    (firstFits : before.thenMap Russell.decoded.projection = parameter.thenMap code)
    (nextFits : after.thenMap Russell.decoded.projection = parameter.thenMap code) :
    witness.apply parameter before firstFits = witness.apply parameter after nextFits := by
  subst after
  rfl

theorem evaluate_universal_agrees {E : Context.{u}} {before after : Map E (universalPredicates.{u}).family.total}
    {first next : Map E Russell.decoded.{u}.total} (predicate : before = after) (member : first = next)
    (firstFits : first.thenMap Russell.decoded.projection = before.thenMap (universalPredicates.{u}).family.projection)
    (nextFits : next.thenMap Russell.decoded.projection = after.thenMap (universalPredicates.{u}).family.projection) :
    evaluateUniversal before first firstFits = evaluateUniversal after next nextFits := by
  subst after
  subst next
  rfl

/-- The abstracted witness still evaluates to the specified universal
predicate at the actual decoded member in every parameter context. -/
theorem apply_universal_body {P E : Context.{u}} (code : Map P russellUniverse.{u})
    (values : Map P (universalPredicates.{u}).family.total)
    (names : values.thenMap (universalPredicates.{u}).family.projection = code)
    (parameter : Map E P) (member : Map E Russell.decoded.{u}.total)
    (fits : member.thenMap Russell.decoded.projection = parameter.thenMap code) :
    (abstractWitness code (universalBody code values names)).apply parameter member fits =
      evaluateUniversal (parameter.thenMap values) member (fits.trans (congrArg parameter.thenMap names.symm)) := by
  let decode := Russell.decodeFibrant code
  let localMember := liftMap (Russell.decoded.reindexLift code) parameter member
    (fun entry => congrArg (fun name => name.apply entry) fits)
  have atParameter : localMember.thenMap decode.family.projection = parameter := Map.equal_of_apply_eq fun entry => rfl
  have original : localMember.thenMap (Russell.decoded.reindexFamilyMap code).value = member :=
    Map.equal_of_apply_eq fun entry => (Russell.decoded.reindexLift code).lift_value
      (parameter.apply entry) (member.apply entry) (congrArg (fun name => name.apply entry) fits)
  let witness := abstractWitness code (universalBody code values names)
  refine (witness_apply_equal witness parameter original.symm _ _).trans
    ((abstractWitness_apply code (universalBody code values names) parameter localMember atParameter).trans ?_)
  let beforeValue := (localMember.thenMap decode.family.projection).thenMap values
  let beforeMember := localMember.thenMap (Russell.decoded.reindexFamilyMap code).value
  have beforeFits : beforeMember.thenMap Russell.decoded.projection =
      beforeValue.thenMap (universalPredicates.{u}).family.projection :=
    congrArg (localMember.thenMap decode.family.projection).thenMap names.symm
  have parameterValues : beforeValue = parameter.thenMap values :=
    congrArg (fun map => map.thenMap values) atParameter
  have evaluates : localMember.thenMap (universalBody code values names) =
      evaluateUniversal beforeValue beforeMember beforeFits := Map.equal_of_apply_eq fun _ => rfl
  exact evaluates.trans (evaluate_universal_agrees parameterValues original beforeFits
    (fits.trans (congrArg parameter.thenMap names.symm)))

/-- A rechecked code retains its universal predicate, including its
original selected representation, along the actual displayed map. -/
theorem promoted_recheck {host : Host.{u}} {scope next : Scope.{u}} {P Q : Context.{u}}
    {before : Map P scope.total} {after : Map Q next.total}
    (native : Map next.total scope.total) (shown : Map Q P)
    (square : shown.thenMap before = after.thenMap native) {source written : RawTerm}
    (previous : CheckedCode host before source) (checked : CheckedCode host after written)
    (found : recheck native shown square previous written = some checked) :
    promoteWitness checked.witness = shown.thenMap (promoteWitness previous.witness) := by
  classical
  unfold recheck at found
  split at found
  · cases found
  · split at found
    · cases Option.some.inj found
      rfl
    · cases found


end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedVaryingJ
