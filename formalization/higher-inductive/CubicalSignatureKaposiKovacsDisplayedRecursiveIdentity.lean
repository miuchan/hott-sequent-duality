import CubicalSignatureKaposiKovacsDisplayedRecursiveArgumentGeometry
import CubicalSignatureKaposiKovacsDisplayedSmallIdentity

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedRecursiveArgument

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term MemberAt)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open SignatureKaposiKovacsDisplayedMixedArgument (Domain)
open SignatureKaposiKovacsDisplayedSmallIdentity

universe u

noncomputable section

variable {host : Host.{u}} {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total}
  {source written : RawTerm} (domain : CheckedCode host over source)
  (reading : Reading host over written)

/-- The requested identity domain uses the same decoded type and
chosen predicate as an ordinary positive argument. -/
def identityDomain : Domain (D := (relativeAmbient over domain.code).family.total) domain.code over :=
  ⟨(relativeAmbient over domain.code).family.projection,
    ((ambient domain.code).family.reindexFamilyMap over).value, rfl, domain.witness⟩

theorem nativeIdentityArgument (code : Term scope.total russellUniverse.{u}) (member : MemberAt code.name) :
    (SignatureLargeApplication.decodedArgument (Map.identityMap scope.total) code member).name = member.term.name := by
  apply Map.equal_of_apply_eq
  intro d point
  let value := member.term.name.apply point
  let name := SignatureLexical.decodedMap (Map.identityMap scope.total) code.name
  have agree : (Russell.decodeFibrant code.name).family.reindex (Map.identityMap scope.total) =
      (Russell.decodeFibrant code.name).family :=
    (Russell.decodeFibrant code.name).family.reindex_identity
  exact Sigma.ext (name.over value) ((Russell.decodeFibrant code.name).family.realizedMap_value _ agree value)

variable {domain reading} (selected : Source reading domain.code (Map.identityMap scope.total))

theorem identity_site_reads :
    (memberInPrefix over domain.code selected.member).thenMap (identityDomain domain).ordinary =
      over.thenMap selected.argument.name :=
  (Map.equal_of_apply_eq fun point => memberInPrefix_original over domain.code selected.member point).trans
    (congrArg over.thenMap (nativeIdentityArgument domain.code selected.member).symm)

private theorem selected_reads :
    (RawTerm.elaborate host scope written).bind (host.atMember domain.code) = some selected.member := by
  unfold Host.atMember
  rw [reading.checked, Option.bind_some]
  rw [reading.erases]
  exact selected.converted

/-- Compare the actual host conversion and the chosen predicate,
then transport the retained displayed member to the exact identity
endpoint required by the annotated code. -/
def tryLiftAt (domain : CheckedCode host over source) (reading : Reading host over written) :
    Option (LiftedMember over domain.code domain.witness host written) :=
  match Source.check reading domain.code (Map.identityMap scope.total) with
  | none => none
  | some selected =>
    let site := memberInPrefix over domain.code selected.member
    match runLift (identityDomain domain) selected site (identity_site_reads selected) with
    | none => none
    | some displayed => some ⟨selected.member, selected_reads selected, displayed.name, displayed.over⟩

theorem tryLiftAt_accepts (same : Matches (reading := reading) (identityDomain domain)
    (memberInPrefix over domain.code selected.member)) : (tryLiftAt domain reading).isSome := by
  unfold tryLiftAt
  rw [Source.check_exact selected]
  dsimp only
  rw [run_lift_exact _ _ _ _ same]
  rfl

/-- Instantiate the requested displayed predicate at the actual
converted native member. This is the type compared during fibrewise
transport, including when the two predicates use different bases. -/
abbrev expectedDisplayedCode := (memberInPrefix over domain.code selected.member).thenMap
  (identityDomain domain).codeAt

/-- Transport the actual displayed member along equality of its
instantiated Russell code. Its underlying native reading is still the
host-converted lexical term. -/
def liftAtByCode (equal : reading.displayedCode = expectedDisplayedCode selected) :
    LiftedMember over domain.code domain.witness host written := by
  let site := memberInPrefix over domain.code selected.member
  let member : MemberAt (expectedDisplayedCode selected) := cast (congrArg MemberAt equal) reading.displayedMember
  let cartesian := SignatureLexical.decodedMap site (identityDomain domain).codeAt
  refine ⟨selected.member, selected_reads selected, member.term.name.thenMap cartesian.value, ?_⟩
  exact Map.equal_of_apply_eq fun point =>
    (cartesian.over (member.term.name.apply point)).trans
      (congrArg site.apply (member.atParameter point))

def tryLiftAtByCode (domain : CheckedCode host over source) (reading : Reading host over written) :
    Option (LiftedMember over domain.code domain.witness host written) := by
  classical
  exact match Source.check reading domain.code (Map.identityMap scope.total) with
  | none => none
  | some selected =>
    if equal : reading.displayedCode = expectedDisplayedCode selected then
      some (liftAtByCode selected equal)
    else none

theorem try_lift_at_by_code_exact (equal : reading.displayedCode = expectedDisplayedCode selected) :
    tryLiftAtByCode domain reading = some (liftAtByCode selected equal) := by
  classical
  unfold tryLiftAtByCode
  rw [Source.check_exact selected]
  dsimp only
  exact dite_eq_left equal

def tryLiftAtCompatible (domain : CheckedCode host over source) (reading : Reading host over written) :
    Option (LiftedMember over domain.code domain.witness host written) :=
  (tryLiftAt domain reading).orElse fun _ => tryLiftAtByCode domain reading

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedRecursiveArgument
