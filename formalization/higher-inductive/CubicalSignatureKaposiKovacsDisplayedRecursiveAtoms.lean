import CubicalSignatureKaposiKovacsDisplayedSmallIdentityReflexivity
import CubicalSignatureKaposiKovacsDisplayedRecursiveArgumentRuntime

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedRecursiveAtoms

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term MemberAt SectionAt)
open SignatureKaposiKovacsSyntax (Scope Host RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode)
open SignatureKaposiKovacsDisplayedSmallIdentity
open SignatureKaposiKovacsDisplayedSmallIdentityReflexivity
open SignatureKaposiKovacsDisplayedRelativeIdentity (proofProjection proofLifter)
open SignatureKaposiKovacsDisplayedRules (overLine memberProof)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open SignatureKaposiKovacsDisplayedOlderPositive (PredicateAt)
open SignatureKaposiKovacsDisplayedMixedArgument (Domain)
open SignatureKaposiKovacsDisplayedExternal (liftMap)
open SignatureLargeApplication (decodedArgument)

universe u

noncomputable section

private theorem decoded_identity {X : Context.{u}} (code : Map X russellUniverse.{u}) :
    (SignatureLexical.decodedMap (Map.identityMap X) code).value =
      Map.identityMap (Russell.decodeFibrant code).family.total := by
  apply Map.equal_of_apply_eq
  intro d point
  let family := (Russell.decodeFibrant code).family
  let map := SignatureLexical.decodedMap (Map.identityMap X) code
  exact Sigma.ext (map.over point) (family.realizedMap_value (Map.identityMap X) family.reindex_identity point)

def castTotal {X : Context.{u}} {A B : Fibrant.{u+1,u} X} (same : A = B) :
    Map A.family.total B.family.total := same ▸ Map.identityMap A.family.total

theorem cast_section_name {X : Context.{u}} {A B : Fibrant.{u+1,u} X} (same : A = B) (term : SectionAt A) :
    (cast (congrArg SectionAt same) term).term.name = term.term.name.thenMap (castTotal same) := by
  cases same
  rfl

theorem cast_reindex {X Y : Context.{u}} (change : Map Y X) {A B : Fibrant.{u+1,u} X}
    {A' : Fibrant.{u+1,u} Y} (equal : A' = A.reindex change) (same : A = B) :
    (castTotal (equal.trans (congrArg (fun family => family.reindex change) same))).thenMap
        (B.family.reindexFamilyMap change).value =
      (castTotal equal).thenMap ((A.family.reindexFamilyMap change).value.thenMap (castTotal same)) := by
  cases equal
  cases same
  rfl

private theorem realized_cast {X Y : Context.{u}} (change : Map Y X) (A : Fibrant.{u+1,u} X)
    {B : Fibrant.{u+1,u} Y} (equal : B = A.reindex change) :
    (castTotal equal).thenMap (A.family.reindexFamilyMap change).value =
      (A.family.realizedMap change (congrArg Fibrant.family equal.symm)).value := by
  cases equal
  rfl

theorem decoded_cast {X Y : Context.{u}} (change : Map Y X) (code : Map X russellUniverse.{u}) :
    (castTotal (((⟨Russell.decoded, Russell.decodedKan⟩ : Fibrant.{u+1,u} russellUniverse.{u}).reindex_compose
      code change).symm)).thenMap ((Russell.decodeFibrant code).family.reindexFamilyMap change).value =
      (SignatureLexical.decodedMap change code).value :=
  realized_cast change (Russell.decodeFibrant code) _

variable {host : Host.{u}} {scope : Scope.{u}} {E : Context.{u}} {over : Map E scope.total}
  {source point : RawTerm} (domain : CheckedCode host over source)
  (selected : LiftedMember over domain.code domain.witness host point)

private abbrev proofCode := nativeCode domain selected selected

private def localMember : MemberAt (over.thenMap (proofCode domain selected).name) :=
  let proof := nativeProof domain selected
  SignatureLexical.member over (proofCode domain selected).name (over.thenMap proof.term.name)
    (fun atBase => proof.atParameter (over.apply atBase))

private theorem local_member_reads :
    (localMember domain selected).term.name.thenMap (SignatureLexical.decodedMap over (proofCode domain selected).name).value =
      over.thenMap (nativeProof domain selected).term.name :=
  Map.equal_of_apply_eq fun point => SignatureLexical.member_reads over (proofCode domain selected).name
    (over.thenMap (nativeProof domain selected).term.name) (fun atBase => (nativeProof domain selected).atParameter (over.apply atBase)) point

private theorem local_original_proof :
    (localMember domain selected).term.name.thenMap (originalProof domain selected selected) =
      over.thenMap (memberProof (meaning domain selected) (nativeProof domain selected)) := by
  let actual := meaning domain selected
  have compare : originalProof domain selected selected =
      (SignatureLexical.decodedMap over actual.code).value.thenMap
        ((castTotal actual.code_decodes).thenMap (SmallDisplayedPaths.encodeMap actual.ambient actual.line)) := by
    have equality := cast_reindex over
      (((⟨Russell.decoded, Russell.decodedKan⟩ : Fibrant.{u+1,u} russellUniverse.{u}).reindex_compose actual.code over).symm)
      actual.code_decodes
    exact (congrArg (fun value => value.thenMap (SmallDisplayedPaths.encodeMap actual.ambient actual.line)) equality).trans
      (congrArg (fun value => value.thenMap ((castTotal actual.code_decodes).thenMap
        (SmallDisplayedPaths.encodeMap actual.ambient actual.line))) (decoded_cast over actual.code))
  rw [compare]
  exact (congrArg (fun value => value.thenMap ((castTotal actual.code_decodes).thenMap
      (SmallDisplayedPaths.encodeMap actual.ambient actual.line))) (local_member_reads domain selected)).trans
    (congrArg (fun value => over.thenMap (value.thenMap (SmallDisplayedPaths.encodeMap actual.ambient actual.line)))
      (cast_section_name actual.code_decodes (nativeProof domain selected)).symm)

theorem local_relative_proof :
    (localMember domain selected).term.name.thenMap (relativeProof domain selected selected) =
      relativeReflexivity domain selected := by
  let actual := meaning domain selected
  let lift := proofLifter over actual.ambient actual.line (fun _ => rfl)
  apply Map.equal_of_apply_eq
  intro d point
  apply lift.ext
  · have left : ((relativeProof domain selected selected).apply ((localMember domain selected).term.name.apply point)).1 =
        ((localMember domain selected).term.name.apply point).1 := rfl
    exact left.trans (((localMember domain selected).atParameter point).trans
      (congrArg (fun name => name.apply point) (relativeReflexivity_parameter domain selected)).symm)
  · exact (congrArg (fun name => name.apply ((localMember domain selected).term.name.apply point))
      (relativeProof_exact domain selected selected)).trans
        ((congrArg (fun name => name.apply point) (local_original_proof domain selected)).trans
          (congrArg (fun name => name.apply point) (relativeReflexivity_native domain selected)).symm)

private abbrev compact :=
  SmallDisplayedPaths.fibrant (predicate domain)
    (overLine (relativeLine domain selected selected) (predicate domain) (relativeEnds domain selected selected))

private def shownReflexivity : Map E (smallIdentityFamily domain selected selected).family.total :=
  liftMap ((compact domain selected).family.reindexLift (relativeProof domain selected selected))
    (localMember domain selected).term.name (smallReflexivity domain selected)
    (fun point => congrArg (fun name => name.apply point)
      ((smallReflexivity_projects domain selected).trans (local_relative_proof domain selected).symm))

theorem shown_reflexivity_native :
    (shownReflexivity domain selected).thenMap (smallIdentityFamily domain selected selected).family.projection =
      (localMember domain selected).term.name :=
  Map.equal_of_apply_eq fun _ => rfl

private def identityDomain : Domain (D := (decodedProof domain selected selected).family.total) (proofCode domain selected) over :=
  ⟨(decodedProof domain selected selected).family.projection,
    (SignatureLexical.decodedMap over (proofCode domain selected).name).value,
    Map.equal_of_apply_eq fun point => (SignatureLexical.decodedMap over (proofCode domain selected).name).over point,
    (memberIdentityChecked domain selected selected).witness⟩

private theorem decoded_universal {X Y : Context.{u}} (change : Map Y X) (code : Map X russellUniverse.{u}) :
    (SignatureLexical.decodedMap change code).value.thenMap (Russell.decoded.reindexFamilyMap code).value =
      (Russell.decoded.reindexFamilyMap (change.thenMap code)).value := by
  apply Map.equal_of_apply_eq
  intro d member
  have agree : (Russell.decodeFibrant code).family.reindex change =
      (Russell.decodeFibrant (change.thenMap code)).family :=
    congrArg Fibrant.family ((⟨Russell.decoded, Russell.decodedKan⟩ : Fibrant.{u+1,u} russellUniverse.{u}).reindex_compose code change)
  exact Sigma.ext (congrArg code.apply ((SignatureLexical.decodedMap change code).over member))
    ((Russell.decodeFibrant code).family.realizedMap_value change agree member)

private theorem shown_type :
    Russell.decodeFibrant (identityDomain domain selected).codeAt = smallIdentityFamily domain selected selected := by
  let first := identityDomain domain selected
  let native := decodedProof domain selected selected
  let read := (Map.identityMap native.family.total).thenMap
    (Russell.decoded.reindexFamilyMap (codeInPrefix domain selected selected)).value
  have compared : first.universal = read := decoded_universal over (proofCode domain selected).name
  have transfer (left right : Map native.family.total Russell.decoded.{u}.total) (same : left = right)
      (leftAt : left.thenMap Russell.decoded.projection = native.family.projection.thenMap (over.thenMap (proofCode domain selected).name))
      (rightAt : right.thenMap Russell.decoded.projection = native.family.projection.thenMap (over.thenMap (proofCode domain selected).name)) :
      first.witness.apply native.family.projection left leftAt =
        first.witness.apply native.family.projection right rightAt := by
    cases same
    rfl
  have selectedCode := transfer first.universal read compared first.universal_over rfl
  exact (congrArg Russell.decodeFibrant selectedCode).trans
    ((checked_predicate_decodes domain selected selected native.family.projection
      (Map.identityMap _) rfl).trans ((smallIdentityFamily domain selected selected).reindex_identity))

private theorem cast_projects {X : Context.{u}} {A B : Fibrant.{u+1,u} X} (same : A = B) :
    (castTotal same).thenMap B.family.projection = A.family.projection := by
  cases same
  rfl

/-- Construct the recursive member from the native reflexivity source.
The displayed output is the actual compact cubical reflexivity proof. -/
def reflexive : Reading host over (.memberRefl source point) := by
  let shown := (shownReflexivity domain selected).thenMap (castTotal (shown_type domain selected).symm)
  refine Reading.ofCore (identityDomain domain selected) (Map.identityMap scope.total)
    (nativeProof domain selected) (native_reads domain selected) shown ?_
  have self : (decodedArgument (Map.identityMap scope.total) (proofCode domain selected) (nativeProof domain selected)).name =
      (nativeProof domain selected).term.name :=
    congrArg (nativeProof domain selected).term.name.thenMap (decoded_identity (proofCode domain selected).name)
  exact (congrArg (fun name => (shownReflexivity domain selected).thenMap
    (name.thenMap (identityDomain domain selected).ordinary)) (cast_projects (shown_type domain selected).symm)).trans
    ((congrArg (fun name => name.thenMap (identityDomain domain selected).ordinary)
      (shown_reflexivity_native domain selected)).trans ((local_member_reads domain selected).trans (congrArg over.thenMap self.symm)))

theorem reflexive_native :
    (reflexive domain selected).lexical = .core (.member (meaning domain selected).code (nativeProof domain selected)) := rfl

theorem reflexive_predicate :
    (reflexive domain selected).predicateAt =
      PredicateAt.ofWitness (memberIdentityChecked domain selected selected).witness (Map.identityMap E) := by
  have retains : (reflexive domain selected).parameter = (localMember domain selected).term.name :=
    (congrArg (shownReflexivity domain selected).thenMap (cast_projects (shown_type domain selected).symm)).trans
      (shown_reflexivity_native domain selected)
  have projection : (reflexive domain selected).parameter.thenMap (identityDomain domain selected).parameters =
      Map.identityMap E :=
    (congrArg (fun name => name.thenMap (identityDomain domain selected).parameters) retains).trans
      (Map.equal_of_apply_eq fun point => (localMember domain selected).atParameter point)
  exact congrArg (PredicateAt.ofWitness (memberIdentityChecked domain selected selected).witness) projection

set_option maxHeartbeats 1000000 in
theorem shown_compact :
    (shownReflexivity domain selected).thenMap
      ((compact domain selected).family.reindexFamilyMap (relativeProof domain selected selected)).value =
      smallReflexivity domain selected :=
  Map.equal_of_apply_eq fun point =>
    ((compact domain selected).family.reindexLift (relativeProof domain selected selected)).lift_value
      ((localMember domain selected).term.name.apply point) ((smallReflexivity domain selected).apply point)
      (congrArg (fun name => name.apply point)
        ((smallReflexivity_projects domain selected).trans (local_relative_proof domain selected).symm))

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedRecursiveAtoms
