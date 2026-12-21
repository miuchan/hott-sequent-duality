import CubicalSignatureKaposiKovacsDisplayedBetaReading
import CubicalSignatureKaposiKovacsDisplayedSmallIdentity
import CubicalSignatureKaposiKovacsDisplayedRecursiveArgumentGeometry

namespace NatCubical.Glue.Sections

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedDecodedSpine (CoreRead)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode CodeWitness)
open SignatureKaposiKovacsDisplayedRecursiveArgument (predicate_agreement)
open SignatureKaposiKovacsDisplayedOlderPositive (PredicateAt)
open SignatureSurface (Term)

universe u v

noncomputable section

namespace SignatureKaposiKovacsDisplayedBetaReading.Frame

variable {host : Host.{u}} {scope : Scope.{u}} {E : Context.{u}} {source : RawTerm}
  {native : CoreRead host scope source} {erase : Map E scope.total} (verified : Frame.{u,v} native erase)

/-- The displayed argument code refers to the full compact path at
its exact native proof. Selecting that proof commutes strictly with
its classification and the chosen composition. -/
theorem selected_family : Russell.decodeFibrant verified.reading.displayedCode =
    SmallDisplayedPaths.fibrant verified.motive (verified.line.precompose (localMember native erase).term.name) := by
  have selected : verified.reading.displayedCode = (localMember native erase).term.name.thenMap verified.compact.classify :=
    (congrArg (fun name => name.thenMap verified.domain.codeAt) verified.shown_projects).trans
      (congrArg (localMember native erase).term.name.thenMap verified.code_classifies)
  let universeMembers : Fibrant.{u+1,u} russellUniverse.{u} := ⟨Russell.decoded, Russell.decodedKan⟩
  have decoded := (universeMembers.reindex_compose verified.compact.classify (localMember native erase).term.name).symm.trans
    (congrArg (fun family : Fibrant.{u+1,u} _ => family.reindex (localMember native erase).term.name)
      (Russell.decodeFibrant_classify verified.compact))
  exact (congrArg Russell.decodeFibrant selected).trans (decoded.trans
    (StrictSmallDisplayedPaths.precompose_fibrant verified.motive verified.line (localMember native erase).term.name))

end SignatureKaposiKovacsDisplayedBetaReading.Frame

namespace SignatureKaposiKovacsDisplayedSmallIdentity

open SignatureKaposiKovacsDisplayedRules (overLine)

section AmbientPredicate

variable {scope next : Scope.{u}} {P Q : Context.{u}} {over : Map P scope.total} {after : Map Q next.total}
  (beforeCode : Term scope.total russellUniverse.{u}) (afterCode : Term next.total russellUniverse.{u})
  (beforeWitness : CodeWitness (over.thenMap beforeCode.name)) (afterWitness : CodeWitness (after.thenMap afterCode.name))
  (parameters : Map Q P)
  (members : Map (relativeAmbient after afterCode).family.total (relativeAmbient over beforeCode).family.total)

/-- A change of the displayed parameter and exact original member
pulls back the chosen predicate, including its Kan semantics. -/
theorem relative_predicate_change
    (atParameters : members.thenMap (relativeAmbient over beforeCode).family.projection =
      (relativeAmbient after afterCode).family.projection.thenMap parameters)
    (atMember : members.thenMap (readRelativeMember over beforeCode) = readRelativeMember after afterCode)
    (atPredicate : PredicateAt.ofWitness beforeWitness parameters =
      PredicateAt.ofWitness afterWitness (Map.identityMap Q)) :
    (relativePredicate over beforeCode beforeWitness).reindex members = relativePredicate after afterCode afterWitness := by
  let before := (relativeAmbient over beforeCode).family.projection
  let next := (relativeAmbient after afterCode).family.projection
  let witness := beforeWitness.apply before (readRelativeMember over beforeCode) (readRelativeMember_parameter over beforeCode)
  have same : PredicateAt.ofWitness beforeWitness (members.thenMap before) = PredicateAt.ofWitness afterWitness next := by
    rw [atParameters]
    exact congrArg (fun p : PredicateAt Q => PredicateAt.mk p.context p.code (next.thenMap p.name)) atPredicate
  have exactAfter := predicate_agreement beforeWitness afterWitness (members.thenMap before) next
    (members.thenMap (readRelativeMember over beforeCode)) (readRelativeMember after afterCode) same atMember
    (congrArg members.thenMap (readRelativeMember_parameter over beforeCode)) (readRelativeMember_parameter after afterCode)
  let universal : Fibrant.{u+1,u} russellUniverse.{u} := ⟨Russell.decoded, Russell.decodedKan⟩
  exact (universal.reindex_compose witness members).trans (congrArg Russell.decodeFibrant
    ((beforeWitness.apply_substitute members before (readRelativeMember over beforeCode)
      (readRelativeMember_parameter over beforeCode)).symm.trans exactAfter))

end AmbientPredicate

variable {host : Host.{u}} {scope : Scope.{u}} {E X : Context.{u}} {erase : Map E scope.total}
  {type first next : RawTerm} (domain : CheckedCode host erase type)
  (lower : LiftedMember erase domain.code domain.witness host first)
  (upper : LiftedMember erase domain.code domain.witness host next)
  (parameter : Map X E) (proof : Map X (decodedProof domain lower upper).family.total)
  (overProof : proof.thenMap (decodedProof domain lower upper).family.projection = parameter)

/-- A declared identity predicate is exactly the compact path over
the chosen native proof, with the displayed endpoints from the
original declaration. -/
theorem selected_identity_family :
    Russell.decodeFibrant ((memberIdentityChecked domain lower upper).witness.apply parameter
      (proof.thenMap (Russell.decoded.reindexFamilyMap (codeInPrefix domain lower upper)).value)
      (congrArg (fun name => name.thenMap (codeInPrefix domain lower upper)) overProof)) =
    SmallDisplayedPaths.fibrant (predicate domain)
      ((overLine (relativeLine domain lower upper) (predicate domain) (relativeEnds domain lower upper)).precompose
        (proof.thenMap (relativeProof domain lower upper))) :=
  (checked_predicate_decodes domain lower upper parameter proof overProof).trans
    ((((SmallDisplayedPaths.fibrant (predicate domain)
      (overLine (relativeLine domain lower upper) (predicate domain) (relativeEnds domain lower upper))).reindex_compose
        (relativeProof domain lower upper) proof)).trans
      (StrictSmallDisplayedPaths.precompose_fibrant (predicate domain)
        (overLine (relativeLine domain lower upper) (predicate domain) (relativeEnds domain lower upper))
        (proof.thenMap (relativeProof domain lower upper))))

end SignatureKaposiKovacsDisplayedSmallIdentity

end
end NatCubical.Glue.Sections
