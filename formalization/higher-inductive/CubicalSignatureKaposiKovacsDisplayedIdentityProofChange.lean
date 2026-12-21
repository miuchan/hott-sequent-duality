import CubicalSignatureKaposiKovacsDisplayedIdentityChange
import CubicalSignatureMemberIdentityProofSubstitution
import CubicalSignatureKaposiKovacsDisplayedRecursiveAtoms

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedSmallIdentity

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode)
open SignatureKaposiKovacsDisplayedRecursiveAtoms (castTotal cast_reindex decoded_cast)
open SignatureKaposiKovacsDisplayedRules (overLine)
open BoundSides (CubeSub)

universe u

noncomputable section

variable {host : Host.{u}} {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total}
  {type first next : RawTerm} (domain : CheckedCode host over type)
  (lower : LiftedMember over domain.code domain.witness host first)
  (upper : LiftedMember over domain.code domain.witness host next)

/-- The native proof behind a displayed identity is the ordinary
decoded value at the exact ambient parameter. -/
theorem original_proof_decodes : originalProof domain lower upper =
    (SignatureLexical.decodedMap over (identity domain lower upper).code).value.thenMap
      (identity domain lower upper).proofDecode := by
  let actual := identity domain lower upper
  let universal : Fibrant.{u+1,u} russellUniverse.{u} := ⟨Russell.decoded, Russell.decodedKan⟩
  let encode := SmallDisplayedPaths.encodeMap actual.ambient actual.line
  have reindex := cast_reindex over (universal.reindex_compose actual.code over).symm actual.code_decodes
  exact (congrArg (fun name => name.thenMap encode) reindex).trans
    (congrArg (fun name => name.thenMap ((castTotal actual.code_decodes).thenMap encode)) (decoded_cast over actual.code))

/-- Comparing displayed path shapes only requires comparing the
actual selected original cube. The map into the original ambient
family preserves that cube exactly. -/
theorem relative_proof_cube {d : Nat} (value : (decodedProof domain lower upper).family.total.At d) :
    ((ambient domain.code).family.reindexFamilyMap over).value.apply
      ((relativeProof domain lower upper).apply value).2.value =
    ((identity domain lower upper).proofDecode.apply ((SignatureLexical.decodedMap over
      (identity domain lower upper).code).value.apply value)).2.value := by
  have original := (relativeProof_exact domain lower upper).trans (original_proof_decodes domain lower upper)
  exact congrArg (fun name : Map (decodedProof domain lower upper).family.total
      (identity domain lower upper).line.displayed.total => (name.apply value).2.value) original

theorem relative_proof_line_parameter {d : Nat} (value : (decodedProof domain lower upper).family.total.At d) :
    ((relativeProof domain lower upper).apply value).2.value.1 = P.restrict value.1 CubeSub.weaken :=
  ((relativeProof domain lower upper).apply value).2.atLine

theorem selected_relative_site {E : Context.{u}} (selection : Map E (decodedProof domain lower upper).family.total)
    (parameters : Map E P) (projects : selection.thenMap (decodedProof domain lower upper).family.projection = parameters)
    {d : Nat} (entry : E.At d) :
    ((relativeProof domain lower upper).apply (selection.apply entry)).2.value.1 =
      parameters.apply (E.restrict entry CubeSub.weaken) := by
  have actual : (selection.apply entry).1 = parameters.apply entry := congrArg (fun name => name.apply entry) projects
  exact (relative_proof_line_parameter domain lower upper (selection.apply entry)).trans
    ((congrArg (fun base => P.restrict base CubeSub.weaken) actual).trans (parameters.natural entry CubeSub.weaken))

theorem selected_relative_endpoint {E : Context.{u}} (selection : Map E (decodedProof domain lower upper).family.total)
    (parameters : Map E P) (projects : selection.thenMap (decodedProof domain lower upper).family.projection = parameters)
    (side : Bool) :
    let line := (overLine (relativeLine domain lower upper) (predicate domain)
      (relativeEnds domain lower upper)).precompose (selection.thenMap (relativeProof domain lower upper))
    line.endpoint side = parameters.thenMap ((relativeEnds domain lower upper).lift side) := by
  apply Map.equal_of_apply_eq
  intro d entry
  have actual : (selection.apply entry).1 = parameters.apply entry := congrArg (fun name => name.apply entry) projects
  exact congrArg ((relativeEnds domain lower upper).lift side).apply actual

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedSmallIdentity
