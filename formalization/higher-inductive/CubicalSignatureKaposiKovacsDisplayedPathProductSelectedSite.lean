import CubicalSignatureKaposiKovacsDisplayedPathProductAmbientExample
import CubicalSignatureKaposiKovacsDisplayedIdentityProofChange

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedPathProductMotiveExample

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode)
open SignatureKaposiKovacsDisplayedRecursiveJ.Example (host domain)
open SignatureKaposiKovacsDisplayedPathProduct (opened)
open SignatureKaposiKovacsDisplayedPathProduct.Example (extendedErase extendedDomain)
open SignatureKaposiKovacsDisplayedProofMotive (displayedOpening)
open SignatureKaposiKovacsDisplayedRules (overLine)
open SignatureKaposiKovacsDisplayedSmallIdentity
  (LiftedMember relativeEnds relativeProof relativeLine predicate decodedProof selected_relative_site)
open BoundSides (CubeSub)

noncomputable section

private theorem selected_line_site {H : Host.{0}} {scope : Scope.{0}} {P X : Context.{0}} {over : Map P scope.total}
    {type low high : RawTerm} (domain : CheckedCode H over type)
    (lower : LiftedMember over domain.code domain.witness H low)
    (upper : LiftedMember over domain.code domain.witness H high)
    (proof : Map X (decodedProof domain lower upper).family.total)
    (base : Map X P) (projects : proof.thenMap (decodedProof domain lower upper).family.projection = base)
    {d : Nat} (entry : X.At d) :
    let line := (overLine (relativeLine domain lower upper) (predicate domain) (relativeEnds domain lower upper)).precompose
      (proof.thenMap (relativeProof domain lower upper))
    (line.line entry).1 = base.apply (X.restrict entry CubeSub.weaken) :=
  selected_relative_site domain lower upper proof base projects (d := d) entry

variable (point : LiftedMember extendedErase extendedDomain.code extendedDomain.witness host (.variable 1))

private abbrev Declared := opened oldParameters domain.witness
private abbrev Motive := displayedOpening extendedDomain point

private def proofSelection : Map (Motive point) (decodedProof binderCode olderLift newerLift).family.total :=
  proofAtField point

private def baseSelection : Map (Motive point) Declared := toDeclared point

private theorem proof_selection_base :
    (proofSelection point).thenMap (decodedProof binderCode olderLift newerLift).family.projection = baseSelection point :=
  proof_at_field_parameter point

section
attribute [local irreducible] proofSelection baseSelection

private theorem declared_named_site {d : Nat} (entry : (Motive point).At d) :
    let line := (overLine (relativeLine binderCode olderLift newerLift) (predicate binderCode)
      (relativeEnds binderCode olderLift newerLift)).precompose ((proofSelection point).thenMap (relativeProof binderCode olderLift newerLift))
    (line.line entry).1 = (baseSelection point).apply ((Motive point).restrict entry CubeSub.weaken) :=
  @selected_line_site host oldScope Declared (Motive point) oldErase (.variable 2) (.variable 1) (.variable 0)
    binderCode olderLift newerLift (proofSelection point) (baseSelection point) (proof_selection_base point) d entry
end

section
attribute [local irreducible] proofAtField firstLift

/-- The declared proof cube restricts the actual first displayed argument along its open dimension. -/
theorem declared_selected_site {d : Nat} (entry : (Motive point).At d) :
    ((leftLine point).line entry).1 = (toDeclared point).apply ((Motive point).restrict entry CubeSub.weaken) := by
  have chosen := declared_named_site point (d := d) entry
  dsimp only [proofSelection, baseSelection] at chosen
  unfold leftLine
  exact chosen
end

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedPathProductMotiveExample
