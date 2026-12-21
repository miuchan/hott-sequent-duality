import CubicalSignatureKaposiKovacsDisplayedIdentityCompatibility
import CubicalSignatureKaposiKovacsDisplayedGeneralMotive
import CubicalSignatureKaposiKovacsDisplayedGeneralCodeMotive

namespace NatCubical.Glue.Sections

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open SignatureKaposiKovacsDisplayedSmallIdentity (LiftedMember)
open SignatureKaposiKovacsDisplayedTermIdentity (BasedRead)
open SignatureKaposiKovacsDisplayedVaryingJ (universalPredicates promoteWitness evaluateUniversal_promote evaluate_universal_agrees)
open SignatureKaposiKovacsDisplayedInfinitaryCodes (selectedPredicate selectedPredicate_evaluates)

universe u

noncomputable section

variable {host : Host.{u}} {scope : Scope.{u}} {E : Context.{u}} {over : Map E scope.total}

namespace SignatureKaposiKovacsDisplayedRecursiveArgument

open SignatureKaposiKovacsDisplayedMixedArgument (Domain)

variable {Γ P D : Context.{u}} {source : RawTerm}
  {code : Term Γ russellUniverse.{u}} {base : Map P Γ} {change : Map scope.total Γ}
  {reading : Reading host over source}
  (domain : Domain (D := D) code base) (converted : Source reading code change) (site : Map E D)

/-- Comparison in the common universal predicate representation suffices
    to check the selected positive argument, including re-presented witnesses. -/
theorem code_matches_promoted
    (ordinary : site.thenMap domain.ordinary = over.thenMap converted.argument.name)
    (predicates : selectedPredicate reading = (site.thenMap domain.parameters).thenMap (promoteWitness domain.witness)) :
    site.thenMap domain.codeAt = reading.displayedCode := by
  have member : site.thenMap domain.universal = reading.universal :=
    (congrArg (fun map => map.thenMap (Russell.decoded.reindexFamilyMap code.name).value) ordinary).trans
      converted.universal_read
  let parameter := site.thenMap domain.parameters
  let fits := congrArg site.thenMap domain.universal_over
  have evaluated := (selectedPredicate_evaluates reading).trans
    ((evaluate_universal_agrees predicates member.symm _
      (fits.trans (congrArg parameter.thenMap domain.witness.over.symm))).trans
      (evaluateUniversal_promote domain.witness parameter (site.thenMap domain.universal) fits))
  exact ((domain.witness.apply_substitute site domain.parameters domain.universal domain.universal_over).symm.trans evaluated.symm)

end SignatureKaposiKovacsDisplayedRecursiveArgument

namespace SignatureKaposiKovacsDisplayedScopedEvaluation.CompatibleMember

open SignatureKaposiKovacsDisplayedRecursiveArgument (Source)

variable {type source : RawTerm} {domain : CheckedCode host over type} {reading : Reading host over source}

/-- A native conversion and equality of the normalized domain predicates
    determine the required member comparison at the actual underlying value. -/
def ofPromoted (converted : Source reading domain.code (Map.identityMap scope.total))
    (predicates : selectedPredicate reading = promoteWitness domain.witness) : CompatibleMember domain reading := by
  refine ⟨converted, ?_⟩
  have evaluates := evaluateUniversal_promote domain.witness (Map.identityMap E) reading.universal
    (convertedMember_over converted)
  refine (selectedPredicate_evaluates reading).trans ?_
  exact (evaluate_universal_agrees predicates rfl _ _).trans
    (evaluates.trans (expectedDisplayedCode_atMember converted).symm)

end SignatureKaposiKovacsDisplayedScopedEvaluation.CompatibleMember

namespace SignatureKaposiKovacsDisplayedGeneralMotive

open SignatureKaposiKovacsDisplayedDerivedJ (binder displayedPointed)
open SignatureKaposiKovacsDisplayedProofMotive (opened eraseOpening)

variable {type start motive methodSource : RawTerm} {domain : CheckedCode host over type}
  {point : LiftedMember over domain.code domain.witness host start}
  {body : CheckedCode host (scope := opened domain point) (eraseOpening domain point) motive}
  {method : Reading host over methodSource}

/-- The reflexivity method can be checked by comparing its normalized
    predicate directly with the predicate at the actual reflexive argument. -/
def Checked.ofPromoted (native : BasedRead host scope (binder domain point) motive methodSource)
    (predicates : selectedPredicate method = (displayedPointed domain point).reflexivity.thenMap (shownCode domain point body)) :
    Checked domain point body method := by
  refine ⟨native, (selectedPredicate_evaluates method).trans ?_⟩
  exact (evaluate_universal_agrees predicates rfl _ _).trans (method_code_evaluates domain point body method native).symm

end SignatureKaposiKovacsDisplayedGeneralMotive

namespace SignatureKaposiKovacsDisplayedGeneralCodeMotive

open SignatureKaposiKovacsDisplayedVaryingJ (binder displayedPointed)

variable {type motive methodSource : RawTerm} {domain : CheckedCode host over type}
  {body : CheckedCode host (scope := openedScope domain) (openedErase domain) motive}
  {method : Reading host over methodSource}

def Checked.ofPromoted (native : BasedRead host scope (binder domain) motive methodSource)
    (predicates : selectedPredicate method = (displayedPointed domain).reflexivity.thenMap (shownCode domain body)) :
    Checked domain body method := by
  refine ⟨native, (selectedPredicate_evaluates method).trans ?_⟩
  exact (evaluate_universal_agrees predicates rfl _ _).trans (method_code_evaluates domain body method native).symm

end SignatureKaposiKovacsDisplayedGeneralCodeMotive

end
end NatCubical.Glue.Sections
