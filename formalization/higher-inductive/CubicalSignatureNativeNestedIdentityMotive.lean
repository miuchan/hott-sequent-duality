import CubicalSignatureNativeCheckedIdentityMotive
import CubicalSignatureKaposiKovacsDisplayedMemberJNativeSpecialization

namespace NatCubical.Glue.Sections.SignatureNativeNestedIdentityMotive

open BoundSides (CubeSub)
open SquareAxes
open SignatureIdentityCompiler (Binder)
open SignatureSurface (Term MemberAt Synthesized)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedTermIdentity (BasedRead JRead)
open SignatureNativePrefixMemberJSource (Elimination memberJ_exact)
open SignatureNativeCheckedIdentityMotive (checked ambient square eliminationSquare)
open SignatureBasedSourceReindex (memberCoordinates universeRead)
open SignatureLexicalChartReindex (observeMember)
open SignaturePositiveApplicationRecheck (observed_conversion)

universe u

noncomputable section

variable {host : Host.{u}} {scope : Scope.{u}} {binder : Binder scope.total}
variable {domain lower upper method : RawTerm}
variable (reading : BasedRead host scope binder (.memberIdentity domain lower upper) method)
variable {annotation point motive childMethod endpoint proof : RawTerm}
variable (child : Elimination host (scope.underMotive binder) annotation point motive childMethod endpoint proof)

private theorem child_observation (annotated : Term binder.scope russellUniverse.{u})
    (member : MemberAt annotated.name)
    (found : (RawTerm.elaborate host (scope.underMotive binder) (.memberJ annotation point motive childMethod endpoint proof)).bind
      (host.atMember annotated) = some member) :
    observeMember member =
      (child.fixed.premises.data.elimination child.selected.arguments).thenMap
        (universeRead child.fixed.premises.data.code) := by
  rw [child.checks] at found
  change host.atMember annotated (.core child.call.result.output) = some member at found
  have original := child.result_observation
  cases result : child.call.result.output with
  | code term => rw [result] at found; cases found
  | codePath identity proof => rw [result] at found; cases found
  | member name term =>
    rw [result] at found original
    exact (observed_conversion host.identity found).trans (Option.some.inj original)

/-- Whichever signed endpoint is an actual independently checked inner
    J, its previous kernel elimination gives the complete moving side
    of the outer filler at every exterior cube. -/
theorem side_from_child (sign : Bool)
    (atSource : (if sign then upper else lower) = .memberJ annotation point motive childMethod endpoint proof)
    {d : Nat} (argument : binder.pointed.Based d) :
    (universeRead (checked reading).domain.name).apply
      ((ambient reading).family.total.restrict (square reading argument) (closeJ d sign)) =
      ((child.fixed.premises.data.elimination child.selected.arguments).thenMap
        (universeRead child.fixed.premises.data.code)).apply (binder.pointed.contraction argument) := by
  rw [SignatureNativeCheckedIdentityMotive.square_side]
  cases sign
  · change lower = _ at atSource
    have original := (congrArg (fun raw =>
      (RawTerm.elaborate host (scope.underMotive binder) raw).bind (host.atMember (checked reading).domain))
      atSource).symm.trans (checked reading).lowerRead
    exact congrArg (fun map => map.apply (binder.pointed.contraction argument))
      (child_observation child (checked reading).domain (checked reading).lower original)
  · change upper = _ at atSource
    have original := (congrArg (fun raw =>
      (RawTerm.elaborate host (scope.underMotive binder) raw).bind (host.atMember (checked reading).domain))
      atSource).symm.trans (checked reading).upperRead
    exact congrArg (fun map => map.apply (binder.pointed.contraction argument))
      (child_observation child (checked reading).domain (checked reading).upper original)


theorem side_from_child_natural (sign : Bool)
    (atSource : (if sign then upper else lower) = .memberJ annotation point motive childMethod endpoint proof)
    {d e : Nat} (argument : binder.pointed.Based d) (sub : CubeSub d e) :
    Russell.decoded.total.restrict
      ((universeRead (checked reading).domain.name).apply
        ((ambient reading).family.total.restrict (square reading argument) (closeJ d sign))) sub.lift =
      ((child.fixed.premises.data.elimination child.selected.arguments).thenMap
        (universeRead child.fixed.premises.data.code)).apply
          (binder.pointed.contraction (binder.scope.restrict argument sub)) := by
  let result := (child.fixed.premises.data.elimination child.selected.arguments).thenMap
    (universeRead child.fixed.premises.data.code)
  rw [side_from_child reading child sign atSource argument]
  exact (result.natural (binder.pointed.contraction argument) sub.lift).trans
    (congrArg result.apply (binder.pointed.contraction_natural argument sub))

end
end NatCubical.Glue.Sections.SignatureNativeNestedIdentityMotive

namespace NatCubical.Glue.Sections.SignatureNativeNestedIdentityMotive.Example

open BoundSides (CubeSub)
open SquareAxes
open SignatureSurface (Synthesized)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsSyntax (RawTerm)
open SignatureKaposiKovacsDisplayedTermIdentity (JRead)
open SignatureKaposiKovacsDisplayedDerivedJ (binder)
open SignatureNativePrefixMemberJSource (Elimination memberJ_exact)
open SignatureNativeCheckedIdentityMotive (checked ambient square eliminationSquare)
open SignatureKaposiKovacsDisplayedRecursiveJ.Example (host previous domain proofSource native)
open SignatureKaposiKovacsDisplayedGeneralMotiveIdentityExample (chosenPoint)
open SignatureKaposiKovacsDisplayedNestedMemberMotiveExample (nestedSource sourceAtMotive nested_elaborates)
open SignatureKaposiKovacsDisplayedMemberJNativeSpecialization (actualOuterMotive)
open SignatureKaposiKovacsDisplayedRecursiveJ.Example (betaSource)
open SignatureNativeOccurrenceChecks (kernel_accepts_iff)
open SignatureBasedSourceReindex (universeRead)

noncomputable section

private abbrev outerBinder := binder domain chosenPoint
private abbrev inherited := native chosenPoint
private abbrev start : Synthesized previous.total := .member domain.code.name chosenPoint.member

def written : RawTerm := .memberJ (.variable 1) (.variable 0) sourceAtMotive betaSource (.variable 0) proofSource

/-- Its ordinary J call uses the already accepted original nested
    motive and method and rechecks the original endpoint and proof. -/
def outerCall : JRead host previous start sourceAtMotive betaSource (.variable 0) proofSource := by
  have old := Option.isSome_iff_exists.mpr ⟨inherited.result, inherited.kernelAt⟩
  have operands := (kernel_accepts_iff host.identity start inherited.inferred inherited.premises.data
    inherited.premises.body inherited.premises.converted inherited.endpoint inherited.proof).mp old
  have accepted := Option.isSome_iff_exists.mp
    ((kernel_accepts_iff host.identity start (show SignatureSurface.Binding.fromPoint start = some outerBinder from rfl)
      actualOuterMotive.data actualOuterMotive.body actualOuterMotive.converted inherited.endpoint inherited.proof).mpr operands)
  exact ⟨outerBinder, rfl, actualOuterMotive, inherited.endpoint, inherited.endpointAt, inherited.proof, inherited.proofAt,
    Classical.choose accepted, Classical.choose_spec accepted⟩

def outer : Elimination host previous (.variable 1) (.variable 0) sourceAtMotive betaSource (.variable 0) proofSource :=
  ⟨⟨domain.code, domain.checked, chosenPoint.member, chosenPoint.reads⟩, outerCall⟩

theorem reads : RawTerm.elaborate host previous written = some outer.output := outer.checks

/-- Independently locate the actual original lower child inside the
    opened native binder. No result of the parent is used for this read. -/
def inner : Elimination host (previous.underMotive outer.center.binder)
    (.variable 3) (.variable 2) (.variable 5) (.variable 2) (.variable 1) (.variable 0) :=
  Classical.choose (memberJ_exact.mp nested_elaborates)

theorem inner_reads : RawTerm.elaborate host (previous.underMotive outer.center.binder) nestedSource =
    some inner.output := inner.checks

/-- The native parent carries the original, separately accepted inner
    J's whole observed output on its lower side, even at generalized
    exterior arguments in the actual opened context. -/
theorem lower_endpoint {d : Nat} (argument : outer.center.binder.pointed.Based d) :
    (universeRead (checked outer.fixed.premises).domain.name).apply
      ((ambient outer.fixed.premises).family.total.restrict (square outer.fixed.premises argument) (closeJ d false)) =
      ((inner.fixed.premises.data.elimination inner.selected.arguments).thenMap
        (universeRead inner.fixed.premises.data.code)).apply (outer.center.binder.pointed.contraction argument) :=
  side_from_child outer.fixed.premises inner false rfl argument

theorem lower_on_written_square {d : Nat} (parameter : previous.total.At d) :
    (universeRead (checked outer.fixed.premises).domain.name).apply
      ((ambient outer.fixed.premises).family.total.restrict (eliminationSquare outer parameter) (closeJ d false)) =
      ((inner.fixed.premises.data.elimination inner.selected.arguments).thenMap
        (universeRead inner.fixed.premises.data.code)).apply
          (outer.center.binder.pointed.contraction (outer.fixed.result.arguments.identity.apply parameter)) :=
  lower_endpoint (outer.fixed.result.arguments.identity.apply parameter)

end
end NatCubical.Glue.Sections.SignatureNativeNestedIdentityMotive.Example
