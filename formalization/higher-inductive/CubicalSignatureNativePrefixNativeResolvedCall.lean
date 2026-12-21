import CubicalSignatureNativePrefixResolvedMethodMotions
import CubicalSignatureNativePrefixResolvedMemberJCall

namespace NatCubical.Glue.Sections.SignatureNativePrefixNativeResolvedCall

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead Endpoint)
open SignatureNativePrefixBasedMotiveSite (arity opened refl)
open SignatureNativePrefixResolvedMemberJCall (center accepted RepresentedProof)
open SignatureKaposiKovacsDisplayedTermIdentity (JRead)
open SignatureNativePrefixExpressions (Morphism indices totals projection)
open SignatureNativePrefixTermExpressions (Member nativeObservation)
open SignatureBasedSourceReindex (memberCoordinates universeRead)
open SignatureKaposiKovacsDisplayedPathOverChange (ambient_universal classify_decoded)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {source term motive method endpoint proof : RawTerm} (read : CodeRead host site source) (start : Endpoint read term)
  (call : JRead host scope (center read start).start motive method endpoint proof)

abbrev chosen := (accepted read start call).fixed.premises

variable (index : Morphism (arity read start) (indices P.paths))
  (names : ∀ X, ((opened read start).chart X).thenMap (chosen read start call).code.name =
    (index.map X).thenMap (SignatureNativeDependentSortDisplays.classify (P.carrier.obj X)))
  (sourceMethod : Member host site method) (typed : sourceMethod.index = (refl read start).thenMap index)

abbrev meaning := SignatureNativePrefixResolvedMethodMotions.interpreted read start (chosen read start call) index names

abbrev display := SignatureNativePrefixResolvedMethodMotions.actual read start (chosen read start call) index names

abbrev motion := (display read start call index names).motion

/-- The native motive and original method derive all motion laws used by
    the resolved evaluation. -/
abbrev laws := SignatureNativePrefixResolvedMethodMotions.nativeMotion read start (chosen read start call)
  index sourceMethod typed names

abbrev resolved := SignatureNativePrefixResolvedMemberJ.resolved read start (chosen read start call)
  (meaning read start call index names) (motion read start call index names) (laws read start call index names sourceMethod typed)

abbrev value := SignatureNativePrefixResolvedMemberJ.jValue read start (chosen read start call)
  (meaning read start call index names) (motion read start call index names) (laws read start call index names sourceMethod typed)

/-- The resolved value is an actual native expression into the carrier
    of the old prefix, available for composition with a guard. -/
def nativeValue : Morphism (resolved read start call index names sourceMethod typed) (totals P.paths) :=
  (value read start call index names sourceMethod typed).thenMap (display read start call index names).read

theorem nativeValue_index :
    (nativeValue read start call index names sourceMethod typed).thenMap (projection P.paths) =
      ((value read start call index names sourceMethod typed).thenMap
        (SignatureNativePrefixResolvedMemberJ.over read start (meaning read start call index names)
          (motion read start call index names))).thenMap index :=
  congrArg (value read start call index names sourceMethod typed).thenMap
    (display read start call index names).cartesian.square

abbrev readMotive (X : P.models.Obj) := SignatureNativePrefixResolvedMemberJ.readMotive read start (chosen read start call)
  (meaning read start call index names) X

variable (represented : RepresentedProof read start call)

def chosen_at (X : P.models.Obj) :
    Map (site.input.space X) ((resolved read start call index names sourceMethod typed).space X) :=
  SignatureNativePrefixResolvedMemberJCall.chosen_at read start call represented
    (meaning read start call index names) (motion read start call index names) (laws read start call index names sourceMethod typed) X

/-- The selected native filler computes the original accepted member J
    in its checked motive. No additional motion witnesses are needed. -/
theorem selected_value (X : P.models.Obj) {d : Nat} (sample : (site.input.space X).At d) :
    (readMotive read start call index names X).value.apply
      (((value read start call index names sourceMethod typed).map X).apply
        ((chosen_at read start call index names sourceMethod typed represented X).apply sample)) =
      ((accepted read start call).fixed.result.expression.compile.code.execute).apply ((site.chart X).apply sample) :=
  SignatureNativePrefixResolvedMemberJCall.selected_value read start call represented
    (meaning read start call index names) (motion read start call index names)
    (laws read start call index names sourceMethod typed) X sample

theorem selected_observation (X : P.models.Obj) :
    (memberCoordinates call.result.output).map (site.chart X).thenMap =
      some ((((chosen_at read start call index names sourceMethod typed represented X).thenMap
        ((value read start call index names sourceMethod typed).map X)).thenMap
        (readMotive read start call index names X).value).thenMap (universeRead (chosen read start call).data.code)) :=
  SignatureNativePrefixResolvedMemberJCall.selected_observation read start call represented
    (meaning read start call index names) (motion read start call index names) (laws read start call index names sourceMethod typed) X

/-- The synthesized member has exactly the carrier observation of the
    native boundary expression at its original chosen filler. -/
theorem selected_native_observation (X : P.models.Obj) :
    (memberCoordinates call.result.output).map (site.chart X).thenMap =
      some (((chosen_at read start call index names sourceMethod typed represented X).thenMap
        ((nativeValue read start call index names sourceMethod typed).map X)).thenMap (nativeObservation X)) := by
  have universal : (readMotive read start call index names X).value.thenMap (universeRead (chosen read start call).data.code) =
      ((display read start call index names).read.map X).thenMap (nativeObservation X) :=
    (congrArg (readMotive read start call index names X).value.thenMap
      (classify_decoded (chosen read start call).data.code).symm).trans
      ((ambient_universal (chosen read start call).data.family ((meaning read start call index names).endpoint.family X)
        (SignatureNativePrefixBasedMotiveSite.chart read start X)
        (SignatureNativePrefixResolvedMemberJ.same_family read start (chosen read start call)
          (meaning read start call index names) X)).trans ((display read start call index names).payload X).symm)
  let before := (chosen_at read start call index names sourceMethod typed represented X).thenMap
    ((value read start call index names sourceMethod typed).map X)
  exact (selected_observation read start call index names sourceMethod typed represented X).trans
    (congrArg some (congrArg before.thenMap universal))

end
end NatCubical.Glue.Sections.SignatureNativePrefixNativeResolvedCall
