import CubicalSignatureNativePrefixNativePullbackDisplays
import CubicalSignatureNativePrefixResolvedMemberJ

namespace NatCubical.Glue.Sections.SignatureNativePrefixResolvedMethodMotions

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead Endpoint)
open SignatureNativePrefixBasedMotiveSite (arity binder opened chart refl)
open SignatureNativePrefixExpressions (Morphism indices)
open SignatureKaposiKovacsDisplayedTermIdentity (BasedRead)
open SignatureNativePrefixTermExpressions (Member nativeObservation)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixNativePullbackDisplays (NativePullback)
open SignatureNativePrefixEvaluatedFibreLifts (lift lift_parameter lift_payload)
open SignatureNativePrefixResolvedMemberJ (MethodMotion methodAt methodAt_index methodAt_read readMotive same_family)
open SignatureKaposiKovacsDisplayedPathOverChange (ambient_universal classify_decoded)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths (applyPaths)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {source term motiveSource methodSource : RawTerm} (read : CodeRead host site source) (start : Endpoint read term)
  (chosen : BasedRead host scope (binder read start) motiveSource methodSource)
  (meaning : Meaning host (opened read start) motiveSource)
  (index : Morphism (arity read start) (indices P.paths)) (display : NativePullback index meaning.endpoint)
  (sourceMethod : Member host site methodSource)
  (typed : sourceMethod.index = (refl read start).thenMap index)

/-- Lift the original checked term along its represented reflexive index.
    Both model naturality and complete motion are inherited by Cartesian lifting. -/
def lifted := lift display.cartesian (refl read start) sourceMethod.native typed

private theorem prepared_payload (X : P.models.Obj) :
    (methodAt read start chosen meaning X).thenMap (Russell.classifyTotal (meaning.endpoint.family X)).value =
      (sourceMethod.native.map X).thenMap (nativeObservation X) := by
  have lexical : (readMotive read start chosen meaning X).value.thenMap
      (Russell.classifyTotal chosen.data.family).value = (Russell.classifyTotal (meaning.endpoint.family X)).value :=
    ambient_universal chosen.data.family (meaning.endpoint.family X) (chart read start X) (same_family read start chosen meaning X)
  exact (congrArg (methodAt read start chosen meaning X).thenMap lexical.symm).trans
    ((congrArg (fun map => map.thenMap (Russell.classifyTotal chosen.data.family).value)
      (methodAt_read read start chosen meaning X)).trans
      ((congrArg ((site.chart X).thenMap chosen.data.method).thenMap (classify_decoded chosen.data.code)).trans
        (SignatureNativePrefixMemberJSource.BasedRead.native_method chosen sourceMethod X)))

/-- The strictly lifted source method is the one forced by the original
    prepared kernel method. Their common index and full decoded payload
    identify the original value at each generalized probe. -/
theorem lifted_exact (X : P.models.Obj) :
    (lifted read start meaning index display sourceMethod typed).map X = methodAt read start chosen meaning X := by
  have indexRead := congrArg (fun move => move.map X)
    (lift_parameter display.cartesian (refl read start) sourceMethod.native typed)
  have payloadRead := congrArg (fun move => move.map X)
    (lift_payload display.cartesian (refl read start) sourceMethod.native typed)
  let value := (lifted read start meaning index display sourceMethod typed).map X
  have observed : value.thenMap (Russell.classifyTotal (meaning.endpoint.family X)).value =
      (methodAt read start chosen meaning X).thenMap (Russell.classifyTotal (meaning.endpoint.family X)).value :=
    (congrArg value.thenMap (display.payload X).symm).trans
      ((congrArg (fun map => map.thenMap (nativeObservation X)) payloadRead).trans
        (prepared_payload read start chosen meaning sourceMethod X).symm)
  apply Map.equal_of_apply_eq
  intro d point
  apply (Russell.classifyLift (meaning.endpoint.family X)).ext
  · exact (congrArg (fun map => map.apply point) indexRead).trans
      (congrArg (fun map => map.apply point) (methodAt_index read start chosen meaning X)).symm
  · exact congrArg (fun map => map.apply point) observed

include sourceMethod typed in
/-- The actual represented method yields both motion laws for the forced
    kernel map by its original evaluated fibre lift. -/
theorem motion : MethodMotion read start chosen meaning display.motion where
  natural {X Y} f := by
    let computed := lifted read start meaning index display sourceMethod typed
    let moved := (SignatureNativePrefixResolvedMemberJ.motiveTotal read start meaning display.motion).change f
    exact (congrArg (fun map => map.thenMap moved) (lifted_exact read start chosen meaning index display sourceMethod typed X).symm).trans
      ((computed.natural f).trans
        (congrArg (site.input.change f).thenMap (lifted_exact read start chosen meaning index display sourceMethod typed Y)))
  whole {_ Y} f := by
    let computed := lifted read start meaning index display sourceMethod typed
    let moved := (SignatureNativePrefixResolvedMemberJ.motiveTotal read start meaning display.motion).motion f
    exact (congrArg (fun map => map.thenMap moved)
      (lifted_exact read start chosen meaning index display sourceMethod typed (P.paths f).apex).symm).trans
      ((computed.preserves f).trans
        (congrArg (fun map => (site.input.motion f).thenMap (applyPaths map))
          (lifted_exact read start chosen meaning index display sourceMethod typed Y)))

section NativeMotive

variable (names : ∀ X, ((opened read start).chart X).thenMap chosen.code.name =
  (index.map X).thenMap (SignatureNativeDependentSortDisplays.classify (P.carrier.obj X)))

abbrev interpreted := SignatureNativePrefixNativePullbackDisplays.meaning (opened read start)
  chosen.code chosen.codeAt index names

abbrev actual := SignatureNativePrefixNativePullbackDisplays.meaningPullback (opened read start)
  chosen.code chosen.codeAt index names

include sourceMethod typed in
/-- For a represented native motive and method, both the motive trajectory
    and the method's two laws are computed from the original projection. -/
theorem nativeMotion : MethodMotion read start chosen (interpreted read start chosen index names)
    (actual read start chosen index names).motion :=
  motion read start chosen (interpreted read start chosen index names) index (actual read start chosen index names) sourceMethod typed

end NativeMotive

end
end NatCubical.Glue.Sections.SignatureNativePrefixResolvedMethodMotions
