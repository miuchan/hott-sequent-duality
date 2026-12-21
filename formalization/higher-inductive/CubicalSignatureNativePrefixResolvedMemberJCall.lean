import CubicalSignatureNativePrefixResolvedMemberJ

namespace NatCubical.Glue.Sections.SignatureNativePrefixResolvedMemberJCall

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead Endpoint)
open SignatureNativePrefixExpressions (Morphism totals indices projection)
open SignatureNativePrefixArityLimits (pathShape endpointMorphism pathMorphism constantMorphism)
open SignatureNativePrefixBasedMotiveSite (arity chart chart_equal_of_read opened start_index)
open SignatureNativePrefixMemberJSource (Center Elimination)
open SignatureKaposiKovacsDisplayedTermIdentity (JRead)
open SignatureNativePrefixTermExpressions (nativeObservation)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixResolvedMemberJ (MethodMotion readMotive selectedAt jValue selected_j)
open SignatureBasedSourceReindex (universeRead memberCoordinates kernel_output kernel_member_chart)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {source term motive method endpoint proof : RawTerm} (read : CodeRead host site source) (start : Endpoint read term)

def center : Center host scope source term where
  code := read.code
  codeAt := read.checked
  member := start.member
  memberAt := by rw [start.checked]; exact start.selected

variable (call : JRead host scope (center read start).start motive method endpoint proof)

abbrev accepted : Elimination host scope source term motive method endpoint proof := ⟨center read start, call⟩

/-- The only new representation is the original converted whole proof
    at the native carrier, over its constant index and original start. -/
structure RepresentedProof where
  native : Morphism site.input (pathShape (totals P.paths))
  lower : native.thenMap (endpointMorphism (totals P.paths) false) = start.value
  index : native.thenMap (pathMorphism (projection P.paths)) = read.index.thenMap (constantMorphism (indices P.paths))
  reads : ∀ (X : P.models.Obj) {d : Nat} (sample : (site.input.space X).At d),
    (nativeObservation (P := P) X).apply ((native.map X).apply sample) =
      (universeRead read.code.name).apply
        (((accepted read start call).selected.arguments.identity.apply ((site.chart X).apply sample)).path)

variable (represented : RepresentedProof read start call)

def name : Morphism site.input (arity read start) :=
  SignatureNativePrefixBasedContext.name (projection P.paths) read.index start.value (start_index read start)
    (Morphism.id site.input) represented.native represented.lower represented.index

theorem name_coordinates (X : P.models.Obj) {d : Nat} (sample : (site.input.space X).At d) :
    (((name read start call represented).map X).apply sample).val = (sample, (represented.native.map X).apply sample) :=
  rfl

theorem chart_name (X : P.models.Obj) {d : Nat} (sample : (site.input.space X).At d) :
    (chart read start X).apply (((name read start call represented).map X).apply sample) =
      ((accepted read start call).selected.arguments.identity.apply ((site.chart X).apply sample)) := by
  let called := (accepted read start call).selected.arguments
  let named := ((name read start call represented).map X).apply sample
  let original := (site.chart X).apply sample
  exact chart_equal_of_read read start X named (called.identity.apply original)
    (called.parameter_at original) (represented.reads X sample).symm

variable (meaning : Meaning host (opened read start) motive) (motion : Motions meaning.endpoint)

private abbrev chosen := (accepted read start call).fixed.premises

variable (laws : MethodMotion read start (chosen read start call) meaning motion)

def chosen_at (X : P.models.Obj) :
    Map (site.input.space X) ((SignatureNativePrefixResolvedMemberJ.resolved read start
      (chosen read start call) meaning motion laws).space X) :=
  ((name read start call represented).map X).thenMap
    (selectedAt read start (chosen read start call) meaning motion X laws)

/-- Evaluating the resolved native filler at the actual selected argument
    reads the original accepted kernel result in its prepared motive. -/
theorem selected_value (X : P.models.Obj) {d : Nat} (sample : (site.input.space X).At d) :
    (readMotive read start (chosen read start call) meaning X).value.apply
      (((jValue read start (chosen read start call) meaning motion laws).map X).apply
        ((chosen_at read start call represented meaning motion laws X).apply sample)) =
      ((accepted read start call).fixed.result.expression.compile.code.execute).apply ((site.chart X).apply sample) := by
  let witness := accepted read start call
  have actual := selected_j read start (chosen read start call) meaning motion X laws
    (((name read start call represented).map X).apply sample)
  have arguments := (chart_name read start call represented X sample).trans
    (congrArg (fun args => args.identity.apply ((site.chart X).apply sample)) witness.selected_arguments.symm)
  exact actual.trans ((congrArg witness.fixed.premises.data.decoded.motive.eliminate arguments).trans
    (congrArg (fun map => map.apply ((site.chart X).apply sample)) witness.fixed.result.expression.compile.exactName).symm)

/-- Read the actual synthesized result in the universal decoded chart. -/
theorem selected_observation (X : P.models.Obj) :
    (memberCoordinates call.result.output).map (site.chart X).thenMap =
      some ((((chosen_at read start call represented meaning motion laws X).thenMap
        ((jValue read start (chosen read start call) meaning motion laws).map X)).thenMap
        (readMotive read start (chosen read start call) meaning X).value).thenMap
        (universeRead (chosen read start call).data.code)) := by
  let kernel := (accepted read start call).fixed.result
  rw [← (accepted read start call).fixed.same, kernel_output]
  have coordinate := congrArg (site.chart X).thenMap (kernel_member_chart kernel)
  apply congrArg some
  refine coordinate.trans (Map.equal_of_apply_eq fun sample => ?_)
  exact congrArg (universeRead (chosen read start call).data.code).apply
    (selected_value read start call represented meaning motion laws X sample).symm

end
end NatCubical.Glue.Sections.SignatureNativePrefixResolvedMemberJCall
