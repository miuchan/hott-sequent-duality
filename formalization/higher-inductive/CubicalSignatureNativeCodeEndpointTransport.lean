import CubicalSignatureNativePrefixCodeJSource

namespace NatCubical.Glue.Sections.SignatureNativeCodeEndpointTransport

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Binder Context)
open SignatureSurface (MemberAt Term)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativePrefixCodeJSource (Elimination)
open SignatureBasedSourceReindex (universeRead kernelMember kernel_output memberCoordinates)
open SignatureLexicalChartReindex (observeMember)

universe u

noncomputable section

variable {host : Host.{u}} {scope : Scope.{u}} {start motive method endpoint proof : RawTerm}
variable (found : Elimination host scope start motive method endpoint proof)

abbrev data := found.fixed.premises.data
abbrev argument := found.fixed.result.arguments

abbrev endpointCode := (SignatureLexical.boundCodeLine found.first.name).endpoint true

theorem opened_endpoint :
    RawTerm.code host (scope.underMotive found.binder) (.variable 1) = some (Term.named (endpointCode found)) :=
  rfl

/-- The ordinary endpoint-code motive is recognized from its original
    lexical read. Its chosen fibre name is the actual opened endpoint. -/
theorem endpoint_code_of_source (atEndpoint : motive = .variable 1) :
    (data found).code = endpointCode found := by
  have reads := (congrArg (RawTerm.code host (scope.underMotive found.binder)) atEndpoint).trans
    (opened_endpoint found)
  exact found.fixed.premises.code_exact.trans
    (congrArg Term.name (Option.some.inj (found.fixed.premises.codeAt.symm.trans reads)))

private theorem contraction_reads {d : Nat} (point : found.binder.pointed.Based d) :
    (endpointCode found).apply (found.binder.pointed.contraction point) = point.path.2 := by
  let family := found.binder.pointed.total
  have value : family.restrict (family.restrict point.path (Connection.diagonal d)) (CubeSub.close true) = point.path := by
    rw [family.compose]
    exact (family.congruent point.path Connection.diagonal_upper).trans (family.identity point.path)
  exact congrArg (fun (entry : family.At (d+1)) => entry.2) value

private abbrev decode : FamilyMap (data found).family.family.projection Russell.decoded.projection (data found).code :=
  Russell.decoded.reindexFamilyMap (data found).code

private theorem decode_preserves :
    (decode found).Preserves (data found).family.kan Russell.decodedKan :=
  (⟨Russell.decoded, Russell.decodedKan⟩ : Fibrant.{u+1,u} russellUniverse.{u}).reindex_preserves (data found).code

/-- Observe the native method in the original Russell family. -/
abbrev originalMethod : Map scope.total Russell.decoded.total :=
  (data found).method.thenMap (decode found).value

theorem original_method_name {type : Map scope.total russellUniverse.{u}} {member : MemberAt type}
    (read : found.fixed.premises.method = .member type member) :
    originalMethod found = observeMember member :=
  (SignatureNativePrefixMemberJSource.BasedRead.lexical_method_chart found.fixed.premises read).symm

abbrev nativeBox {d : Nat} (parameter : scope.total.At d) :=
  (data found).decoded.motive.box ((argument found).identity.apply parameter)

abbrev ambientBox {d : Nat} (parameter : scope.total.At d) :=
  (decode found).mapBox (nativeBox found parameter)

/-- At an endpoint-code motive the complete ambient box follows the
    actual selected path of codes, including its exterior restrictions. -/
theorem ambient_parameter (named : (data found).code = endpointCode found) {d : Nat} (parameter : scope.total.At d) :
    (ambientBox found parameter).parameter = found.selected.line.value parameter := by
  let point := (argument found).identity.apply parameter
  exact (congrArg (fun map => map.apply (found.binder.pointed.contraction point)) named).trans
    ((contraction_reads found point).trans
      ((congrArg (fun arguments => (arguments.identity.apply parameter).path.2) found.selected_arguments).trans
        (found.selected.arguments_whole parameter)))

theorem ambient_cap {d : Nat} (parameter : scope.total.At d) :
    (ambientBox found parameter).cap = (originalMethod found).apply parameter :=
  congrArg (originalMethod found).apply ((argument found).parameter_at parameter)

def filler {d : Nat} (parameter : scope.total.At d) : Russell.decoded.total.At (d+1) :=
  (decode found).value.apply ((data found).decoded.motive.filler ((argument found).identity.apply parameter))

/-- The entire native J filler is literal Russell transport of its
    actual method along the box formed from the original whole code path. -/
theorem filler_exact {d : Nat} (parameter : scope.total.At d) :
    filler found parameter = Russell.decodedKan.cchmFilling.fill (ambientBox found parameter) (Extent.empty_allowed d) :=
  FamilyMap.Preserves.filling (decode found) (decode_preserves found)
    (fun _ => ⟨.literal 0 false, rfl⟩) (nativeBox found parameter) (Extent.empty_allowed d)

theorem filler_over (named : (data found).code = endpointCode found) {d : Nat} (parameter : scope.total.At d) :
    Russell.decoded.projection.apply (filler found parameter) = found.selected.line.value parameter :=
  (congrArg Russell.decoded.projection.apply (filler_exact found parameter)).trans
    ((Russell.decodedKan.cchmFilling.atParameter _ _).trans (ambient_parameter found named parameter))

theorem filler_lower {d : Nat} (parameter : scope.total.At d) :
    Russell.decoded.total.restrict (filler found parameter) (CubeSub.close false) =
      (originalMethod found).apply parameter :=
  (congrArg (fun member => Russell.decoded.total.restrict member (CubeSub.close false))
    (filler_exact found parameter)).trans
      ((Russell.decodedKan.cchmFilling.lower _ _).trans (ambient_cap found parameter))

/-- Observe the actual ordinary member returned by the unmodified
    lexical kernel. -/
abbrev emitted := kernelMember found.fixed.result

theorem output_read :
    found.call.result.output = .member ((data found).atArguments (argument found).identity) (emitted found) :=
  found.fixed.same.symm.trans (kernel_output found.fixed.result)

theorem filler_upper {d : Nat} (parameter : scope.total.At d) :
    Russell.decoded.total.restrict (filler found parameter) (CubeSub.close true) =
      (observeMember (emitted found)).apply parameter := by
  have native := found.result_observation
  rw [output_read, ← found.selected_arguments] at native
  have atPoint := congrArg (fun map => map.apply parameter) (Option.some.inj native)
  have upper : (decode found).value.apply ((data found).decoded.motive.eliminate ((argument found).identity.apply parameter)) =
      (observeMember (emitted found)).apply parameter := atPoint.symm
  exact ((decode found).value.natural _ (CubeSub.close true)).trans
    ((congrArg (decode found).value.apply ((data found).decoded.motive.kan.cchmFilling.upper _ _)).trans upper)

theorem filler_natural {d e : Nat} (parameter : scope.total.At d) (sub : CubeSub d e) :
    Russell.decoded.total.restrict (filler found parameter) sub.lift =
      filler found (scope.total.restrict parameter sub) :=
  ((decode found).value.natural _ sub.lift).trans
    (congrArg (decode found).value.apply
      (((data found).decoded.motive.filler_natural ((argument found).identity.apply parameter) sub).trans
        (congrArg (data found).decoded.motive.filler ((argument found).identity.natural parameter sub))))

/-- Both original signed code restrictions are exactly the projected
    ends of the emitted transport line. -/
theorem filler_signed_code (named : (data found).code = endpointCode found) {d : Nat}
    (parameter : scope.total.At d) (side : Bool) :
    Russell.decoded.projection.apply (Russell.decoded.total.restrict (filler found parameter) (CubeSub.close side)) =
      (if side then found.selected.reached.name else found.first.name).apply parameter := by
  have whole := (Russell.decoded.projection.natural (filler found parameter) (CubeSub.close side)).symm.trans
    (congrArg (fun code => russellUniverse.restrict code (CubeSub.close side)) (filler_over found named parameter))
  cases side
  · exact whole.trans ((found.selected.line.end_at parameter false).trans
      (congrArg (fun line => line.apply parameter) found.selected.left_face))
  · exact whole.trans ((found.selected.line.end_at parameter true).trans
      (congrArg (fun line => line.apply parameter) found.selected.right_face))

end
end NatCubical.Glue.Sections.SignatureNativeCodeEndpointTransport
