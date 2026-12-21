import CubicalSignatureNativeCheckedProductMotive

namespace NatCubical.Glue.Sections.SignatureNativeComputedProductMotives

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Binder)
open SignatureSurface (Synthesized)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedTermIdentity (BasedRead JRead)
open SignatureExternalProducts (Product)
open SignatureBasedSourceReindex (kernelMember kernel_output kernel_member_chart universeRead)
open SignatureLexicalChartReindex (decodedMap_observe)

universe u

noncomputable section

variable {host : Host.{u}} {scope : Scope.{u}} {binder : Binder scope.total}
variable {written method : RawTerm} (reading : BasedRead host scope binder written method)

/-- A small product identified with the code returned by the actual
    lexical motive read. The source may compute this name by a cut. -/
structure Selected (reading : BasedRead host scope binder written method) where
  product : Product binder.scope
  code_exact : reading.code.name = product.form.name

variable {reading} (selected : Selected reading)

abbrev coded (reading : BasedRead host scope binder written method) := reading.data.decoded
abbrev ordinary := selected.product.domain.pi selected.product.codomain

private abbrev compact := SmallDisplayedProducts.fibrant selected.product.domain selected.product.codomain

theorem checked_code_name : (coded reading).codes = selected.product.form.name :=
  reading.code_exact.trans selected.code_exact

private theorem decoded_eq : Russell.decodeFibrant (coded reading).codes = compact selected :=
  (congrArg Russell.decodeFibrant (checked_code_name selected)).trans selected.product.form_decodes

private def encodeNamed (named : Fibrant.{u+1,u} binder.scope) (same : named = compact selected) :
    FamilyMap named.family.projection (ordinary selected).family.projection (Map.identityMap _) :=
  same.symm ▸ (SmallDisplayedProducts.presentation selected.product.domain.family selected.product.codomain.family).encode

private theorem encodeNamed_preserves (named : Fibrant.{u+1,u} binder.scope) (same : named = compact selected) :
    (encodeNamed selected named same).Preserves named.kan (ordinary selected).kan := by
  subst named
  exact (SmallDisplayedProducts.presentation selected.product.domain.family
    selected.product.codomain.family).encode_preserves (ordinary selected).kan

def encode : FamilyMap (coded reading).motive.over (ordinary selected).family.projection (Map.identityMap _) :=
  encodeNamed selected (Russell.decodeFibrant (coded reading).codes) (decoded_eq selected)

theorem encode_preserves : (encode selected).Preserves (coded reading).motive.kan (ordinary selected).kan :=
  encodeNamed_preserves selected _ (decoded_eq selected)

/-- The canonical dependent product adopts the exact prepared native
    method, now regarded as an ordinary dependent section. -/
def canonical : BasedIdentity.Motive binder.pointed :=
  ⟨(ordinary selected).family.total, (ordinary selected).family.projection, (ordinary selected).kan,
    (coded reading).method.thenMap (encode selected).value,
    fun point => ((encode selected).over ((coded reading).method.apply point)).trans ((coded reading).overMethod point)⟩

private theorem box_exact {d : Nat} (argument : binder.pointed.Based d) :
    (encode selected).mapBox ((coded reading).motive.box argument) = (canonical selected).box argument := by
  apply Box.ext_components
  · rfl
  · rfl
  · rfl
  · intro _ _ active _
    exact (Extent.empty_elim active).elim

theorem eliminate_exact {d : Nat} (argument : binder.pointed.Based d) :
    (encode selected).value.apply ((coded reading).motive.eliminate argument) =
      (canonical selected).eliminate argument :=
  (encode_preserves selected _ _).trans ((ordinary selected).kan.compose_equal (box_exact selected argument) _ _)

theorem filler_exact {d : Nat} (argument : binder.pointed.Based d) :
    (encode selected).value.apply ((coded reading).motive.filler argument) = (canonical selected).filler argument :=
  (FamilyMap.Preserves.filling (encode selected) (encode_preserves selected)
    (fun _ => ⟨.literal 0 false, rfl⟩) _ _).trans
      ((ordinary selected).kan.cchmFilling.fill_equal (box_exact selected argument) _ _)

theorem filler_natural {d e : Nat} (argument : binder.pointed.Based d) (sub : CubeSub d e) :
    (ordinary selected).family.total.restrict
      ((encode selected).value.apply ((coded reading).motive.filler argument)) sub.lift =
        (encode selected).value.apply ((coded reading).motive.filler (binder.scope.restrict argument sub)) :=
  (congrArg (fun member => (ordinary selected).family.total.restrict member sub.lift) (filler_exact selected argument)).trans
    (((canonical selected).filler_natural argument sub).trans
      (filler_exact selected (binder.scope.restrict argument sub)).symm)

section Result

variable (kernel : SignatureBasedJReplay.KernelResult reading.data)

abbrev resultCode := reading.data.atArguments kernel.arguments.identity

theorem emitted_code :
    ((selected.product.reindex kernel.arguments.identity).form.name) = resultCode kernel :=
  (selected.product.form_reindex kernel.arguments.identity).trans
    (congrArg kernel.arguments.identity.thenMap (checked_code_name selected).symm)

theorem emitted_member : kernel.output = .member (resultCode kernel) (kernelMember kernel) :=
  kernel_output kernel

/-- Name the actual member emitted by the original kernel in the
    ordinary product, using its original simultaneous substitution. -/
def outputName : Map scope.total (ordinary selected).family.total :=
  (kernelMember kernel).term.name.thenMap
    ((SignatureLexical.decodedMap kernel.arguments.identity reading.data.code).value.thenMap (encode selected).value)

private theorem emitted_projects :
    (kernelMember kernel).term.name.thenMap (SignatureLexical.decodedMap kernel.arguments.identity reading.data.code).value =
      reading.data.elimination kernel.arguments := by
  apply Map.equal_of_apply_eq
  intro d parameter
  let member := (kernelMember kernel).term.name.apply parameter
  apply (Russell.decoded.reindexLift reading.data.code).ext
  · exact ((SignatureLexical.decodedMap kernel.arguments.identity reading.data.code).over member).trans
      ((congrArg kernel.arguments.identity.apply ((kernelMember kernel).atParameter parameter)).trans
        (reading.data.elimination_at kernel.arguments parameter).symm)
  · exact (congrArg (fun map => map.apply member) (decodedMap_observe kernel.arguments.identity reading.data.code)).trans
      (congrArg (fun map => map.apply parameter) ((kernel_member_chart kernel).trans
        (congrArg (fun map => map.thenMap (universeRead reading.data.code)) kernel.expression.compile.exactName)))

theorem output_exact :
    outputName selected kernel = kernel.arguments.identity.thenMap (canonical selected).eliminateMap :=
  (congrArg (fun map => map.thenMap (encode selected).value) (emitted_projects kernel)).trans
    (Map.equal_of_apply_eq fun point => eliminate_exact selected (kernel.arguments.identity.apply point))

/-- The native whole filler, encoded by its computed Π name, ends in
    precisely the emitted member, in the same ordinary coordinates. -/
theorem filler_top {d : Nat} (point : scope.total.At d) :
    (ordinary selected).family.total.restrict
      ((encode selected).value.apply ((coded reading).motive.filler (kernel.arguments.identity.apply point)))
      (CubeSub.close true) = (outputName selected kernel).apply point := by
  let argument := kernel.arguments.identity.apply point
  exact (congrArg (fun member => (ordinary selected).family.total.restrict member (CubeSub.close true))
    (filler_exact selected argument)).trans
      (((ordinary selected).kan.cchmFilling.upper ((canonical selected).box argument) (Extent.empty_allowed d)).trans
        (congrArg (fun map => map.apply point) (output_exact selected kernel)).symm)

end Result

end
end NatCubical.Glue.Sections.SignatureNativeComputedProductMotives
