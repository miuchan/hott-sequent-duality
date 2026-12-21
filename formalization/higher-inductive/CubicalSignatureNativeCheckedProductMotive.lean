import CubicalSignatureKaposiKovacsNativeComputedProductCut
import CubicalSignatureNativePrefixMemberJSource

namespace NatCubical.Glue.Sections.SignatureNativeCheckedProductMotive

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context Binder)
open SignatureSurface (Term MemberAt Synthesized)
open SignatureSurface.Binding (motive_succeeds)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedTermIdentity (BasedRead JRead)
open SignatureKaposiKovacsNativeProductResidual (Formation formation_of_checked readFormation)
open SignatureLexicalChartReindex (observeMember decodedMap_observe)
open SignatureBasedSourceReindex (universeRead kernelMember kernel_output kernel_member_chart)

universe u

noncomputable section

variable {host : Host.{u}} {scope : Scope.{u}} {binder : Binder scope.total}
  {token : Nat} {body methodSource : RawTerm}
  (reading : BasedRead host scope binder (.infinitaryProduct token body) methodSource)

/-- Recover the original externally indexed product from the actual
    opened motive check, preserving both native proper-child readings. -/
def formation : Formation host (scope.underMotive binder) token body reading.code :=
  Classical.choose (formation_of_checked host (scope.underMotive binder) token body reading.codeAt)

theorem formation_reads : readFormation host (scope.underMotive binder) token body =
    some ⟨reading.code, formation reading⟩ :=
  Classical.choose_spec (formation_of_checked host (scope.underMotive binder) token body reading.codeAt)

abbrev product := (formation reading).product
abbrev coded := reading.data.decoded
abbrev ordinary := (product reading).domain.pi (product reading).codomain
abbrev compact := SmallDisplayedProducts.fibrant (product reading).domain (product reading).codomain

theorem code_exact : (coded reading).codes = (product reading).form.name :=
  reading.code_exact.trans (congrArg Term.name (formation reading).exact).symm

private theorem decoded_eq : Russell.decodeFibrant (coded reading).codes = compact reading :=
  (congrArg Russell.decodeFibrant (code_exact reading)).trans (product reading).form_decodes

private def encodeNamed (named : Fibrant.{u+1,u} binder.scope) (same : named = compact reading) :
    FamilyMap named.family.projection (ordinary reading).family.projection (Map.identityMap _) :=
  same.symm ▸ (SmallDisplayedProducts.presentation (product reading).domain.family (product reading).codomain.family).encode

private theorem encodeNamed_preserves (named : Fibrant.{u+1,u} binder.scope) (same : named = compact reading) :
    (encodeNamed reading named same).Preserves named.kan (ordinary reading).kan := by
  subst named
  exact (SmallDisplayedProducts.presentation (product reading).domain.family
    (product reading).codomain.family).encode_preserves (ordinary reading).kan

/-- Decode the original compact Russell member as the complete ordinary
    section, with its chosen product composition. -/
def encoding : FamilyMap (coded reading).motive.over (ordinary reading).family.projection (Map.identityMap _) :=
  encodeNamed reading (Russell.decodeFibrant (coded reading).codes) (decoded_eq reading)

theorem encoding_preserves : (encoding reading).Preserves (coded reading).motive.kan (ordinary reading).kan :=
  encodeNamed_preserves reading _ (decoded_eq reading)

private theorem observed_cast {X : Context.{u}} {old next : Map X russellUniverse.{u}}
    (same : old = next) (member : MemberAt old) : observeMember (same ▸ member : MemberAt next) = observeMember member := by
  cases same
  rfl

private theorem project_observation {X Y : Context.{u}} (change : Map Y X) {code : Map X russellUniverse.{u}}
    (member : MemberAt (change.thenMap code)) (selected : Map Y (Russell.decodeFibrant code).family.total)
    (over : ∀ {d} (entry : Y.At d), (selected.apply entry).1 = change.apply entry)
    (same : observeMember member = selected.thenMap (universeRead code)) :
    member.term.name.thenMap (SignatureLexical.decodedMap change code).value = selected := by
  apply Map.equal_of_apply_eq
  intro d entry
  apply (Russell.decoded.reindexLift code).ext
  · exact ((SignatureLexical.decodedMap change code).over (member.term.name.apply entry)).trans
      ((congrArg change.apply (member.atParameter entry)).trans (over entry).symm)
  · exact (congrArg (fun map => map.apply (member.term.name.apply entry)) (decodedMap_observe change code)).trans
      (congrArg (fun map => map.apply entry) same)

structure MethodRead (reading : BasedRead host scope binder (.infinitaryProduct token body) methodSource) where
  code : Map scope.total russellUniverse.{u}
  member : MemberAt code
  read : reading.method = .member code member
  converts : code = binder.refl.thenMap (coded reading).codes

private theorem method_exists : Nonempty (MethodRead reading) := by
  have accepted := (motive_succeeds host.identity binder reading.code reading.method).mp ⟨_, reading.prepared⟩
  cases selected : reading.method with
  | code source =>
    rw [selected] at accepted
    exact False.elim accepted
  | codePath identity proof =>
    rw [selected] at accepted
    exact False.elim accepted
  | member code member =>
    rw [selected] at accepted
    exact ⟨⟨code, member, selected,
      (host.identity.sound accepted).trans (congrArg binder.refl.thenMap reading.code_exact.symm)⟩⟩

/-- Keep the actual bound method prior to conversion, with the proved
    equality to the reflexively specialized code. -/
def originalMethod : MethodRead reading := Classical.choice (method_exists reading)

namespace MethodRead

variable {reading} (method : MethodRead reading)

def specialized : MemberAt (binder.refl.thenMap (coded reading).codes) := method.converts ▸ method.member

def ordinaryName : Map scope.total (ordinary reading).family.total :=
  method.specialized.term.name.thenMap ((SignatureLexical.decodedMap binder.refl (coded reading).codes).value.thenMap
    (encoding reading).value)

theorem ordinaryName_at {d : Nat} (point : scope.total.At d) :
    (method.ordinaryName.apply point).1 = binder.refl.apply point :=
  ((encoding reading).over
    ((SignatureLexical.decodedMap binder.refl (coded reading).codes).value.apply
      (method.specialized.term.name.apply point))).trans
    (((SignatureLexical.decodedMap binder.refl (coded reading).codes).over _).trans
      (congrArg binder.refl.apply (method.specialized.atParameter point)))

theorem reads :
    (coded reading).method.thenMap (encoding reading).value = method.ordinaryName := by
  have observed := (observed_cast method.converts method.member).trans
    (SignatureNativePrefixMemberJSource.BasedRead.lexical_method_chart reading method.read)
  exact (congrArg (fun map => map.thenMap (encoding reading).value)
    (project_observation binder.refl method.specialized (coded reading).method (coded reading).overMethod observed)).symm

end MethodRead

/-- Independent canonical motivation by the original decoded product
    and the original supplied method. -/
def canonical : BasedIdentity.Motive binder.pointed :=
  ⟨(ordinary reading).family.total, (ordinary reading).family.projection, (ordinary reading).kan,
    (originalMethod reading).ordinaryName, (originalMethod reading).ordinaryName_at⟩

private theorem box_exact {d : Nat} (argument : binder.pointed.Based d) :
    (encoding reading).mapBox ((coded reading).motive.box argument) = (canonical reading).box argument := by
  apply Box.ext_components
  · rfl
  · rfl
  · exact congrArg (fun map => map.apply argument.parameter) (originalMethod reading).reads
  · intro _ _ active _
    exact (Extent.empty_elim active).elim

theorem eliminate_exact {d : Nat} (argument : binder.pointed.Based d) :
    (encoding reading).value.apply ((coded reading).motive.eliminate argument) = (canonical reading).eliminate argument :=
  (encoding_preserves reading _ _).trans ((ordinary reading).kan.compose_equal (box_exact reading argument) _ _)

theorem filler_exact {d : Nat} (argument : binder.pointed.Based d) :
    (encoding reading).value.apply ((coded reading).motive.filler argument) = (canonical reading).filler argument :=
  (FamilyMap.Preserves.filling (encoding reading) (encoding_preserves reading)
    (fun _ => ⟨.literal 0 false, rfl⟩) _ _).trans
      ((ordinary reading).kan.cchmFilling.fill_equal (box_exact reading argument) _ _)

abbrev filler {d : Nat} (argument : binder.pointed.Based d) :=
  (encoding reading).value.apply ((coded reading).motive.filler argument)

theorem filler_lower {d : Nat} (argument : binder.pointed.Based d) :
    (ordinary reading).family.total.restrict (filler reading argument) (CubeSub.close false) =
      (originalMethod reading).ordinaryName.apply argument.parameter := by
  exact (congrArg (fun value => (ordinary reading).family.total.restrict value (CubeSub.close false))
    (filler_exact reading argument)).trans
      ((ordinary reading).kan.cchmFilling.lower ((canonical reading).box argument) (Extent.empty_allowed d))

theorem filler_upper {d : Nat} (argument : binder.pointed.Based d) :
    (ordinary reading).family.total.restrict (filler reading argument) (CubeSub.close true) =
      (encoding reading).value.apply ((coded reading).motive.eliminate argument) := by
  exact (congrArg (fun value => (ordinary reading).family.total.restrict value (CubeSub.close true))
    (filler_exact reading argument)).trans
      (((ordinary reading).kan.cchmFilling.upper ((canonical reading).box argument) (Extent.empty_allowed d)).trans
        (eliminate_exact reading argument).symm)

theorem filler_natural {d e : Nat} (argument : binder.pointed.Based d) (sub : CubeSub d e) :
    (ordinary reading).family.total.restrict (filler reading argument) sub.lift =
      filler reading (binder.scope.restrict argument sub) := by
  exact (congrArg (fun value => (ordinary reading).family.total.restrict value sub.lift)
    (filler_exact reading argument)).trans
      (((canonical reading).filler_natural argument sub).trans
        (filler_exact reading (binder.scope.restrict argument sub)).symm)

abbrev fillingBox {d : Nat} (argument : binder.pointed.Based d) := ((canonical reading).box argument).fillingBox

theorem fillingAllowed {d : Nat} (argument : binder.pointed.Based d) :
    Cofibrations.original.allows (fillingBox reading argument).extent :=
  Cofibrations.original.union (Extent.newest_allowed d false)
    (Cofibrations.original.pull (Extent.empty_allowed d) CubeSub.weaken)

theorem filler_coordinate {d e : Nat} (argument : binder.pointed.Based d)
    (sub : CubeSub (d+1) e) (probe : (product reading).domain.family.total.At e)
    (atFiller : (product reading).domain.family.projection.apply probe =
      binder.scope.restrict (filler reading argument).1 sub)
    (atBox : (product reading).domain.family.projection.apply probe =
      binder.scope.restrict (fillingBox reading argument).upper sub) :
    (filler reading argument).2.apply sub probe atFiller =
      (product reading).codomain.kan.compose
        (DependentProduct.codomainBox (product reading).domain.kan ((fillingBox reading argument).pull sub) probe
          (atBox.trans (Box.end_restrict (fillingBox reading argument).parameter sub true)))
        (Cofibrations.original.pull (fillingAllowed reading argument) sub) := by
  have compares (first next : (ordinary reading).family.total.At (d+1)) (same : first = next)
      (atFirst : (product reading).domain.family.projection.apply probe = binder.scope.restrict first.1 sub)
      (atNext : (product reading).domain.family.projection.apply probe = binder.scope.restrict next.1 sub) :
      first.2.apply sub probe atFirst = next.2.apply sub probe atNext := by
    subst next
    rfl
  exact (compares _ _ (filler_exact reading argument) atFiller atBox).trans
    (DependentProduct.kan_apply (product reading).domain.kan (product reading).codomain.kan
      (fillingBox reading argument) (fillingAllowed reading argument) sub probe atBox)

section ActualCall

variable {start : Synthesized scope.total} {endpoint proof : RawTerm}
  (call : JRead host scope start (.infinitaryProduct token body) methodSource endpoint proof)

abbrev outputMember := kernelMember call.result

theorem output_reads :
    call.result.output = .member (call.premises.data.atArguments call.result.arguments.identity) (outputMember call) :=
  kernel_output call.result

/-- The old host member is the actual emitted J result, observed in
    the complete dependent product at its checked argument. -/
def outputName : Map scope.total (ordinary call.premises).family.total :=
  (outputMember call).term.name.thenMap
    ((SignatureLexical.decodedMap call.result.arguments.identity call.premises.data.code).value.thenMap
      (encoding call.premises).value)

theorem outputName_exact :
    outputName call =
      call.result.arguments.identity.thenMap (canonical call.premises).eliminateMap := by
  let code := call.premises.data.code
  let argument := call.result.arguments.identity
  let selected := call.premises.data.elimination call.result.arguments
  have observed := (kernel_member_chart call.result).trans
    (congrArg (fun map => map.thenMap (universeRead code)) call.result.expression.compile.exactName)
  have fitted := project_observation argument (outputMember call) selected
    (call.premises.data.elimination_at call.result.arguments) observed
  have interpreted : selected.thenMap (encoding call.premises).value =
      argument.thenMap (canonical call.premises).eliminateMap :=
    Map.equal_of_apply_eq fun point => eliminate_exact call.premises (argument.apply point)
  exact (congrArg (fun map => map.thenMap (encoding call.premises).value) fitted).trans interpreted

theorem outputName_filler {d : Nat} (parameter : scope.total.At d) :
    (ordinary call.premises).family.total.restrict (filler call.premises (call.result.arguments.identity.apply parameter))
      (CubeSub.close true) = (outputName call).apply parameter :=
  (filler_upper call.premises (call.result.arguments.identity.apply parameter)).trans
    ((eliminate_exact call.premises (call.result.arguments.identity.apply parameter)).trans
      (congrArg (fun map => map.apply parameter) (outputName_exact call)).symm)

end ActualCall

end
end NatCubical.Glue.Sections.SignatureNativeCheckedProductMotive
