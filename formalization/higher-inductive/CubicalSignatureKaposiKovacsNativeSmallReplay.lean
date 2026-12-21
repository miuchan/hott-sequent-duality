import CubicalSignatureKaposiKovacsNativeExternalReplay
import CubicalSignatureSmallExternalRecheck

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsNativeSmallReplay

open SignatureIdentityCompiler (Context)
open SignatureSurface (MemberAt)
open SignatureExternalProducts (Argument Product ProductHead)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsSyntax.ExternalTheory (pullArgument)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsExternalParameterReplay (ScopeChange)
open SignatureLexicalTypeClosure (Value)
open SignatureLexicalRecheckAssembly (ReadAgrees)
open SignatureFormedValueReplay (CoreChart ValueChart coreReads)
open SignatureLexicalChartReindex (MemberChart observeMember)
open SignatureSmallExternalRecheck (forwardFunction forwardFunction_observe smallCut_chart)

universe u

noncomputable section

variable {source target : Host.{u}} {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}
  (kernel : Kernel source target Admits)
variable {old next : Scope.{u}} (change : ScopeChange old next) (admitted : Admits change.base)

private theorem cast_argument_fibre {C : Context.{u}} {first second : Fibrant.{u+1,u} C}
    (same : first = second) (value : Argument first) {d : Nat} (point : C.At d) :
    HEq ((show Argument second from same ▸ value).term.name.apply point).2 (value.term.name.apply point).2 := by
  cases same
  rfl

section Argument

variable (product : Product old.total) (external : Fibrant.{u+1,u} old.base) (arg : Argument external)
  (selected : external.reindex old.parameters = product.domain)

include selected in
theorem argument_type :
    (change.nextExternal external).reindex next.parameters = (product.reindex change.rename.change).domain :=
  (change.domain_eq external).symm.trans (congrArg (fun domain => domain.reindex change.rename.change) selected)

abbrev originalArgument : Argument product.domain := selected ▸ pullArgument old.parameters arg

abbrev targetArgument : Argument (product.reindex change.rename.change).domain :=
  argument_type change product external selected ▸ pullArgument next.parameters (change.externalArgument external arg)

/-- The two independent native argument conversions read the same
    whole chosen external section. -/
theorem argument_name :
    product.originalArgument change.rename.change (targetArgument change product external arg selected) =
      change.rename.change.thenMap (originalArgument product external arg selected).term.name := by
  apply Map.equal_of_apply_eq
  intro degree point
  let earlier := originalArgument product external arg selected
  let later := targetArgument change product external arg selected
  have oldFibre := cast_argument_fibre selected (pullArgument old.parameters arg) (change.rename.change.apply point)
  have newFibre := cast_argument_fibre (argument_type change product external selected)
    (pullArgument next.parameters (change.externalArgument external arg)) point
  have named := congrArg (fun map => map.apply point) (change.external_argument_named external arg)
  have actual := ((external.reindex old.parameters).family.realizedMap_value change.rename.change
    (congrArg Fibrant.family (change.domain_eq external)) _).symm.trans (Sigma.ext_iff.mp named).2
  exact Sigma.ext
    ((congrArg change.rename.change.apply (later.over point)).trans (earlier.over (change.rename.change.apply point)).symm)
    (newFibre.trans (actual.trans oldFibre.symm))

end Argument

section Head

variable {firstCode : Map old.total russellUniverse.{u}} {nextCode : Map next.total russellUniverse.{u}}

def movedHead (head : ProductHead firstCode) (named : nextCode = change.rename.change.thenMap firstCode) : ProductHead nextCode :=
  ⟨head.product.reindex change.rename.change,
    (head.product.form_reindex change.rename.change).trans ((congrArg change.rename.change.thenMap head.formed).trans named.symm)⟩

end Head

/-- The current-head host table selects the actual reindexed product.
    This is a law about the two native lookup options. -/
def CurrentHeads (source target : Host.{u}) (change : ScopeChange old next) : Prop :=
  ∀ {firstCode : Map old.total russellUniverse.{u}} {nextCode : Map next.total russellUniverse.{u}}
    (named : nextCode = change.rename.change.thenMap firstCode) {head : ProductHead firstCode},
    source.smallProduct old.total firstCode = some head →
      target.smallProduct next.total nextCode = some (movedHead change head named)

private theorem observe_cast {C : Context.{u}} {first next : Map C russellUniverse.{u}}
    (same : first = next) (member : MemberAt first) :
    observeMember (same ▸ member : MemberAt next) = observeMember member := by
  cases same
  rfl

theorem functions_along {firstCode : Map old.total russellUniverse.{u}} {nextCode : Map next.total russellUniverse.{u}}
    {first : MemberAt firstCode} {nextMember : MemberAt nextCode} (chart : MemberChart change.rename.change first nextMember)
    (oldHead : ProductHead firstCode)
    (nextName : (oldHead.product.reindex change.rename.change).form.name = nextCode) :
    MemberChart change.rename.change (oldHead.formed.symm ▸ first)
      (forwardFunction oldHead.product change.rename.change (nextName.symm ▸ nextMember)) := by
  let normalized : MemberAt (oldHead.product.reindex change.rename.change).form.name := nextName.symm ▸ nextMember
  refine ⟨rfl, (forwardFunction_observe oldHead.product change.rename.change normalized).trans ?_⟩
  exact (observe_cast (oldHead.product.form_reindex change.rename.change) normalized).trans
    ((observe_cast nextName.symm nextMember).trans
      (chart.observed.trans (congrArg change.rename.change.thenMap (observe_cast oldHead.formed.symm first).symm)))

include kernel admitted in
/-- The current native small cut is selected and rebuilt by actual
    target head and argument reads, and retains the dependent result. -/
theorem currentApply_recheck (heads : CurrentHeads source target change)
    {first shifted : Value _} (values : ValueChart change.rename.change first shifted) (token : Nat) :
    ReadAgrees (ValueChart change.rename.change) (source.smallApply old first token)
      (target.smallApply next shifted token) := by
  intro result read
  obtain ⟨domain, arg, code, member, head, aligns, tokenAt, erases, headAt, rfl⟩ :=
    (Host.smallApply_iff source old first token result).mp read
  obtain ⟨native, movedErases, chart⟩ := coreReads.erase values (.member code member) erases
  cases chart with
  | @member _ nextCode _ nextMember chart =>
    let targetHead := movedHead change head chart.code_exact
    let moved := targetArgument change head.product domain arg aligns
    have targetRead := (Host.smallApply_iff target next shifted token (.core (targetHead.apply nextMember moved))).mpr
      ⟨change.nextExternal domain, change.externalArgument domain arg, nextCode, nextMember, targetHead,
        argument_type change head.product domain aligns, kernel.arguments admitted tokenAt, movedErases,
        heads chart.code_exact headAt, rfl⟩
    have cut := smallCut_chart head.product change.rename.change (head.formed.symm ▸ member)
      (targetHead.formed.symm ▸ nextMember) (functions_along change chart head targetHead.formed)
      (originalArgument head.product domain arg aligns) moved (argument_name change head.product domain arg aligns)
    exact ⟨.core (targetHead.apply nextMember moved), targetRead, .core (.member cut)⟩

include kernel admitted in
/-- If the original native small cut used the current head, the moved
    raw application rechecks without a fallback or miss premise. -/
theorem infinitaryApply_current_recheck (heads : CurrentHeads source target change)
    {function movedFunction : RawTerm} {token : Nat}
    (functions : ReadAgrees (ValueChart change.rename.change) (RawTerm.elaborate source old function)
      (RawTerm.elaborate target next movedFunction))
    {first result : Value old.total}
    (firstAt : RawTerm.elaborate source old function = some first)
    (cut : source.smallApply old first token = some result) :
    ∃ moved, RawTerm.elaborate target next (.infinitaryApply movedFunction token) = some moved ∧
      ValueChart change.rename.change result moved := by
  obtain ⟨shifted, shiftedAt, values⟩ := functions first firstAt
  obtain ⟨result', cut', chart⟩ := currentApply_recheck kernel change admitted heads values token result cut
  exact ⟨result', RawTerm.infinitary_apply_of_current target next shiftedAt cut', chart⟩

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsNativeSmallReplay
