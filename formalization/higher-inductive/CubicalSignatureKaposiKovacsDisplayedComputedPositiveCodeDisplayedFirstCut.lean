import CubicalSignatureKaposiKovacsDisplayedComputedPositiveCodeActualProducerReplay
import CubicalSignatureKaposiKovacsDisplayedComputedPositiveCodeNativeExample
import CubicalSignatureKaposiKovacsDisplayedComputedDoubleProductFirstCutExample
import CubicalSignatureKaposiKovacsDisplayedRetainedCut

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedComputedPositiveCodeExample

open SignatureIdentityCompiler (Context)
open SignatureSurface (MemberAt)
open SignatureExternalProducts (Product)
open SignatureKaposiKovacsSyntax (RawTerm Host)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open SignatureKaposiKovacsDisplayedExternal (sourceArgument smallProduct)
open SignatureKaposiKovacsDisplayedInfinitaryCodes
open SignatureKaposiKovacsDisplayedVaryingJ (promoteWitness)
open SignatureKaposiKovacsDisplayedComputedDoubleProductApplyExample (base pullArgument_compose_projects)

noncomputable section

namespace DisplayedCuts

theorem outer_external_read : host.external.type outerShownScope.base 7 = some outerExternal := rfl

def outerOrigin : ProductOrigin host :=
  openedMemberProduct outerDomain outerPoint outer_external_read actualProducedCode

variable {selected : Reading host outerErase functionSource} (keep : CoreProductResidual selected outerOrigin)

theorem outer_product_exact : smallProduct (scope := outerOrigin.scope) (domain := outerExternal)
    outerOrigin.body.code = outerProduct chosenMethod :=
  congrArg (smallProduct (scope := outerShownScope) (domain := outerExternal)) actual_produced_code_native

theorem outer_fits :
    (units base).reindex scope.parameters = (RetainedCut.original (origin := outerOrigin)).domain.reindex keep.native :=
  (units_reindex scope.parameters).trans
    (((congrArg (fun (family : Fibrant.{1,0} outerOrigin.scope.total) => family.reindex keep.native)
      (units_reindex outerOrigin.scope.parameters)).trans (units_reindex keep.native)).symm)

theorem outer_head (native : keep.native = actualOuterHead.substitution) :
    RawTerm.readComputedProduct host scope functionSource = some (RetainedCut.head keep) := by
  have legacy := congrArg (Option.map Host.ComputedProductProvenance.head) outer_origin_reads
  change RawTerm.readComputedProduct host scope functionSource = some actualOuterHead at legacy
  have same : RetainedCut.head keep = actualOuterHead := by
    change (⟨outerScope.total, smallProduct (scope := outerShownScope) (domain := outerExternal) actualProducedCode.code,
      keep.native⟩ : Host.ComputedProductHead scope) = _
    let packed (product : Product outerScope.total) (change : Map scope.total outerScope.total) :
        Host.ComputedProductHead scope := ⟨outerScope.total, product, change⟩
    exact (congrArg (fun product => packed product keep.native) outer_product_exact).trans
      (congrArg (packed (outerProduct chosenMethod)) native)
  exact legacy.trans (congrArg some same.symm)

theorem outer_parameter (native : keep.native = actualOuterHead.substitution) :
    keep.native.thenMap outerOrigin.scope.parameters = scope.parameters := by
  have valid : actualOuterHead.substitution.thenMap outerOrigin.scope.parameters = scope.parameters :=
    (congrArg (fun (map : Map base outerScope.total) => map.thenMap outerBinder.forget) outer_native_substitution).trans
      (Map.equal_of_apply_eq outerBinder.refl_over)
  exact (congrArg (fun map => map.thenMap outerOrigin.scope.parameters) native).trans valid

abbrev unitArgument := singleton base

theorem outer_argument_reads (native : keep.native = actualOuterHead.substitution) :
    RetainedCut.bodySite keep unitArgument (outer_fits keep) =
      keep.native.thenMap (sourceArgument outerOrigin.scope outerOrigin.domain unitArgument).term.name := by
  exact pullArgument_compose_projects outerOrigin.scope.parameters keep.native scope.parameters
    (outer_parameter keep native) unitArgument

theorem no_head {code : Map scope.total russellUniverse.{0}} (member : MemberAt code) (token : Nat) :
    host.smallApplyWithOrigin scope (.core (.member code member)) token = none := by
  refine (host.smallApplyWithOrigin_eq_none_iff scope (.core (.member code member)) token).mpr
    ⟨?_, host.smallApplyAtOrigin_core scope (.member code member) token⟩
  unfold Host.smallApply
  cases host.external.term scope.base token with
  | none => rfl
  | some result => cases result; rfl

variable (native : keep.native = actualOuterHead.substitution)
  (checked : RawTerm.elaborate host scope functionSource = some (.core (.member selected.ordinaryCode selected.ordinaryMember)))

include native checked in
theorem outer_native_cut :
    RawTerm.elaborate host scope firstApplication = some (.core (.member
      (RetainedCut.code keep unitArgument (outer_fits keep)) (RetainedCut.member keep unitArgument (outer_fits keep)))) :=
  RetainedCut.checked_native keep unitArgument (outer_fits keep) (outer_head keep native) checked
    (no_head selected.ordinaryMember 4) rfl

def firstDisplayed : Reading host outerErase firstApplication :=
  RetainedCut.displayed keep unitArgument (outer_fits keep) unitArgument (outer_argument_reads keep native)
    (outer_native_cut keep native checked)

theorem first_displayed_reads :
    keep.selection.readApplication 4 = some (firstDisplayed keep native checked) :=
  RetainedCut.displayed_reads keep unitArgument (outer_fits keep) unitArgument (outer_argument_reads keep native)
    (outer_native_cut keep native checked) rfl

theorem first_displayed_predicate :
    SignatureKaposiKovacsDisplayedInfinitaryCodes.selectedPredicate (firstDisplayed keep native checked) =
      (keep.selection.bodyParameter unitArgument).thenMap (promoteWitness outerOrigin.body.witness) :=
  RetainedCut.displayed_selected keep unitArgument (outer_fits keep) unitArgument (outer_argument_reads keep native)
    (outer_native_cut keep native checked)

end DisplayedCuts
end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedComputedPositiveCodeExample
