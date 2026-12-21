import CubicalSignatureFormedValueReplay
import CubicalSignatureMemberConversionReplay
import CubicalSignatureMovingExternalApplicationReplay

namespace NatCubical.Glue.Sections.SignatureMovingPositiveApplicationReplay

open SignatureIdentityCompiler (Context)
open SignatureSurface (Host MemberAt Synthesized Term)
open SignatureLexicalTypeClosure (TypeForm Value)
open SignatureLargeApplication (Over decodedArgument decodedArgument_at)
open SignatureLexicalChartReindex (MemberChart observeMember decodedMap_observe)
open SignatureBoundDecodedReplay (decodedSquare_observe)
open SignatureFormationProductReplay (Cartesian)
open SignatureFormationRecheck (FormationChart)
open SignatureFormedValueReplay (BoundChart ValueChart CoreChart coreReads)
open SignatureLexicalRecheckAssembly (ReadAgrees)
open SignatureMemberConversionReplay (ConversionReplay member_replays)

universe u

noncomputable section

variable {Γ Δ X Y : Context.{u}}

section Domain

variable (change : Map Δ Γ) (base : Map Y X)
  (oldCode : Term X russellUniverse.{u}) (newCode : Term Y russellUniverse.{u})
  (codes : newCode.name = base.thenMap oldCode.name)
  {prior : Map Γ X} {later : Map Δ Y}
  (parameters : later.thenMap base = change.thenMap prior)

include codes parameters in

theorem expected_code :
    later.thenMap newCode.name = change.thenMap (prior.thenMap oldCode.name) := by
  calc
    later.thenMap newCode.name = later.thenMap (base.thenMap oldCode.name) := congrArg later.thenMap codes
    _ = (later.thenMap base).thenMap oldCode.name := Map.equal_of_apply_eq fun _ => rfl
    _ = (change.thenMap prior).thenMap oldCode.name := congrArg (fun map => map.thenMap oldCode.name) parameters
    _ = change.thenMap (prior.thenMap oldCode.name) := Map.equal_of_apply_eq fun _ => rfl

include parameters in

/-- Converted arguments project to the original complete decoded
member even when the historical base of their codes moves. -/
theorem decodedArgument_project
    (old : MemberAt (prior.thenMap oldCode.name)) (next : MemberAt (later.thenMap newCode.name))
    (observed : observeMember next = change.thenMap (observeMember old)) :
    (decodedArgument later newCode next).name.thenMap (Cartesian.decoded base oldCode newCode codes).map.value =
      change.thenMap (decodedArgument prior oldCode old).name := by
  let first := decodedArgument prior oldCode old
  let shifted := decodedArgument later newCode next
  let domainMap := (Cartesian.decoded base oldCode newCode codes).map
  let oldRead := (Russell.decoded.reindexFamilyMap oldCode.name).value
  let newRead := (Russell.decoded.reindexFamilyMap newCode.name).value
  have domainReads : domainMap.value.thenMap oldRead = newRead := by
    change (Cartesian.decoded base oldCode newCode codes).map.value.thenMap oldRead = newRead
    rw [Cartesian.decoded_map]
    exact decodedSquare_observe base oldCode newCode codes
  have firstRead : first.name.thenMap oldRead = observeMember old :=
    congrArg old.term.name.thenMap (decodedMap_observe prior oldCode.name)
  have nextRead : shifted.name.thenMap newRead = observeMember next :=
    congrArg next.term.name.thenMap (decodedMap_observe later newCode.name)
  apply Map.equal_of_apply_eq
  intro degree point
  apply (Russell.decoded.reindexLift oldCode.name).ext
  · exact (domainMap.over (shifted.name.apply point)).trans
      ((congrArg base.apply (decodedArgument_at later newCode next point)).trans
        ((congrArg (fun map => map.apply point) parameters).trans
          (decodedArgument_at prior oldCode old (change.apply point)).symm))
  · exact (congrArg (fun map => map.apply (shifted.name.apply point)) domainReads).trans
      ((congrArg (fun map => map.apply point) nextRead).trans
        ((congrArg (fun map => map.apply point) observed).trans
          (congrArg (fun map => map.apply (change.apply point)) firstRead).symm))

end Domain

section NativeProduct

open SignatureMovingExternalApplicationReplay (applyAt_chart)

variable (source target : Host.{u}) (converts : ConversionReplay source target)
  (change : Map Δ Γ) {base : Map Y X}
  {oldDomain : Term X russellUniverse.{u}} {newDomain : Term Y russellUniverse.{u}}
  {oldBody : TypeForm (Russell.decodeFibrant oldDomain.name).family.total}
  {newBody : TypeForm (Russell.decodeFibrant newDomain.name).family.total}
  (codes : newDomain.name = base.thenMap oldDomain.name)
  (body : FormationChart (Cartesian.decoded base oldDomain newDomain codes).map.value oldBody newBody)
  {prior : Map Γ X} {later : Map Δ Y}
  {oldFunction : Term Γ (TypeForm.inductiveProduct oldDomain oldBody).formed.total}
  {newFunction : Term Δ (TypeForm.inductiveProduct newDomain newBody).formed.total}
  {oldWithin : Over (TypeForm.inductiveProduct oldDomain oldBody).formed.projection prior oldFunction}
  {newWithin : Over (TypeForm.inductiveProduct newDomain newBody).formed.projection later newFunction}
  (parameters : later.thenMap base = change.thenMap prior)
  (named : newFunction.name.thenMap
    ((Cartesian.decoded base oldDomain newDomain codes).product body.cartesian).map.value =
      change.thenMap oldFunction.name)

set_option hygiene false in
local notation "Before" => Value.bound ⟨X, .inductiveProduct oldDomain oldBody, prior⟩ oldFunction oldWithin
set_option hygiene false in
local notation "After" => Value.bound ⟨Y, .inductiveProduct newDomain newBody, later⟩ newFunction newWithin

include converts codes body parameters named in
/-- The two native positive cuts keep the actual rechecked dependent
codomain. Erasure and conversion concerns are local to the selected
operand, and the product cut is derived from the displayed comparison. -/
theorem positiveApply_product_replay {argument : Value Γ} {nextArgument : Value Δ}
    (related : ValueChart change argument nextArgument) :
    ReadAgrees (ValueChart change) (Value.positiveApply source (Before) argument)
      (Value.positiveApply target (After) nextArgument) := by
  intro result found
  obtain ⟨domain, member, first, erased, checked, cut⟩ :=
    (Value.positiveApply_product_iff source prior oldDomain oldBody oldFunction oldWithin argument result).mp found
  obtain ⟨targetCore, targetRead, coreChart⟩ := coreReads.erase related _ erased
  cases coreChart with
  | @member oldCode newCode oldMember newMember chart =>
    obtain ⟨converted, targetConversion, memberChart⟩ := member_replays source target converts change chart
      (expected_code change base oldDomain newDomain codes parameters) checked
    let oldArgument := decodedArgument prior oldDomain first
    let shifted := decodedArgument later newDomain converted
    let oldAt : Over (Russell.decodeFibrant oldDomain.name).family.projection prior oldArgument :=
      decodedArgument_at prior oldDomain first
    let newAt : Over (Russell.decodeFibrant newDomain.name).family.projection later shifted :=
      decodedArgument_at later newDomain converted
    let nextResult := Value.applyAt later newBody newFunction newWithin shifted newAt
    have argumentName := decodedArgument_project change base oldDomain newDomain codes parameters first converted
      memberChart.observed
    refine ⟨nextResult, ?_, ?_⟩
    · exact (Value.positiveApply_product_iff target later newDomain newBody newFunction newWithin nextArgument nextResult).mpr
        ⟨newCode, newMember, converted, targetRead, targetConversion, rfl⟩
    · rw [cut]
      exact .bound (applyAt_chart change (Cartesian.decoded base oldDomain newDomain codes) body prior later
        oldFunction newFunction oldWithin newWithin oldArgument shifted oldAt newAt parameters named argumentName)

end NativeProduct

/-- The actual positive application kernel replays for moving historical
values. Other function formations cannot produce a successful source cut. -/
theorem positiveApply_replay (source target : Host.{u}) (converts : ConversionReplay source target)
    (change : Map Δ Γ) {oldFunction : Value Γ} {newFunction : Value Δ}
    {argument : Value Γ} {nextArgument : Value Δ}
    (functionChart : ValueChart change oldFunction newFunction)
    (argumentChart : ValueChart change argument nextArgument) :
    ReadAgrees (ValueChart change) (Value.positiveApply source oldFunction argument)
      (Value.positiveApply target newFunction nextArgument) := by
  intro result found
  cases functionChart with
  | core _ => cases found
  | bound historical =>
    cases historical with
    | @along X Y old next prior later base first shifted firstAt shiftedAt formation parameters named =>
      cases formation with
      | inductiveProduct codes body =>
        exact positiveApply_product_replay source target converts change codes body parameters named argumentChart result found
      | «universe» _ | decoded _ _ | codeIdentity _ _ _ | externalProduct _ _ => cases found


section NativeSource

open PrincipalMatching PrincipalMatching.DecodedConstructors
open LedgerIteration
open SignatureCompleteTerms (Raw Supplier OutputReader elaborateWithOutput)
open SignatureCompleteSignature (termAdapter)

universe m

variable {J : SortCategory.{m,m}} {signature : InterleavedSignature J} (registry : HeadResolution.Registry signature)
  {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {domains : Signature.Domains signature.lower} {Z : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Z}
  (environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains rows)
  (external : SignatureExternalProducts.Host.{u}) (full : FullTarget rows (domains.templates C))
  (supplier : Supplier registry environment Value) (output : OutputReader environment Value)

set_option hygiene false in
local notation "Identity" => environment.localCompiler.identity
set_option hygiene false in
local notation "Check" => elaborateWithOutput registry environment external full supplier (termAdapter (Identity) external) output

/-- Replay the actual output-aware raw positive application from the
two child rechecks at its original source addresses. -/
theorem source_positive_replay (converts : ConversionReplay (Identity) (Identity)) (change : Map Δ Γ)
    (old : List (Value Γ)) (next : List (Value Δ)) (function argument : Raw registry)
    (functionReplay : ReadAgrees (ValueChart change) (Check Γ old function) (Check Δ next function))
    (argumentReplay : ReadAgrees (ValueChart change) (Check Γ old argument) (Check Δ next argument)) :
    ReadAgrees (ValueChart change) (Check Γ old (.positiveApply function argument))
      (Check Δ next (.positiveApply function argument)) := by
  change ReadAgrees (ValueChart change)
    ((Check Γ old function).bind (fun fn => (Check Γ old argument).bind (Value.positiveApply (Identity) fn)))
    ((Check Δ next function).bind (fun fn => (Check Δ next argument).bind (Value.positiveApply (Identity) fn)))
  exact functionReplay.bind (fun _ _ checkedFunction => argumentReplay.bind fun _ _ checkedArgument =>
    positiveApply_replay (Identity) (Identity) converts change checkedFunction checkedArgument)

end NativeSource

end
end NatCubical.Glue.Sections.SignatureMovingPositiveApplicationReplay
