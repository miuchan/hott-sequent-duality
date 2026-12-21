import CubicalSignatureNativeActiveVariableProductExample
import CubicalSignatureNativeComputedEndpointIdentityReads
import CubicalSignatureNativeRawExternalCodeApplication

namespace NatCubical.Glue.Sections.SignatureNativeIndexedExternalApplicationExample

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Scope RawTerm RawType)
open SignatureKaposiKovacsSyntax.ExternalTheory (pullArgument)
open SignatureKaposiKovacsTerminalSpines (Section)
open SignatureKaposiKovacsLargeGuardedFields (Graph universeGraph)
open SignatureKaposiKovacsDisplayedComputedPositiveCodeExample (units singleton)
open SignatureNativeExternalKernelExample (host)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExternalBindings (oldInput)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativePrefixProductBinderSections
  (bindExternal external_checked fresh_reads fresh_external_beta)
open SignatureNativeRawExternalCodeApplication (Producer Selection readSelection readSelection_replays)
open SignatureNativeComputedEndpointIdentityReads (infer infer_complete readLine line_accepts)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureLargeApplication (externalArgument externalArgument_at)
open SignatureNativeRawAutomaticDomains (indexCandidates)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureNativeRawMemberSlotIdentityCompiler (State resolver)
open SignatureNativeAutomaticPointQueries (choices)
open SignatureNativeRawTapeCompiler (readHead)

noncomputable section

private abbrev earlier := SignatureNativeActiveVariableProductExample.reached
private abbrev carrierRead := (SignatureNativeActiveVariableProductExample.reference).read
private abbrev scope := SignatureNativeUnannotatedSignedRecursiveExample.originalScope
private abbrev domain := units scope.base
private abbrev body : TypeForm (scope.underExternal domain).total := .universeType
private abbrev formed := TypeForm.externalProduct (domain.reindex scope.parameters) body

/-- This is the genuine external-product binder accepted by the checker. -/
def declaration : RawType := .externalProduct 7 .typeUniverse

theorem declaration_checked : RawType.Derives host scope declaration formed :=
  external_checked domain body rfl (.typeUniverse _)

private def chosen (X : (SignatureNativeMixedPrefixes.Prefix.native SignatureNativePathInputRule.Clock.{0}).models.Obj) :
    Graph body ((earlier.externalBinder domain).chart X) :=
  universeGraph _ (((oldInput earlier.parameter domain).map X).thenMap
    ((carrierRead.index.map X).thenMap
      (SignatureNativeDependentSortDisplays.classify X)))

/-- The native input carries the original carrier coordinate and the
    external parameter. This strict chart names the real lexical binder
    by the function returning that active carrier's code at each argument. -/
def site := bindExternal earlier domain body chosen

abbrev reached := scope.bind formed

private abbrev fresh := Section.fresh (original := scope) formed

private def producer : Producer host reached (.variable 0) :=
  ⟨scope.total, fresh.parameter, domain.reindex scope.parameters, fresh.term,
    fresh.over, fresh_reads formed⟩

private theorem aligns : domain.reindex reached.parameters = (domain.reindex scope.parameters).reindex fresh.parameter :=
  (domain.reindex_compose scope.parameters fresh.parameter).symm

private def picked : Selection host reached (.variable 0) 7 :=
  ⟨producer, domain, singleton scope.base, rfl, aligns⟩

/-- The operand is an original external application of the newly bound
    function. The original host resolves its actual term token. -/
def operand : RawTerm := .externalApply (.variable 0) 7

theorem read_application : readSelection host reached (.variable 0) 7 = some picked :=
  readSelection_replays picked

theorem operand_checked : RawTerm.code host reached operand = some picked.code :=
  picked.checked

private abbrev argument := externalArgument fresh.parameter (domain.reindex scope.parameters)
  (aligns ▸ pullArgument reached.parameters (singleton scope.base))

private def resultMap : Map body.formed.total russellUniverse.{0} :=
  ⟨fun point => point.2, fun _ _ => rfl⟩

/-- On the original native carrier chart, the checked computation emits
    the code of the still-varying earlier carrier, in every model and cube. -/
theorem observed (X : (SignatureNativeMixedPrefixes.Prefix.native SignatureNativePathInputRule.Clock.{0}).models.Obj) :
    (site.chart X).thenMap picked.code.name =
      (carrierRead.index.map X).thenMap (SignatureNativeDependentSortDisplays.classify X) := by
  have beta := fresh_external_beta earlier domain body chosen X argument
    (externalArgument_at fresh.parameter (domain.reindex scope.parameters)
      (aligns ▸ pullArgument reached.parameters (singleton scope.base)))
  have result := congrArg (fun map => map.thenMap resultMap) beta
  exact result

/-- The checked application matches the literal generated index of the
    inherited active carrier. Its term is not a variable. -/
def candidate : CodeRead host site operand :=
  ⟨picked.code, operand_checked, carrierRead.index, observed⟩

theorem candidate_present : candidate.index ∈ indexCandidates site.generated :=
  SignatureNativeActiveVariableProductExample.reference.present

theorem operand_inferred : (infer host site operand).isSome :=
  infer_complete host site candidate candidate_present

/-- Both operands of this original code identity are inferred through
    the indexed fallback on the actual external application. -/
def identity : RawType := .codeIdentity operand operand

theorem line_inferred :
    ∃ checked, readLine host site operand operand = some checked ∧
      RawType.elaborate host reached identity = some checked.header.type := by
  obtain ⟨selected, read⟩ := Option.isSome_iff_exists.mp operand_inferred
  exact ⟨_, SignatureNativeComputedEndpointIdentityReads.readLine_replays read read,
    line_accepts (SignatureNativeComputedEndpointIdentityReads.certify selected)
      (SignatureNativeComputedEndpointIdentityReads.certify selected)⟩

/-- The seed supplies the reached native chart but has no retained
    applicative program, occurrence table, or certificate entry. -/
def state : State host site where
  codes := ⟨fun _ => none⟩
  members := ⟨fun _ => none⟩
  certificates := none
  externalCodes := SignatureNativeFreshExternalUniverseTape.CertifiedExternalFunctions.empty host site
  positiveCodes := SignatureNativeFreshPositiveUniverseTape.Functions.empty host site
  universeSpines := SignatureNativeInstalledUniverseSpines.Functions.empty host site
  decodedSpines := SignatureNativeInstalledDecodedSpines.Functions.empty host site
  codePathSpines := SignatureNativeInstalledCodePathSpines.Functions.empty host site

private abbrev Admitted {D C : Context.{0}} (_ : Map D C) : Prop := True
private abbrev conversions : ConversionReplay host.identity host.identity :=
  SignatureNativeRecursiveReplayExample.conversions
private abbrev kernel : Kernel host host Admitted := SignatureNativeExternalKernelExample.kernel

variable (applications : ApplicationReads host host Admitted)

private abbrev ordinary :=
  resolver (choices SignatureNativePathInputRule.Clock.{0} host) conversions kernel applications (fun _ => True.intro)

/-- Neither retained code-line reader can use the source application
    in the reached state. The new proof uses its checked classifier. -/
theorem ordinary_misses : readHead (ordinary applications) state identity = none := by
  have standard : (ordinary applications).codeLine state operand operand = none := rfl
  have named : (ordinary applications).namedLine state operand operand = none := rfl
  let recipe := SignatureKaposiKovacsDisplayedProductRecursion.Recipe.identity operand_checked operand_checked
  have checks := recipe.source_replay
  have missing : SignatureNativeMixedRecipeCompiler.compile ((ordinary applications).queries state)
      site (.codeIdentity operand operand) = none := by
    unfold SignatureNativeMixedRecipeCompiler.compile
    split
    · rfl
    · rename_i selected found
      have equal := Option.some.inj (found.symm.trans checks)
      subst selected
      rw [SignatureKaposiKovacsDisplayedProductRecursion.Recipe.ofDerives_replay recipe]
      rfl
  simp only [identity, readHead, standard, named, missing, Option.map_none]
  rfl

end
end NatCubical.Glue.Sections.SignatureNativeIndexedExternalApplicationExample
