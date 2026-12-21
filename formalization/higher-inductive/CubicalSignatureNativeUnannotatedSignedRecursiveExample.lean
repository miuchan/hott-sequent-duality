import CubicalSignatureNativeFreshVariableGuardCompiler
import CubicalSignatureNativeExternalKernelExample

namespace NatCubical.Glue.Sections.SignatureNativeUnannotatedSignedRecursiveExample

open SignatureKaposiKovacsSyntax (Scope RawType checkSignature)
open SignatureKaposiKovacsLargeGuardedFields (universeGraph universeName_graph)
open SignatureKaposiKovacsDisplayedComputedPositiveCodeExample (units)
open SignatureNativeAlgebraFieldMaps (CodeEntry)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape indices external)
open SignatureNativePrefixArityLimits (product productProjection)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativeDependentSortDisplays (classify ofDisplay sigmaIso)
open SignatureNativePrefixResolutionDescent (enter)
open SignatureNativePrefixRuleCompilation (guardShape)
open SignatureNativeExternalKernelExample (host)
open SignatureNativePointedRoofs (unitFamily)
open SignatureNativePathInputRule (Clock)
open SignatureNativePrefixTestArities (Tests)
open SignatureNativeFreshVariableGuardCompiler (Label valueAt signedRules signedFace signed_active signedReads)
open SignatureNativeCompiledAttachmentTower (rawInclusion)
open SignatureNativeIndexedCompiledTower (originalCell)
open RelativeMapHomotopy (endPosition)

noncomputable section

private abbrev prior := Prefix.native Clock.{0}
private abbrev beginning := Scope.empty Clock.{0}
private abbrev scope := beginning.bind .universeType

private def parts (slot : Bool) : Shape prior.paths :=
  match slot with
  | false => indices prior.paths
  | true => external prior.paths Clock.{0}

private abbrev result := productProjection parts false
private abbrev time := productProjection parts true

private def graph (model : prior.models.Obj) :=
  universeGraph (time.map model) ((result.map model).thenMap (classify model))

private def site : Site prior.paths scope where
  input := product parts
  parameter := time
  generated := .products parts fun
    | false => .index
    | true => .fixed Clock.{0}
  chart model := (graph model).lift
  over model := (graph model).lift_over

/-- The original slot is the universe variable, interpreted by the
    actual classifier of the native carrier at its original index. -/
private def initialCode : CodeRead host site (.variable 0) where
  code := (CodeEntry.fresh beginning).code
  checked := (CodeEntry.fresh beginning).read host
  index := result
  agrees model := (CodeEntry.fresh_name (scope := beginning) (graph model)).trans (universeName_graph _)

private abbrev domain := units Clock.{0}

private theorem domain_read : host.external.type scope.base 7 = some domain := rfl

private abbrev index := unitFamily Clock.{0}
private abbrev carrierFamily := unitFamily index.family.total
private abbrev model : prior.models.Obj := ofDisplay index carrierFamily

abbrev originalUniverse := initialCode
abbrev originalScope := scope
abbrev originalDomain := domain
theorem originalDomain_read : host.external.type scope.base 7 = some originalDomain := domain_read
abbrev originalModel := model

private theorem self : host.identity.converts (valueAt initialCode domain).code (valueAt initialCode domain).code := rfl

abbrev written := SignatureNativePrefixMixedSource.written 7 0

abbrev signature := [.typeUniverse, written]

abbrev finishScope := scope.bind (.externalProduct (domain.reindex scope.parameters)
  (.inductiveProduct (SignatureNativeForwardedBinderChartExample.externalRead initialCode domain).code
    (.decoded (SignatureNativeForwardedBinderChartExample.terminalRead initialCode domain).code)))

/-- The whole original raw signature reaches the exact final scope of
    the checked external and recursive positive opening. -/
theorem signature_checked : checkSignature host beginning signature = some finishScope := by
  change (RawType.elaborate host scope written).bind (fun formed => some (scope.bind formed)) = some finishScope
  rw [SignatureNativeForwardedBinderChartExample.source_accepts initialCode domain domain_read]
  rfl

/-- The original unannotated external/positive/decoded source is
    accepted by the actual native raw type checker. -/
theorem written_accepted : (RawType.elaborate host scope written).isSome := by
  rw [SignatureNativeForwardedBinderChartExample.source_accepts initialCode domain domain_read]
  rfl

abbrev constructors := signedRules initialCode domain domain_read model self (Map.identityMap _)

private def writtenArgument (side : Bool) : (site.input.space model).At 0 := fun
  | false => ⟨⟨endPosition false⟩, PUnit.unit⟩
  | true => ⟨endPosition side⟩

private def externalArgument (side : Bool) : ((site.externalBinder domain).input.space model).At 0 :=
  ⟨(writtenArgument side, ⟨⟨endPosition side⟩, ()⟩), rfl⟩

private def recursiveArgument : model.total.family.total.At 0 :=
  (sigmaIso index carrierFamily).forward.apply ⟨⟨⟨endPosition false⟩, PUnit.unit⟩, PUnit.unit⟩

/-- Both genuine signed guards are active at actual probes of the
    opened input, containing the original external and recursive arguments. -/
def signedProbe (side : Bool) : ((constructors (⟨side⟩ : Label.{0})).site.input.space model).At 0 :=
  ⟨(externalArgument side, recursiveArgument), rfl⟩

theorem signed_guard_inhabited (side : Bool) :
    ∃ (face : (constructors (⟨side⟩ : Label.{0})).labels),
      ((constructors (⟨side⟩ : Label.{0})).presentation.clauses face).face.Holds
        (((constructors (⟨side⟩ : Label.{0})).site.parameter.map model).apply (signedProbe side)) := by
  refine ⟨signedFace initialCode domain domain_read model self (Map.identityMap _) ⟨side⟩, ?_⟩
  exact (signed_active initialCode domain domain_read model self (Map.identityMap _) ⟨side⟩ _).mpr rfl

private abbrev face (side : Bool) := signedFace initialCode domain domain_read model self (Map.identityMap _) ⟨side⟩
private abbrev clause (side : Bool) := (constructors ⟨side⟩).presentation.clauses (face side)

private def probe (side : Bool) :
    ((guardShape (constructors ⟨side⟩).site.input (constructors ⟨side⟩).site.parameter (clause side).face).space model).At 0 :=
  ⟨signedProbe side, (signed_active initialCode domain domain_read model self (Map.identityMap _) ⟨side⟩ _).mpr rfl⟩

private theorem support (label : Label.{0}) :
    SignatureNativeRawAritySmallSupport.Supported (ULift.{0} Unit) (constructors label).recipe :=
  ⟨⟨True.intro, True.intro, True.intro⟩, True.intro, True.intro⟩

private abbrev rules := SignatureNativeIndexedWrittenFreeModels.rules constructors
private abbrev free := SignatureNativeIndexedWrittenFreeModels.free constructors support

/-- The completed cell at each inhabited signed probe reads the original
    native guard term selected by the unannotated source checker. -/
theorem reads_signed_probe (side : Bool) :
    free.attachment.val.apply ((originalCell rules model ⟨side⟩).val.apply
      ((rawInclusion (rules ⟨side⟩) model).val.apply
        (((enter (constructors ⟨side⟩).site.parameter (constructors ⟨side⟩).presentation.cover (face side)).map model).apply (probe side)))) =
      free.seed.val.apply (((clause side).read.native.map model).apply (probe side)) :=
  congrArg (fun map => map.apply (probe side))
    (signedReads initialCode domain domain_read model self (Map.identityMap _) ⟨side⟩)

/-- The two original signed constructors have the derived marked model. -/
def initial (test : Tests.{0}) :=
  SignatureNativeFreshVariableGuardCompiler.signedInitial initialCode domain domain_read model self (Map.identityMap _) test

end
end NatCubical.Glue.Sections.SignatureNativeUnannotatedSignedRecursiveExample
