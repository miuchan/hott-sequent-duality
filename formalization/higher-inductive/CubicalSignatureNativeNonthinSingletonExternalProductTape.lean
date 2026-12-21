import CubicalSignatureNativeSingletonExternalProductAdmission
import CubicalSignatureNativeClockedNonthinGuardedSource
import CubicalSignatureNativeRecursiveReplayExample

namespace NatCubical.Glue.Sections.SignatureNativeNonthinSingletonExternalProductTape

open SignatureKaposiKovacsSyntax (Scope RawTerm RawType RawSignature checkSignature)
open SignatureKaposiKovacsDisplayedComputedPositiveCodeExample (units)
open SignatureKaposiKovacsDisplayedLocalCodes (ScopeWeakening)
open SignatureKaposiKovacsLargeGuardedFields (universeGraph universeName_graph)
open SignatureNativeAlgebraFieldMaps (CodeEntry)
open SignatureNativeLineForcedGuardedResult (base native arity linePrefix result geometry)
open SignatureNativeClockedNonthinGuardedSource (opening meaning motion certificate source evidence)
open SignatureNativePathInputRule (Clock)
open SignatureNativePrefixExternalBindings (oldInput)
open SignatureNativePrefixExpressions (Morphism external)
open SignatureNativePrefixCodeLineEndpointPaths (ExactPaths)
open SignatureNativeMixedCodeLineEvaluated (declared_paths)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex exactPaths)
open SignatureNativePrefixComputedCodeIdentitySource (Action)
open SignatureNativePrefixMemberIdentityTerminal (SingletonAlong)
open SignatureNativeRawCodeFrontend (CodeSlots Read)
open SignatureNativeRawMemberSlotIdentityCompiler (State readAtState guardCertificateAt_recorded)
open SignatureNativeRetainedCodeLineCertificates (SupportedSlots singleSlot singleton_lookup)
open SignatureNativeScopedNamedProduct (underExternal)
open SignatureNativeSingletonExternalProductAdmission (compile_then_universe)
open SignatureNativeRecursiveReplayExample (host conversions kernel applications Admitted)
open SignatureNativeAutomaticPointQueries (choices native)
open SignatureNativeRawTapeCompiler (compile)
open SignatureSimplicialRealization (Realization)
open PrincipalMatching (SortCategory)

universe v w

noncomputable section

private theorem resultPaths : ExactPaths result := by
  let old := declared_paths native arity
  exact ⟨fun f => old.family f.native.old, fun f => old.lower f.native.old,
    fun f => old.upper f.native.old, fun f => old.graph f.native.old⟩

private def drop : Morphism opening.input (external linePrefix.paths base) where
  map _ := ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩
  natural _ := rfl
  preserves _ := rfl

private theorem paths : ExactPaths (meaning host).endpoint := by
  let endpoint := reindex result drop
  have names : ∀ X, (endpoint.family X).classify =
      (opening.chart X).thenMap ((CodeEntry.fresh (Scope.empty Clock.{0})).code.name) := fun X =>
    ((CodeEntry.fresh_name (scope := Scope.empty Clock.{0})
      (universeGraph (Map.identityMap _) (endpoint.family X).classify)).trans
      (universeName_graph _)).symm
  have same : (meaning host).endpoint = endpoint := Action.ofEndpoint_exact opening endpoint names
  exact same.symm ▸ exactPaths result drop resultPaths

private abbrev read : Read host opening (.variable 0) :=
  Read.known (meaning host) (motion host)

private abbrev slots := singleSlot 0 read

private def supports : SupportedSlots slots where
  evidence {slot} {value} found := by
    cases slot with
    | zero =>
      have same : read = value := Option.some.inj ((singleton_lookup 0 read).symm.trans found)
      subst value
      exact ⟨certificate host, paths⟩
    | succ slot =>
      change (if same : 0 = slot + 1 then some (same ▸ read) else none) = some value at found
      simp at found

private def reached : State host opening where
  codes := slots
  members := ⟨fun _ => none⟩
  certificates := some supports
  externalCodes := SignatureNativeFreshExternalUniverseTape.CertifiedExternalFunctions.empty host opening
  positiveCodes := SignatureNativeFreshPositiveUniverseTape.Functions.empty host opening
  universeSpines := SignatureNativeInstalledUniverseSpines.Functions.empty host opening
  decodedSpines := SignatureNativeInstalledDecodedSpines.Functions.empty host opening
  codePathSpines := SignatureNativeInstalledCodePathSpines.Functions.empty host opening

private abbrev domain := units Clock.{0}
private abbrev allowed : Admitted domain.family.projection := True.intro
private abbrev opened := underExternal conversions kernel applications reached allowed

private abbrev openedRead : Read host (opening.externalBinder domain) (.variable 0) :=
  Read.retain 0 ⟨oldInput opening.parameter domain,
    (domain.reindex SignatureNativeClockedNonthinGuardedSource.scope.parameters).family.projection,
    opening.external_chart_old domain⟩
      (ScopeWeakening.external SignatureNativeClockedNonthinGuardedSource.scope domain) rfl read

private theorem singleton : Nonempty (SingletonAlong domain.family.projection (Map.identityMap Clock.{0})) := by
  refine ⟨⟨fun point => ⟨⟨point, ()⟩, rfl⟩, ?_⟩⟩
  intro rank point first next firstAt nextAt
  rcases first with ⟨x, ⟨⟩⟩
  rcases next with ⟨y, ⟨⟩⟩
  exact Sigma.ext (firstAt.trans nextAt.symm) HEq.rfl

def written : RawSignature := [.decode (.infinitaryProduct 7 (.variable 0)), .typeUniverse]

/-- The body of this written product is the actual nonthin upper
    family on the previously admitted code line. The original compiler
    installs the computed declaration and the next universe. -/
theorem compiles {T : SortCategory.{v,w}} (eval : Realization.{1,v,w} T) :
    let driver := native (B := base) conversions kernel applications (fun _ => True.intro)
    ∃ result, compile driver opening reached written = some result ∧
      checkSignature host SignatureNativeClockedNonthinGuardedSource.scope written = some result.finalScope ∧
      ∃ model : SignatureNativeRealizedInitiality.Model eval result.finalPrefix,
        result.tape.replay.restriction.functor.obj model.object =
          (SignatureNativeLineForcedInitialSeed.nonthinSeed eval).object := by
  obtain ⟨argument⟩ := singleton
  have found : opened.codes.variableAt 0 = some openedRead := rfl
  obtain ⟨support, available⟩ : ∃ known, opened.certificates = some known := ⟨_, rfl⟩
  obtain ⟨cert, supplied⟩ := guardCertificateAt_recorded (choices base host) conversions kernel applications opened found available
  have bodyRead : readAtState (choices base host) conversions kernel applications opened (.variable 0) = some openedRead := found
  have bodySource : SignatureNativeCheckedEndpointGeometry.Source geometry
      openedRead.tree.evaluate.endpoint (openedRead.tree.motions openedRead.leaves) :=
    SignatureNativeCheckedEndpointGeometry.shift geometry _ (meaning host) _ rfl (motion host) (source host)
  have bodyUniform := SignatureNativeCodeProjectionUniform.modelwise openedRead.tree (evidence host).projection
  exact compile_then_universe conversions kernel applications (fun _ => True.intro)
    (token := 7) (domain := domain) rfl allowed argument reached bodyRead supplied geometry bodySource bodyUniform eval
    (SignatureNativeLineForcedInitialSeed.nonthinSeed eval)

end
end NatCubical.Glue.Sections.SignatureNativeNonthinSingletonExternalProductTape
