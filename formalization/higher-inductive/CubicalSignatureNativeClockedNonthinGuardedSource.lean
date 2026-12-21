import CubicalSignatureNativeNonthinGuardedSuccessorTape
import CubicalSignatureNativePrefixSignedClockSystems

namespace NatCubical.Glue.Sections.SignatureNativeClockedNonthinGuardedSource

open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativePathInputRule (Clock)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Morphism external)
open SignatureNativeAlgebraFieldMaps (CodeEntry)
open SignatureKaposiKovacsLargeGuardedFields (universeGraph universeName_graph)
open SignatureNativePrefixComputedCodeIdentitySource (Action)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixDecodedDeclarationCertificates (Certificate)
open SignatureNativePrefixGuardedEndpointSource (Boundary)
open SignatureNativePrefixGuardedEndpoints (Model)
open SignatureNativeRawCodeFrontend (Read)
open SignatureNativeRawTapeCompiler (Head Represented)
open SignatureNativeLineForcedGuardedResult
  (base linePrefix geometry result resultMotions resultNames resultSupport resultTerminal resultEvidence resultSource nonthinModel)
open SignatureNativeCheckedEndpointGeometry (Source)
open SignatureNativeGuardedHeadResolution (Checked)

noncomputable section

abbrev scope := (Scope.empty Clock.{0}).bind .universeType
private abbrev clock := external linePrefix.paths Clock.{0}

private def drop : Morphism clock (external linePrefix.paths base) where
  map _ := ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩
  natural _ := rfl
  preserves _ := rfl

private abbrev endpoint := reindex result drop

/-- The external cube supplies the actual contextual clock. At every
    old model the ordinary local U reads its chosen upper code,
    pulled back along the clock's projection to the original point. -/
def opening : Site linePrefix.paths scope where
  input := clock
  generated := .fixed _
  parameter := Morphism.id _
  chart X := (universeGraph (Map.identityMap _) (endpoint.family X).classify).lift
  over X := (universeGraph (Map.identityMap _) (endpoint.family X).classify).lift_over

private abbrev entry := CodeEntry.fresh (Scope.empty Clock.{0})

private theorem readsCode (X : linePrefix.models.Obj) :
    (endpoint.family X).classify = (opening.chart X).thenMap entry.code.name :=
  ((CodeEntry.fresh_name (scope := Scope.empty Clock.{0})
    (universeGraph (Map.identityMap _) (endpoint.family X).classify)).trans
    (universeName_graph _)).symm

variable (host : Host.{0})

def meaning : Meaning host opening (.variable 0) :=
  ⟨entry.code, entry.read host, Action.ofEndpoint opening endpoint readsCode⟩

private theorem exactEndpoint : (meaning host).endpoint = endpoint :=
  Action.ofEndpoint_exact opening endpoint readsCode

abbrev motion : Motions (meaning host).endpoint := (exactEndpoint host).symm ▸ reindexMotions result drop resultMotions

def certificate : Certificate (P := linePrefix) (meaning host).endpoint (motion host) :=
  ((show Certificate (P := linePrefix) result resultMotions from ⟨resultNames, resultSupport, resultTerminal⟩).reindex
    drop (linePrefix.generated_supported (.fixed _)) (linePrefix.generated_supported (.fixed _))).changeEndpoint
    (exactEndpoint host).symm

theorem source : Source geometry (meaning host).endpoint (motion host) :=
  (resultSource.reindexAlong drop (.fixed _)).transport (exactEndpoint host).symm

theorem evidence : SignatureNativeGuardedResultSynthesis.Result (P := linePrefix) (meaning host).endpoint :=
  (exactEndpoint host).symm ▸
    ⟨SignatureNativeCheckedEndpointMatchingUniform.reindex_preserves result drop resultEvidence.relative,
      SignatureNativeCodeProjectionUniform.reindex_modelwise result drop resultEvidence.projection⟩

/-- Both native labels lie over the same point at every contextual clock
    position, including the original signed face used by the next head. -/
theorem two_values_over_clock (point : Clock.{0}.At 0) :
    ∃ low high : ((meaning host).endpoint.family nonthinModel).family.total.At 0,
      ((meaning host).endpoint.family nonthinModel).family.projection.apply low = point ∧
        ((meaning host).endpoint.family nonthinModel).family.projection.apply high = point ∧ low ≠ high := by
  rw [exactEndpoint host]
  refine ⟨⟨point, fun _ => false⟩, ⟨point, fun _ => true⟩, rfl, rfl, ?_⟩
  intro same
  exact Bool.noConfusion (congrArg (fun value : (endpoint.family nonthinModel).family.total.At 0 =>
    value.2 Fin.elim0) same)

private abbrev read := Read.known (meaning host) (motion host)
private abbrev boundary := Boundary.unconstrained (meaning host) (motion host)

def head : Represented host opening (.variable 0) :=
  ⟨(read host).tree, (read host).leaves, boundary host, (certificate host).declaration (boundary host)⟩

abbrev first := Head.represented (head host)

def choice (X : linePrefix.models.Obj) : Checked (head host).boundary.rule X := by
  let field : Model (head host).boundary.rule :=
    { old := X
      value := ((evidence host).contracted X).centre
      over := Map.equal_of_apply_eq ((evidence host).contracted X).sectionAt
      onBoundary := Map.equal_of_apply_eq fun point => (Extent.empty_elim point.property).elim }
  exact SignatureNativeGuardedHeadResolution.represented (head host) field rfl
    ((source host).guardedComparison (head host).boundary.rule opening.generated (fun target => (evidence host).contracted target.old))

end
end NatCubical.Glue.Sections.SignatureNativeClockedNonthinGuardedSource
