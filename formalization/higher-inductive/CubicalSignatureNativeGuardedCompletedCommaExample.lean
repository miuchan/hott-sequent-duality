import CubicalSignatureNativeGuardedCompletedCommaObstruction
import CubicalSignatureNativeGuardedCompletedCommaTerminal
import CubicalSignatureNativePrefixPointedUniverseFree
import CubicalSignatureNativeNonSingletonEndpointUniformExample
import CubicalSignatureNativeDeclaredGuardedRoofComparison

namespace NatCubical.Glue.Sections.SignatureNativeGuardedCompletedCommaExample

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (external)
open SignatureNativePrefixUniverseShapes (weaken)
open SignatureNativeMixedCodeLineEvaluated (declared declared_paths declared_matching)
open SignatureNativePrefixEndpointPathNames (ofExactPaths)
open SignatureNativePrefixGuardedEndpoints (TerminalFibres terminalArrow EarlierRoof roofFunctor)
open SignatureNativePrefixPointedUniverseFree (parameter)
open SignatureNativePrefixPointedUniverseFree.Profile (rule)
open SignatureNativeGuardedCellCorners (onePoint)
open SignatureNativeGuardedStationaryFieldPaths (Field model lowerRoof rightValue_diff)
open SignatureNativeNonSingletonEndpointUniformExample (labels labelContraction different_labels)
open SignatureNativeGuardedVerticalRoofFibres (testRoof)
open SignatureNativePrefixGuardedRoofComma (After Factor factors)
open SignatureNativeGuardedCompletedCommaObstruction (ProbeFamily observe stationary_comma_no_contraction)
open SignatureNativeGuardedFixedTargetCompletion (stationary)
open SignatureNativeGuardedCompletedCommaTerminal (contractionAtTerminal oppositeCommaAtTerminal)
open SignatureNativePointedRoofs (unitFamily)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open OperationalHypercovers (Cocycle)
open SignatureCocycleNerveInitiality (Contraction)
open GuardedCarrierReflection

noncomputable section

private abbrev base : Context.{0} := onePoint.{1}
private abbrev prior := Prefix.native base
private abbrev arity := external prior.paths base
private abbrev old := prior.adjoinUniverse arity
private abbrev entry := declared prior arity
private abbrev actualRule := rule prior arity (parameter prior arity)
private abbrev names := ofExactPaths entry (declared_paths prior arity)
private abbrev carrier : old.models.Obj := ⟨prior.terminal.obj, labels base⟩

private def field (flag : Bool) : Field actualRule carrier where
  value := ⟨fun point => ⟨point, fun _ => flag⟩, fun _ _ => rfl⟩
  atIndex := rfl
  atGuard := Map.equal_of_apply_eq fun point => (Extent.empty_elim point.property).elim

private theorem distinct : (field false).value ≠ (field true).value := by
  intro same
  exact different_labels (A := base) PUnit.unit (congrArg (fun map => map.apply (d := 0) PUnit.unit) same)

private abbrev outputUniform : UniformFillers (over := (entry.family carrier).family.projection) Cofibrations.original :=
  (labelContraction base).toUniformFillers (labels base).kan

private abbrev centre := model (field false)
private abbrev roof := testRoof (field false)

private def factor (flag : Bool) : Factor (old := old) centre centre roof :=
  ⟨lowerRoof (field false) (field flag) names outputUniform, Cocycle.Refinement.identity old.Marked roof⟩

private def probe : ProbeFamily (old := old) actualRule base where
  atModel _ := Map.identityMap base
  natural _ := rfl

private theorem observe_factor (flag : Bool) : observe probe (factor flag) = (factor flag).guarded.apex.value :=
  congrArg (factor flag).guarded.apex.value.thenMap (entry.map_id roof.apex)

/-- For the actual Boolean result, the strict comparison comma still
    has disconnected named choices after stationary completion. -/
theorem completed_over_comma :
    ¬ Nonempty (Contraction (factors (old := old) centre centre ((stationary (old := old) centre centre).obj roof))) :=
  stationary_comma_no_contraction probe (first := factor false) (next := factor true) fun same =>
    rightValue_diff (field false) (field true) names outputUniform distinct
      ((observe_factor false).symm.trans (same.trans (observe_factor true)))

private def supported : prior.Supported arity := prior.generated_supported (.fixed base)

private def terminalFibres : TerminalFibres actualRule old.terminal.obj :=
  TerminalFibres.ofInverse actualRule old.terminal.obj
    ⟨fun point => ⟨point, PUnit.unit⟩, fun _ _ => rfl⟩
    rfl (Map.equal_of_apply_eq fun point => by
      obtain ⟨point, ⟨⟩⟩ := point
      rfl)

private theorem terminalMarked : old.Marked (terminalArrow actualRule old.terminal terminalFibres centre).old := by
  refine ⟨?_, ?_⟩
  · change prior.Marked (prior.terminal.arrow prior.terminal.obj)
    exact (prior.terminal.unique (prior.models.id prior.terminal.obj)) ▸ prior.identityMarked prior.terminal.obj
  · let previous := prior.terminal.arrow carrier.old
    let iso := SignatureNativePrefixUniverseTerminal.matchingIso arity carrier previous
    have uniformIso : UniformFillers (over := iso.forward) Cofibrations.original :=
      UniformFillers.retract (larger := Map.identityMap _) {
        intoDomain := iso.forward
        backDomain := iso.backward
        intoBase := Map.identityMap _
        backBase := Map.identityMap _
        intoSquare _ := rfl
        backSquare := iso.forward_backward
        domainCancel := iso.backward_forward
        baseCancel _ := rfl } (UniformFillers.identity _ _)
    exact ⟨(SignatureNativePrefixUniverseTerminal.matching_reads arity carrier previous) ▸
      (outputUniform.compose uniformIso)⟩

/-- On the same native Boolean model, the *entire* original strict
    roof category nevertheless contracts by moving its apex to an
    actual guarded marked pullback. -/
def global_roofs : Contraction (After (old := old) centre centre) :=
  contractionAtTerminal (old := old) (prior.universe_weaken_supported supported) (declared_matching prior arity supported)
    centre centre terminalFibres terminalMarked

/-- The reverse comparison comma admits a contraction at every original
    earlier roof in this same non-thin example. -/
def original_under_comma (receiving : EarlierRoof (old := old) centre centre) :
    Contraction (MarkedComma.category (roofFunctor (old := old) centre centre) receiving) :=
  oppositeCommaAtTerminal (old := old) (prior.universe_weaken_supported supported)
    (declared_matching prior arity supported) centre centre terminalFibres terminalMarked receiving

/-- The same nonthin example has the full strict-to-exterior comparison
    over its actual declared universe in every cubical rank. -/
def rank_comparison :=
  SignatureNativeDeclaredGuardedRoofComparison.compare (arity := arity) (rule := actualRule)
    (SignatureNativePrefixIdentityPathAction.native base)
    (SignatureNativePrefixIdentityReversal.native base)
    (.fixed base) (SignatureNativePrefixUniverseShapes.weakenGenerated arity (.fixed base)) centre centre

/-- In this example the canonical comparison transfers the actual
    strict roof contraction to each complete exterior choice nerve. -/
def rank_roofs (rank : Nat) : Contraction
    (SignatureNativeGuardedChoiceNerve.category (old := old) (rule := actualRule) centre centre rank) :=
  global_roofs.retractAlong (rank_comparison rank).back
    ((SignatureNativeGuardedChoiceProjection.includeStrict (old := old) (rule := actualRule) centre centre).atRank rank)
    (rank_comparison rank).after

end
end NatCubical.Glue.Sections.SignatureNativeGuardedCompletedCommaExample
