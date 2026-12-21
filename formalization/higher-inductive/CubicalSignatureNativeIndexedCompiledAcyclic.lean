import CubicalSignatureNativeIndexedCompiledTower
import CubicalSignatureNativePrefixAttachmentTestMaps

namespace NatCubical.Glue.Sections.SignatureNativeIndexedCompiledAcyclic

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixGuardedEndpoints (Rule)
open SignatureNativePrefixRecursiveCellTower (Signature Move Algebra)
open SignatureNativePrefixRecursiveCellTower.Directed (WeakLaws)
open SignatureNativePrefixRecursiveCellTower.Ordinal.FromStage.Relative (baseMap_monic baseMap_weak)
open SignatureNativePrefixRecursiveCellAcyclic (WeakClass Laws Preserves IsPushout)
open SignatureNativePrefixLoopPairLifting (Mono LiftsMonos)
open SignatureNativePrefixTestArities (Tests)
open SignatureNativePrefixTestEndpointCorner (TestLifting)
open SignatureNativePrefixAttachmentTestMaps (CartesianUnion restriction_lifts pullback_lifts contraction_weak)
open SignatureNativePrefixCoherentLoopLifting (contractedOfLifts)
open SignatureNativePrefixRelativeMapSpaces (Space)
open SignatureNativeCompiledAttachmentTower (FirstStageChart rawSeed rawAttached rawInclusion rawBoundary seedLeg)
open SignatureNativeIndexedCompiledRules (joined guardIso)
open SignatureNativeIndexedCompiledTower (chart history action)
open SignatureNativeIndexedGuardedOperations (signature WeakCoproducts keeps_trivial)
open SignatureNativeGuardRelativeAlgebraMaps (GuardedAction pre)
open PrincipalMatching (SortCategory OrdinalShape)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators
  (ContractedFibres)

universe u x y

noncomputable section

variable {I : Type (u+1)} {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {D : Shape P} {entry : Endpoint D} {motion : Motions entry}
  (rules : I → Rule entry motion) (X : C.Obj) (theories : I → Signature (D.space X))
  (charts : ∀ i, FirstStageChart (rules i) X (theories i))

variable {weak : WeakClass.{u}}

abbrev IsWeakIso (weak : WeakClass.{u}) :=
  ∀ {S T : Context.{u}} (iso : Iso S T), weak iso.forward

/-- The original joined guard factors through the coproduct of the
    labelled guards and the actual individual guard inclusions. -/
theorem joined_guard_weak (compose : ∀ {S T V : Context.{u}} (f : Map S T) (g : Map T V),
    weak f → weak g → weak (f.thenMap g)) (isoWeak : IsWeakIso weak) (coproducts : WeakCoproducts weak)
    (component : ∀ i, weak (rawInclusion (rules i) X).val) :
    weak (rawInclusion (joined rules) X).val :=
  compose (guardIso rules X).forward _ (isoWeak (guardIso rules X))
    (coproducts (fun i => (rawInclusion (rules i) X).val) component)

/-- The literal seed leg is the pushout of the actual original guard.
    Only the weakness of that guard inclusion is tested at this step. -/
theorem first_seed_weak (laws : Laws weak) (guardWeak : weak (rawInclusion (joined rules) X).val) :
    weak (seedLeg (joined rules) X).val :=
  laws.pushout (IsPushout.literal (rawInclusion (joined rules) X).val (rawBoundary (joined rules) X).val)
    (SignatureNativePrefixGuardedCellAttachment.guard_mono (joined rules) X) guardWeak

section Ordinal

variable {O : OrdinalShape.{u}} {start : O.Index} (least : ∀ i, O.atOrBefore start i)
  (complete : (history rules X theories charts start).Complete)

abbrev namedSeed := (chart rules X theories charts).seedUnit least complete
abbrev namedAttachment := (chart rules X theories charts).attachmentUnit least complete

/-- Both units use the original chosen maps. Monicity of the two
    original legs holds independently of the weak-equivalence tests. -/
theorem units_mono :
    Mono (namedSeed rules X theories charts least complete).val ∧
      Mono (namedAttachment rules X theories charts least complete).val := by
  let iso := (chart rules X theories charts).attachmentIso
  have mono := baseMap_monic least complete
  refine ⟨mono.1, ?_⟩
  intro d first next same
  exact (iso.backward_forward first).symm.trans
    ((congrArg iso.backward.apply (mono.2 d same)).trans (iso.backward_forward next))

/-- Start with the original compiled guard, then propagate the
    componentwise weak tests along the actual common ordinal history. -/
theorem units_weak (laws : WeakLaws weak) (isoWeak : IsWeakIso weak) (coproducts : WeakCoproducts weak)
    (component : ∀ i, Preserves (theories i) weak) (guardWeak : ∀ i, weak (rawInclusion (rules i) X).val) :
    weak (namedSeed rules X theories charts least complete).val ∧
      weak (namedAttachment rules X theories charts least complete).val := by
  let comparison := chart rules X theories charts
  have firstWeak := first_seed_weak rules X laws.step (joined_guard_weak rules X laws.compose isoWeak coproducts guardWeak)
  have baseWeak : weak comparison.stage.inclusion.val := comparison.enter_seed.symm ▸
    laws.compose _ _ firstWeak (isoWeak comparison.attachmentIso)
  have both := baseMap_weak least complete laws (keeps_trivial theories coproducts component) baseWeak
  exact ⟨both.1, laws.compose _ _ (isoWeak comparison.attachmentIso) both.2⟩

section Mapping

variable (actions : ∀ i, GuardedAction (theories i)) (target : Algebra (signature theories))

abbrev carrierRestriction : Map (Space complete.algebra.carrier.project target.carrier.project)
    (Space (rawAttached (joined rules) X).project target.carrier.project) :=
  pre (namedAttachment rules X theories charts least complete)

/-- A whole labelled attachment request already has the common seed
    read and every original operation equation. -/
def attachmentRequest : Map
    ((chart rules X theories charts).AttachmentCubes (action X theories actions) target)
    (Space (rawAttached (joined rules) X).project target.carrier.project) :=
  ⟨fun cube => cube.after, fun _ _ => rfl⟩

abbrev comparison := (carrierRestriction rules X theories charts least complete target).pullbackProjection
  (attachmentRequest rules X theories charts actions target)

variable {test : Tests.{u}} (lifting : TestLifting test) (cartesian : CartesianUnion test)
  (laws : WeakLaws test.weak) (isoWeak : IsWeakIso test.weak) (coproducts : WeakCoproducts test.weak)
  (component : ∀ i, Preserves (theories i) test.weak)
  (guardWeak : ∀ i, test.weak (rawInclusion (rules i) X).val) (fibrant : test.relative target.carrier.project)

include lifting cartesian laws isoWeak coproducts component guardWeak fibrant in
theorem restriction_lifts_monos : LiftsMonos (carrierRestriction rules X theories charts least complete target) :=
  restriction_lifts _ _ _ _ _ lifting cartesian (units_mono rules X theories charts least complete).2
    (units_weak rules X theories charts least complete laws isoWeak coproducts component guardWeak).2 fibrant

/-- Base change of the relative carrier mapping restriction to exact
    original operation requests retains natural contractions of its
    fibres. The extending carrier maps form an ambient mapping space. -/
def contracts : ContractedFibres (comparison rules X theories charts least complete actions target) :=
  contractedOfLifts _ (pullback_lifts _ _
    (restriction_lifts_monos rules X theories charts least complete target lifting cartesian laws isoWeak
      coproducts component guardWeak fibrant))

include lifting cartesian laws isoWeak coproducts component guardWeak fibrant in
theorem restriction_over_attachment_weak (homotopy : SignatureNativePrefixSliceTestHomotopies.Laws test) :
    test.weak (comparison rules X theories charts least complete actions target) :=
  contraction_weak homotopy _ (contracts rules X theories charts least complete actions target lifting cartesian
    laws isoWeak coproducts component guardWeak fibrant)

end Mapping
end Ordinal

end
end NatCubical.Glue.Sections.SignatureNativeIndexedCompiledAcyclic
