import CubicalSignatureNativeRelativeKanSmallness
import CubicalSignatureNativeSaturatedGuardedCells
import CubicalSignatureNativeFullGuardedJReflexivity
import CubicalSignatureNativeFullGuardedJSmallness
import CubicalSignatureNativeGeneratedAritySmallness

namespace NatCubical.Glue.Sections.SignatureNativeSmallGuardedCellCompletion

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixGuardedEndpoints (Rule Model)
open SignatureNativePrefixGuardedCellAttachment (includeGuard guardValue attached base)
open SignatureNativePrefixGuardedCellFree (Replacement targetFibre)
open SignatureNativeSaturatedGuardedCells (raw)
open SignatureNativeRelativeKanSmallness (Small pushout_small nativeModel nativeChart nativeSeedUnit nativeSeedUnit_over
  nativeSeedUnit_mono nativeSeedUnit_reads nativeSeedUnit_weak)
open SignatureNativeRelativeKanCompletion (seedUnit)
open SignatureNativePrefixExactExpressions (Generated)
open SignatureNativeGeneratedAritySmallness (Bounds)
open SignatureNativePrefixTestArities (Tests)
open SignatureNativePrefixTestEndpointCorner (TestLifting)
open SignatureNativePrefixAttachmentTestMaps (CartesianUnion pair_lifts)
open SignatureNativePrefixSliceTestHomotopies (Laws)
open SignatureNativePrefixRecursiveCellTower.Directed (WeakLaws)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)

universe u x y

noncomputable section

section Display

variable {A : Context.{u}}

/-- A native small display over a base with small names still has a
    small total space. The names retain the actual dependent fibres. -/
theorem displayed_small (family : Displayed.{u+1,u} A) (smallBase : Small.{u} A) : Small.{u} family.total := by
  intro d
  obtain ⟨chart⟩ := smallBase d
  refine ⟨⟨(Σ name : chart.names, family.fibre (chart.read name)),
    fun point => ⟨chart.read point.1, point.2⟩, ?_⟩⟩
  rintro ⟨parameter, value⟩
  obtain ⟨name, rfl⟩ := chart.covers parameter
  exact ⟨⟨name, value⟩, rfl⟩

end Display

section Cell

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {D : Shape P} {entry : Endpoint D} {motion : Motions entry} (rule : Rule entry motion) (X : C.Obj)
  (smallBase : Small.{u} (D.space X)) (smallInput : Small.{u} (rule.input.space X))

include smallBase smallInput in
theorem attachment_small : Small.{u} (attached rule X) :=
  pushout_small (includeGuard rule X) (guardValue rule X) (displayed_small (entry.family X).family smallBase) smallInput

/-- Reify the actual completed relative attachment as a genuinely small
    native result family, with its original seed, guard and cell unit. -/
def replacement : Replacement rule X where
  family := nativeModel (raw rule X) smallBase (attachment_small rule X smallBase smallInput)
  unitMap := ⟨nativeSeedUnit (raw rule X) smallBase (attachment_small rule X smallBase smallInput), fun point =>
    congrArg (fun map => map.apply point) (nativeSeedUnit_over (raw rule X) smallBase (attachment_small rule X smallBase smallInput))⟩
  monic _ := nativeSeedUnit_mono (raw rule X) smallBase (attachment_small rule X smallBase smallInput)

theorem unit_reads : (replacement rule X smallBase smallInput).unitMap.value.thenMap
    (nativeChart (raw rule X) smallBase (attachment_small rule X smallBase smallInput)).forward = (seedUnit (raw rule X)).val :=
  nativeSeedUnit_reads (raw rule X) smallBase (attachment_small rule X smallBase smallInput)

/-- A generated guarded rule gets a small native completion by checking
    the bounds of its actual input and result expressions. -/
def replacementOfGenerated (result : Generated P D) (input : Generated P rule.input)
    (resultBounds : Bounds X result) (inputBounds : Bounds X input) : Replacement rule X :=
  replacement rule X (SignatureNativeGeneratedAritySmallness.small X result resultBounds)
    (SignatureNativeGeneratedAritySmallness.small X input inputBounds)

theorem unit_weak {test : Tests.{u}} (clock : Laws test) (laws : WeakLaws (fun {_ _} map => test.weak map)) :
    test.weak (replacement rule X smallBase smallInput).unitMap.value :=
  nativeSeedUnit_weak clock laws (raw rule X) smallBase (attachment_small rule X smallBase smallInput)

variable (target : Model rule) (f : C.Hom X target.old)
  {test : Tests.{u}} (clock : Laws test) (laws : WeakLaws (fun {_ _} map => test.weak map))
  (lifting : TestLifting test) (cartesian : CartesianUnion test)
  (fibrant : test.relative (targetFibre rule X target f).family.projection)

include lifting cartesian clock laws fibrant in
private theorem lifts : SignatureNativePrefixLoopPairLifting.PairLifts (replacement rule X smallBase smallInput).family.family.projection
    (targetFibre rule X target f).family.projection (replacement rule X smallBase smallInput).unitMap.value :=
  pair_lifts (replacement rule X smallBase smallInput).family.family.projection (targetFibre rule X target f).family.projection
    (replacement rule X smallBase smallInput).unitMap.value lifting cartesian (replacement rule X smallBase smallInput).monic
    (unit_weak rule X smallBase smallInput clock laws) fibrant

/-- The small native replacement has the same full coherent extension
    comparison over every earlier arrow into an actual test-fibrant target. -/
def coherentComparison :=
  SignatureNativePrefixGuardedCellFree.coherentComparison rule X (replacement rule X smallBase smallInput) target f
    (lifts rule X smallBase smallInput target f clock laws lifting cartesian fibrant)

end Cell

section Written

open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativeRawLocalizedElaboration (Checked)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixResolutionDescent (Guard)
open SignatureNativeFullGuardedJReflexivity (rule resolution)

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {domain first motive method last proof : RawTerm} {type : CodeRead host site domain}
  (earlier : Checked (first := first) (motive := motive) (method := method) (last := last) (proof := proof) type)
  (face : Guard scope.base) (X : P.models.Obj) (small : Small.{u} ((resolution earlier face).arity.space X))

/-- The concrete checked guarded reflexivity rule needs just the one
    size bound on its full resolved input to use the small completion. -/
def checkedIdentity : Replacement (rule earlier face) X :=
  replacement (rule earlier face) X small small

variable (siteSmall : Small.{u} (site.input.space X))
  (totalSmall : Small.{u} (P.carrier.obj X).total.family.total)

/-- For the original checked guarded J instance the full native arity
    has small names whenever the original site and old total carrier do.
    No bound on the whole external guard profile is used. -/
def checkedIdentityOfSite : Replacement (rule earlier face) X :=
  checkedIdentity earlier face X
    (SignatureNativeFullGuardedJSmallness.fullResolutionSmall earlier face X siteSmall totalSmall)

end Written

end
end NatCubical.Glue.Sections.SignatureNativeSmallGuardedCellCompletion
