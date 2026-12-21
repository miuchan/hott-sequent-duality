import CubicalSignatureNativeGuardedSeedCoverInitiality
import CubicalSignatureNativeDisplayMatchingCoverage
import CubicalSignatureNativePositiveMarkerObstruction
import CubicalSignatureNativeDependentGuardedCellInitiality
import CubicalSignatureNativeDependentSortInitiality
import CubicalSignatureNativeEndpointMatchingReflection

namespace NatCubical.Glue.Sections.SignatureNativeGuardedSeedCollapseExample

open SignatureIdentityCompiler (Context)
open SignatureNativePositiveMarkerObstruction (base collapse collapse_marked collapse_not_cartesian)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape Morphism indices external)
open SignatureNativePrefixEndpointTotals (Motions projection)
open SignatureNativeDependentGuardedCellInitiality (Part)
open SignatureNativePrefixArityLimits (product productProjection productLift productLift_projection)
open SignatureNativePrefixCompatibleUniformity (productUniform)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions)
open SignatureNativePrefixSignedClockSystems (single single_holds)
open SignatureNativePathInputRule (Clock)
open SignatureNativeRawTorusInitiality (clockSmall)
open SignatureNativeVariableArityCellInitiality (indexSmall)
open SignatureNativeGuardedSeedCoverInitiality (duplicate duplicate_cover rawCover)
open SignatureNativeGuardedMatchingContraction (relative)
open SignatureNativeGuardedAttachmentCandidates (attachment small)
open SignatureNativeSmallAttachmentCandidateBaseChange (rawComparison)
open SignatureNativeDisplayMatchingCoverage (nativeDisplay nativeUniform reflectCartesian)
open SignatureNativeCheckedOpeningUniformity (toCell)
open SignatureNativeCheckedOpeningCartesian (Cartesian)
open SignatureNativeRelativeKanSmallness (Small SmallAt)
open SignatureNativeFullGuardedJSmallness (displayedSmall)
open SignatureNativeSmallAttachmentHomotopy (Localized)
open SignatureNativeSmallAttachmentCompletion (candidate)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers ContractedFibres)
open GuardedDerivedInitiality (Initial)
open GuardedCarrierReflection
open RelativeMapHomotopy (endPosition)
open SignatureNativePrefixGuardedCellAttachment (oldLeg newLeg old_meets_new)
open SignatureNativeClockEndpoints (readSign readSign_end)

noncomputable section

private abbrev native := Prefix.native base
private abbrev display := nativeDisplay (P := native)
private abbrev original := display.endpoint

private theorem baseSmall : Small.{0} base :=
  fun _ => ⟨⟨Unit, fun _ => PUnit.unit, fun point => ⟨(), by cases point; rfl⟩⟩⟩

/-- The actual marked relative seed is admissible, yet its strict
    small-display comparison has no Cartesian lift. -/
theorem seed_not_cartesian :
    ¬ Nonempty (Cartesian (P := native.paths) collapse (projection original display.motions)) := by
  rintro ⟨cart⟩
  exact collapse_not_cartesian ⟨reflectCartesian display collapse cart⟩

private def parts : Part.{0} → Shape native.paths
  | .argument => indices native.paths
  | .clock => external native.paths Clock.{0}

abbrev arity := product parts

private abbrev index := productProjection parts .argument
private abbrev clock := productProjection parts .clock
private abbrev entry := reindex original index
private abbrev motions := reindexMotions original index display.motions

/-- Adjoin a literal second copy of the old native member over an
    independent clock, identifying it only at the original lower face. -/
abbrev rule := duplicate entry motions ((projection entry motions).thenMap clock) (single false)

def seedUniform {X Y : native.models.Obj} (f : native.models.Hom X Y) (marked : native.Marked f) :
    UniformFillers (over := (relative rule f).seed) Cofibrations.original :=
  toCell (P := native) f rule
    (SignatureNativePrefixCodeLineEndpointMatching.uniform original index f (nativeUniform f marked))

def cover {X Y : native.models.Obj} (f : native.models.Hom X Y) (marked : native.Marked f) :
    ContractedFibres (rawComparison (attachment rule) f) :=
  rawCover rule f (duplicate_cover entry motions ((projection entry motions).thenMap clock) (single false) f
    (seedUniform f marked))

def actualCollapse : ContractedFibres (rawComparison (attachment rule) collapse) :=
  cover collapse collapse_marked

private def lowerClock : Morphism (indices native.paths) (external native.paths Clock.{0}) where
  map _ := ⟨fun _ => ⟨endPosition false⟩, fun _ _ => rfl⟩
  natural _ := rfl
  preserves _ := rfl

private def chosenPart : ∀ part, Morphism (indices native.paths) (parts part)
  | .argument => Morphism.id _
  | .clock => lowerClock

private abbrev chosenIndex : Morphism (indices native.paths) arity := productLift parts chosenPart

private theorem chosenIndex_reads : chosenIndex.thenMap index = Morphism.id _ :=
  productLift_projection parts chosenPart .argument

/-- The actual seed of the signed attachment fails the previous
    Cartesian test, including after its evaluated clock pullback. -/
theorem actualSeed_not_cartesian :
    ¬ Nonempty (Cartesian (P := native.paths) collapse (projection entry motions)) := by
  rintro ⟨cart⟩
  exact seed_not_cartesian
    ⟨SignatureNativeEndpointMatchingReflection.reflect original index chosenIndex chosenIndex_reads collapse cart
      (nativeUniform (P := native) collapse collapse_marked).contractedFibres⟩

private def resultUniform {X Y : native.models.Obj} (f : native.models.Hom X Y) (marked : native.Marked f) :
    UniformFillers (over := arity.change f) Cofibrations.original :=
  productUniform parts f fun
    | .argument => Classical.choice (native.coreMarked marked).1
    | .clock => UniformFillers.identity _ Cofibrations.original

private theorem resultSmall (X : native.models.Obj) : Small.{0} (arity.space X) := by
  intro d
  let components : (arity.space X).At d → ((parts .argument).space X).At d × Clock.{0}.At d :=
    fun point => (point .argument, point .clock)
  exact SmallAt.of_injective components (fun first next same => funext fun part => by
    cases part
    · exact congrArg Prod.fst same
    · exact congrArg Prod.snd same) ((indexSmall native baseSmall X d).product (clockSmall d))

private abbrev seedSmall (X : native.models.Obj) := displayedSmall (entry.family X).family (resultSmall X)

private abbrev strictStart := SignatureNativeDependentSortInitiality.emptyInitial base
private abbrev start := SignatureNativeDependentSortInitiality.emptyOver (SignatureNativeCodeLineInitiality.emptyFamily base)

private def startInitial :
    Initial (D := Localization.category (D := native.models) native.Marked) start :=
  let Q := Localization.includeMaps (D := native.models) native.Marked
  Localization.initialOfCone native.Marked (fun X => Q.map (strictStart.arrow X))
    (fun _f => (Q.map_comp _ _).symm.trans (congrArg Q.map (strictStart.unique _ _)))
    ((congrArg Q.map (strictStart.unique _ (native.models.id start)).symm).trans (Q.map_id start))

/-- The actual nonconstant signed guard has a small free object in the
    original marked localization of its selectable attachment models. -/
def initial :
    Initial (D := Localized (attachment rule))
      (candidate resultSmall (small rule (seedSmall start) (seedSmall start))) :=
  SignatureNativeGuardedSeedCoverInitiality.localizedInitial rule resultSmall seedSmall seedSmall startInitial
    (fun f mark => (resultUniform f mark).kan) (fun f mark =>
      duplicate_cover entry motions ((projection entry motions).thenMap clock) (single false) f (seedUniform f mark))

section Signed

variable (X : native.models.Obj) {d : Nat} (name : (original.family X).family.total.At d)

private def atClock (side : Bool) : (arity.space X).At d
  | .argument => (original.family X).family.projection.apply name
  | .clock => ⟨endPosition side⟩

private abbrev oldMember (side : Bool) :=
  ((original.family X).family.reindexLift (index.map X)).lift (atClock X name side) name rfl

theorem lower_glued :
    (oldLeg rule X).apply (oldMember X name false) = (newLeg rule X).apply (oldMember X name false) := by
  let chosen := oldMember X name false
  have atParameter : chosen.1 = atClock X name false :=
    ((original.family X).family.reindexLift (index.map X)).lift_parameter (atClock X name false) name rfl
  let probe : (rule.guard.space X).At d := ⟨chosen,
    (single_holds.{0} false (⟨endPosition false⟩ : Clock.At d)).mpr rfl |> fun visible => by
      change (single false).Holds ((clock.map X).apply chosen.1)
      exact (congrArg (fun point => (single false).Holds ((clock.map X).apply point)) atParameter).mpr visible⟩
  exact congrArg (fun map => map.apply probe)
    (SignatureNativePrefixCellAttachment.glue (rule.includeGuard.map X) (rule.boundary.map X))

theorem upper_new (old : (entry.family X).family.total.At d) :
    (oldLeg rule X).apply old ≠ (newLeg rule X).apply (oldMember X name true) := by
  intro same
  let chosen := oldMember X name true
  have atParameter := ((original.family X).family.reindexLift (index.map X)).lift_parameter (atClock X name true) name rfl
  obtain ⟨probe, included, _⟩ := (old_meets_new rule X old chosen).mp same
  have active : (single false).Holds ((clock.map X).apply probe.val.1) := probe.property
  have signed : ((clock.map X).apply probe.val.1).down = (endPosition (e := d) false) :=
    (single_holds.{0} false _).mp active
  have opposite : (endPosition (e := d) false) = endPosition true :=
    signed.symm.trans ((congrArg (fun value => ((clock.map X).apply value.1).down) included).trans
      (congrArg (fun value => ((clock.map X).apply value).down) atParameter))
  exact Bool.noConfusion ((readSign_end false).symm.trans ((congrArg readSign opposite).trans (readSign_end true)))

end Signed
end
end NatCubical.Glue.Sections.SignatureNativeGuardedSeedCollapseExample
