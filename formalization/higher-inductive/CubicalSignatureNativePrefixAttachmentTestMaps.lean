import CubicalSignatureNativePrefixTestEndpointCorner
import CubicalSignatureNativePrefixDerivedArityReplacement
import CubicalSignatureNativePrefixCoherentLoopLifting

namespace NatCubical.Glue.Sections.SignatureNativePrefixAttachmentTestMaps

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixTestArities (Tests)
open SignatureNativePrefixTestEndpointCorner (TestLifting)
open SignatureNativePrefixDerivedArityReplacement (Model Factor)
open SignatureNativePrefixRelativeMapSpaces (Space restrict fst)
open SignatureNativePrefixLoopPairLifting (Mono LiftsMonos inclusion inclusionMono PairLifts restrictionLift restrictionLifts)
open SignatureNativePrefixCoherentLoopLifting (contractedOfLifts)
open SignatureNativePrefixSliceTestHomotopies (Laws)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators (ContractedFibres)

universe u

noncomputable section

/-- The Cartesian model axiom on the literal product union used by
    relative mapping restriction. Its inclusions already are monos. -/
def CartesianUnion (test : Tests.{u}) : Prop :=
  ∀ {X Y K L : Context.{u}} (horizontal : Map X Y) (parameter : Map K L),
    Mono horizontal → Mono parameter → test.weak horizontal ∨ test.weak parameter →
    test.weak (inclusion horizontal parameter)

section Restriction

variable {A X Y E : Context.{u}} (overX : Map X A) (overY : Map Y A) (overE : Map E A)
  (change : Map X Y) (onBase : change.thenMap overY = overX) {test : Tests.{u}}
  (lifting : TestLifting test) (cartesian : CartesianUnion test)

include lifting cartesian in
/-- A raw monomorphism induces a test fibration on relative mapping
    spaces into a test-fibrant target in the same slice. -/
theorem restriction_fibration (mono : Mono change) (fibrant : test.relative overE) :
    test.relative (restrict overX overE overY change onBase) := by
  apply (lifting.relative_iff _).mpr
  intro _ _ parameter parameterMono parameterWeak
  exact restrictionLift overX overY overE change onBase parameter mono parameterMono
    (fun assigned fits => (lifting.relative_iff _).mp fibrant (inclusion change parameter)
      (inclusionMono change parameter) (cartesian change parameter mono parameterMono (.inr parameterWeak))
      assigned ((fst _ _).thenMap overY) fits)

include lifting cartesian in
theorem pair_lifts (mono : Mono change) (weak : test.weak change) (fibrant : test.relative overE) :
    PairLifts overY overE change := by
  intro _ _ parameter parameterMono assigned fits
  exact (lifting.relative_iff _).mp fibrant (inclusion change parameter) (inclusionMono change parameter)
    (cartesian change parameter mono parameterMono (.inl weak)) assigned ((fst _ _).thenMap overY) fits

include lifting cartesian in
/-- A test-trivial change of the actual source extends every relative
    mapping cube and every monic family of already named choices. -/
theorem restriction_lifts (mono : Mono change) (weak : test.weak change) (fibrant : test.relative overE) :
    LiftsMonos (restrict overX overE overY change onBase) :=
  restrictionLifts overX overY overE change onBase mono (pair_lifts overY overE change lifting cartesian mono weak fibrant)

end Restriction

theorem pullback_lifts {S T P : Context.{u}} (map : Map S T) (request : Map P T) (lifts : LiftsMonos map) :
    LiftsMonos (map.pullbackProjection request) := by
  intro K L border mono prescribed goal square
  let payload : Map K S := prescribed.thenMap (map.pullbackForget request)
  have values : payload.thenMap map = border.thenMap (goal.thenMap request) := by
    apply Map.equal_of_apply_eq
    intro d point
    exact (prescribed.apply point).property.trans ((congrArg (fun f => request.apply (f.apply point)) square))
  obtain ⟨completed, onBorder, onGoal⟩ := lifts border mono payload (goal.thenMap request) values
  let whole : Map L (map.pullback request) :=
    ⟨fun point => ⟨(goal.apply point, completed.apply point), congrArg (fun f => f.apply point) onGoal⟩,
      fun point sub => Subtype.ext (Prod.ext (goal.natural point sub) (completed.natural point sub))⟩
  exact ⟨whole, Map.equal_of_apply_eq fun point => Subtype.ext
    (Prod.ext (congrArg (fun f => f.apply point) square).symm (congrArg (fun f => f.apply point) onBorder)), rfl⟩

theorem contraction_weak {S T : Context.{u}} {test : Tests.{u}} (laws : Laws test)
    (map : Map S T) (data : ContractedFibres map) : test.weak map := by
  let homotopy : RelativeMapHomotopy map map := ⟨data.line, data.overLine, data.natural⟩
  have start : (homotopy.atEnd false).value = map.thenMap data.centre := Map.equal_of_apply_eq data.lower
  have finish : (homotopy.atEnd true).value = Map.identityMap _ := Map.equal_of_apply_eq data.upper
  have sectionEq : data.centre.thenMap map = Map.identityMap _ := Map.equal_of_apply_eq data.sectionAt
  exact laws.inverseWeak map data.centre
    (start ▸ (laws.sameCylinder homotopy).mpr (finish.symm ▸ laws.identity _)) (sectionEq.symm ▸ laws.identity _)

section Replaced

variable {A X E : Context.{u}} {test : Tests.{u}} (lifting : TestLifting test) (cartesian : CartesianUnion test)
  (overX : Map X A) (overE : Map E A) (replacement : Factor test overX)

abbrev comparison := restrict overX overE replacement.project replacement.unit replacement.reads

/-- Preserving every original constructor or parameter is expressed
    by a literal pullback of the restriction. The natural contractions
    exist for arbitrary named parameter families. -/
def comparison_contracts (fibrant : test.relative overE) {P : Context.{u}} (request : Map P (Space overX overE)) :
    ContractedFibres ((comparison overX overE replacement).pullbackProjection request) :=
  contractedOfLifts _ (pullback_lifts _ request
    (restriction_lifts overX replacement.project overE replacement.unit replacement.reads lifting cartesian
      replacement.mono replacement.weak fibrant))

include lifting cartesian in
theorem comparison_weak (laws : Laws test) (fibrant : test.relative overE)
    {P : Context.{u}} (request : Map P (Space overX overE)) :
    test.weak ((comparison overX overE replacement).pullbackProjection request) :=
  contraction_weak laws _ (comparison_contracts lifting cartesian overX overE replacement fibrant request)

end Replaced
end
end NatCubical.Glue.Sections.SignatureNativePrefixAttachmentTestMaps
