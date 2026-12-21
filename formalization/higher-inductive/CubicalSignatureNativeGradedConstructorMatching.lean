import CubicalSignatureNativeGradedClockCriterion
import CubicalSignatureNativeCheckedEndpointMatchingUniform
import CubicalSignatureNativeCodeLineTableMatching

namespace NatCubical.Glue.Sections.SignatureNativeGradedConstructorMatching

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeGradedClockDisplays (Discrete profile family model gradeMap profileMove displayMove display_reads arrow graphLift)
open SignatureNativeGradedClockCriterion (ReachableBijective ordinaryLift reachable_of_ordinary)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativeDependentSortDisplays (sigmaIso)
open SignatureNativeDependentSorts (matchingTarget matchingMap Marked)
open SignatureNativeDependentFibrations (Chosen)
open SignatureNativeClockMatchingFactorization (ordinary)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPathFibration (pullbackKan)
open BrownDenominators (UniformFillers)
open DependentProduct (matchingArgument)
open CubicalMaps (Iso)

universe u
noncomputable section
set_option maxHeartbeats 2100000

variable {B : Context.{u}} {K H : Type u} {I J : SignatureNativeUniverseRoofs.Model B}
  (rotate : K → H) {F : K → Type u} {G : H → Type u} (relabel : ∀ k, F k → G (rotate k))
  (change : SignatureNativeUniverseRoofs.Arrow I J)
  (source : Map I.family.total (Discrete K)) (target : Map J.family.total (Discrete H))
  (grades : source.thenMap (gradeMap rotate) = change.value.thenMap target)

private abbrev old := family source F
private abbrev new := family target G
private abbrev sourceIn := (profile F).family.reindexFamilyMap source
private abbrev targetIn := (profile G).family.reindexFamilyMap target
private abbrev templateMatching := matchingArgument (profileMove rotate relabel)
private abbrev templateRequests := (profile G).family.projection.pullback (gradeMap rotate)
private abbrev displayed := displayMove rotate relabel change source target grades
private abbrev requests := (new (G := G) target).family.projection.pullback change.value
private abbrev matching := matchingArgument (displayed rotate relabel change source target grades)

/-- The original relative Kan composition of a grade-only matching
    map keeps the old cap. Neither injectivity nor surjectivity of
    any label map is needed for this composition. -/
def profileMatchingKan : Kan Cofibrations.original (templateMatching rotate relabel) where
  compose box _ := box.cap
  atUpper box _ := box.capAt
  natural _ _ _ := rfl
  full box _ visible := (box.lower CubeSub.identity visible).symm

private def gradeRequest : Map (requests (G := G) change target) (templateRequests (G := G) rotate) where
  apply point := ⟨(source.apply point.val.1, (targetIn (G := G) target).value.apply point.val.2),
    (congrArg target.apply point.property).trans (congrArg (fun map => map.apply point.val.1) grades).symm⟩
  natural point sub := Subtype.ext (Prod.ext (source.natural point.val.1 sub) ((targetIn (G := G) target).value.natural point.val.2 sub))

private abbrev literal := (templateMatching rotate relabel).pullback (gradeRequest rotate change source target grades)

/-- The actual ordinary matching square is the pullback of the
    grade-only matching square along the grading of its request. -/
def intoProfile : Map (old (F := F) source).family.total (literal rotate relabel change source target grades) where
  apply point := ⟨((matching rotate relabel change source target grades).apply point,
    (sourceIn (F := F) source).value.apply point),
    Subtype.ext (Prod.ext rfl
      (congrArg (fun map => map.apply point) (display_reads rotate relabel change source target grades)).symm)⟩
  natural point sub := Subtype.ext (Prod.ext ((matching rotate relabel change source target grades).natural point sub)
    ((sourceIn (F := F) source).value.natural point sub))

private theorem fitsProfile {d : Nat} (point : (literal rotate relabel change source target grades).At d) :
    (profile F).family.projection.apply point.val.2 = source.apply point.val.1.val.1 :=
  congrArg (fun request => request.val.1) point.property

private def fromProfile : Map (literal rotate relabel change source target grades) (old (F := F) source).family.total :=
  liftMap ((profile F).family.reindexLift source)
    ⟨fun point => point.val.1.val.1, fun _ _ => rfl⟩
    ((templateMatching rotate relabel).pullbackForget (gradeRequest rotate change source target grades))
    (fitsProfile rotate relabel change source target grades)

private theorem fromProfile_parameter {d : Nat} (point : (literal rotate relabel change source target grades).At d) :
    ((fromProfile rotate relabel change source target grades).apply point).1 = point.val.1.val.1 :=
  ((profile F).family.reindexLift source).lift_parameter _ _ (fitsProfile rotate relabel change source target grades point)

private theorem fromProfile_grade {d : Nat} (point : (literal rotate relabel change source target grades).At d) :
    (sourceIn (F := F) source).value.apply ((fromProfile rotate relabel change source target grades).apply point) = point.val.2 :=
  ((profile F).family.reindexLift source).lift_value _ _ (fitsProfile rotate relabel change source target grades point)

private theorem fromProfile_value {d : Nat} (point : (literal rotate relabel change source target grades).At d) :
    (displayed rotate relabel change source target grades).value.apply ((fromProfile rotate relabel change source target grades).apply point) =
      point.val.1.val.2 := by
  let restored := (fromProfile rotate relabel change source target grades).apply point
  apply ((profile G).family.reindexLift target).ext
  · exact ((displayed rotate relabel change source target grades).over restored).trans
      ((congrArg change.value.apply (fromProfile_parameter rotate relabel change source target grades point)).trans point.val.1.property.symm)
  · exact (congrArg (fun map => map.apply restored) (display_reads rotate relabel change source target grades)).trans
      ((congrArg (profileMove rotate relabel).value.apply (fromProfile_grade rotate relabel change source target grades point)).trans
        (congrArg (fun request => request.val.2) point.property))

/-- Both original matching coordinates and the supplied profile
    payload are read literally by this pullback chart. -/
def matchingPullbackIso : Iso (old (F := F) source).family.total (literal rotate relabel change source target grades) where
  forward := intoProfile rotate relabel change source target grades
  backward := fromProfile rotate relabel change source target grades
  backward_forward point :=
    ((profile F).family.reindexLift source).ext
      (fromProfile_parameter rotate relabel change source target grades ((intoProfile rotate relabel change source target grades).apply point))
      (fromProfile_grade rotate relabel change source target grades ((intoProfile rotate relabel change source target grades).apply point))
  forward_backward point := Subtype.ext (Prod.ext
    (Subtype.ext (Prod.ext (fromProfile_parameter rotate relabel change source target grades point)
      (fromProfile_value rotate relabel change source target grades point)))
    (fromProfile_grade rotate relabel change source target grades point))

def displayedMatchingKan : Kan Cofibrations.original (matching rotate relabel change source target grades) :=
  let chart := matchingPullbackIso rotate relabel change source target grades
  let projected := (templateMatching rotate relabel).pullbackProjection (gradeRequest rotate change source target grades)
  have same : chart.over (matching rotate relabel change source target grades) = projected :=
    Map.equal_of_apply_eq fun point => (congrArg (fun value => value.val.1) (chart.forward_backward point))
  chart.readKan _ (same.symm ▸ pullbackKan (templateMatching rotate relabel)
    (gradeRequest rotate change source target grades) (profileMatchingKan rotate relabel))


private abbrev original := arrow rotate relabel change source target grades
private abbrev sourceChart := sigmaIso I (old (F := F) source)
private abbrev targetChart := sigmaIso J (new (G := G) target)

private def nativeRequestIso :
    Iso (matchingTarget (original rotate relabel change source target grades)) (requests (G := G) change target) where
  forward :=
    ⟨fun point => ⟨(point.val.2, (targetChart (G := G) target).backward.apply point.val.1), point.property.symm⟩,
      fun point sub => Subtype.ext (Prod.ext rfl ((targetChart (G := G) target).backward.natural point.val.1 sub))⟩
  backward :=
    ⟨fun point => ⟨((targetChart (G := G) target).forward.apply point.val.2, point.val.1), point.property.symm⟩,
      fun point sub => Subtype.ext (Prod.ext ((targetChart (G := G) target).forward.natural point.val.2 sub) rfl)⟩
  backward_forward point := Subtype.ext (Prod.ext ((targetChart (G := G) target).forward_backward point.val.1) rfl)
  forward_backward point := Subtype.ext (Prod.ext rfl ((targetChart (G := G) target).backward_forward point.val.2))

private def cartesianOfIsos {A D S T : Context.{u}} {p : Map A S} {q : Map D T}
    (sourceIso : Iso A D) (targetIso : Iso S T)
    (square : ∀ {d} (point : A.At d), q.apply (sourceIso.forward.apply point) = targetIso.forward.apply (p.apply point)) :
    (⟨sourceIso.forward, square⟩ : FamilyMap p q targetIso.forward).Lift where
  lift _ value _ := sourceIso.backward.apply value
  lift_parameter _ value fits := Function.LeftInverse.injective targetIso.backward_forward
    ((square (sourceIso.backward.apply value)).symm.trans ((congrArg q.apply (sourceIso.forward_backward value)).trans fits))
  lift_value _ value _ := sourceIso.forward_backward value
  ext _ equal := Function.LeftInverse.injective sourceIso.backward_forward equal

/-- Native relative matching has its original selected Kan
    composition for every graded map, including relabellings that
    are not bijective at a reachable grade. -/
def nativeMatchingKan : Kan Cofibrations.original (matchingMap (original rotate relabel change source target grades)) :=
  let lift := cartesianOfIsos (sourceChart (F := F) source).symm (nativeRequestIso rotate relabel change source target grades)
    (fun point => Subtype.ext (Prod.ext rfl ((targetChart (G := G) target).backward_forward
      ((displayed rotate relabel change source target grades).value.apply ((sourceChart (F := F) source).backward.apply point))).symm))
  lift.liftKan (displayedMatchingKan rotate relabel change source target grades)

/-- The only remaining chosen-fibration premise for the actual
    graded native arrow is the Kan operation on its index map. -/
def chosenFibration (indexKan : Kan Cofibrations.original change.value) :
    Chosen (original rotate relabel change source target grades) :=
  ⟨indexKan, nativeMatchingKan rotate relabel change source target grades⟩

section Marked

private abbrev originalComparison :=
  ordinary (carrier := (Prefix.native B).carrier) (original rotate relabel change source target grades)

private abbrev originalMatching := matchingArgument (originalComparison rotate relabel change source target grades)

private def requestSwap : Iso (matchingTarget (original rotate relabel change source target grades))
    ((model J target G).projection.value.pullback change.value) where
  forward := ⟨fun point => ⟨(point.val.2, point.val.1), point.property.symm⟩, fun _ _ => rfl⟩
  backward := ⟨fun point => ⟨(point.val.2, point.val.1), point.property.symm⟩, fun _ _ => rfl⟩
  backward_forward _ := rfl
  forward_backward _ := rfl

private def ordinaryUniform (marked : Marked (original rotate relabel change source target grades)) :
    UniformFillers (over := originalMatching rotate relabel change source target grades) Cofibrations.original :=
  let swap := requestSwap rotate relabel change source target grades
  UniformFillers.retract (larger := matchingMap (original rotate relabel change source target grades)) {
    intoDomain := Map.identityMap _
    backDomain := Map.identityMap _
    intoBase := swap.backward
    backBase := swap.forward
    intoSquare _ := rfl
    backSquare _ := rfl
    domainCancel _ := rfl
    baseCancel := swap.forward_backward } (Classical.choice marked.2)

private def nativeMatchingUniform (reachable : ReachableBijective rotate relabel source) :
    UniformFillers (over := matchingMap (original rotate relabel change source target grades)) Cofibrations.original :=
  let chart := SignatureNativeCodeLineTableMatching.matchingIso (originalComparison rotate relabel change source target grades)
    (ordinaryLift rotate relabel change source target grades reachable)
  UniformFillers.retract (larger := Map.identityMap _) {
    intoDomain := chart.forward
    backDomain := chart.backward
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare _ := rfl
    backSquare := chart.forward_backward
    domainCancel := chart.backward_forward
    baseCancel _ := rfl } (UniformFillers.identity _ Cofibrations.original)

/-- A genuinely marked native graded arrow is precisely an original
    index mark together with the fibre bijections at reachable grades. -/
theorem marked_iff :
    Marked (original rotate relabel change source target grades) ↔
      SignatureNativeUniverseRoofs.Marked change ∧ ReachableBijective rotate relabel source :=
  ⟨fun marked => ⟨marked.1, reachable_of_ordinary rotate relabel change source target grades
      (ordinaryUniform rotate relabel change source target grades marked)⟩,
    fun conditions => ⟨conditions.1, ⟨nativeMatchingUniform rotate relabel change source target grades conditions.2⟩⟩⟩

open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixCodeDerivation (CodeDerivation)
open SignatureNativeCheckedEndpointMatchingUniform (Certificate preserves)
open SignatureNativePrefixCodeLineEndpointPaths (interpretedArrow)

/-- A checked constructor type with its actual source certificate
    inherits original matching along the marked graded comparison.
    The old mark is constructed from the index mark and reachable
    relabellings, rather than supplied separately. -/
theorem checkedEndpoint {host : Host.{u}} {scope : Scope.{u}}
    {site : Site (Prefix.native B).paths scope} {written : RawTerm}
    (checked : CodeDerivation host site written) (certificate : Certificate checked)
    (indexMarked : SignatureNativeUniverseRoofs.Marked change) (reachable : ReachableBijective rotate relabel source) :
    Nonempty (UniformFillers (over := SignatureNativePrefixUniverseModels.matchingMap
      (interpretedArrow checked.evaluate.endpoint (original rotate relabel change source target grades))) Cofibrations.original) :=
  preserves checked certificate (original rotate relabel change source target grades)
    ((marked_iff rotate relabel change source target grades).mpr ⟨indexMarked, reachable⟩)


open SignatureNativeRawNamedCodeIdentity (Checked)
open SignatureNativeCheckedEndpointMatchingUniform (namedEnds)

/-- A named checked line has both original endpoint matching tests
    along the graded arrow, with its original signed order. -/
theorem checkedNamedEnds {host : Host.{u}} {scope : Scope.{u}}
    {site : Site (Prefix.native B).paths scope} {first last : RawTerm}
    (checked : Checked host site first last) (lower : Certificate checked.lower.tree) (upper : Certificate checked.upper.tree)
    (indexMarked : SignatureNativeUniverseRoofs.Marked change) (reachable : ReachableBijective rotate relabel source)
    (side : Bool) :
    Nonempty (UniformFillers (over := SignatureNativePrefixUniverseModels.matchingMap
      (interpretedArrow (checked.ends side) (original rotate relabel change source target grades))) Cofibrations.original) :=
  namedEnds checked lower upper side (original rotate relabel change source target grades)
    ((marked_iff rotate relabel change source target grades).mpr ⟨indexMarked, reachable⟩)

end Marked


section SplitExample

open SignatureNativeGradedClockCriterion (onlyTrue)
open SignatureNativeMemberIdentityCartesian (ambient)
open SignatureNativePrefixExpressions (projection)

variable {base : Context.{0}} (index : SignatureNativeUniverseRoofs.Model base)

def sourceFibre : Bool → Type
  | false => Unit
  | true => Bool × Bool

def targetFibre : Bool → Type
  | false => Unit
  | true => Bool

def splitRelabel : ∀ grade, sourceFibre grade → targetFibre (id grade)
  | false => id
  | true => Prod.fst

private abbrev oldIndex := FamilyMap.identityFamily index.family.projection

private theorem gradeIdentity : (onlyTrue index).thenMap (gradeMap id) =
    (oldIndex index).value.thenMap (onlyTrue index) :=
  Map.equal_of_apply_eq fun _ => rfl

/-- The split projection is an actual native comparison over the
    original index identity, with two different source labels in
    each displayed target fibre at the reached grade. -/
def splitArrow := arrow id splitRelabel (oldIndex index) (onlyTrue index) (onlyTrue index) (gradeIdentity index)

def splitChosen : Chosen (splitArrow index) :=
  chosenFibration id splitRelabel (oldIndex index) (onlyTrue index) (onlyTrue index) (gradeIdentity index)
    (UniformFillers.identity index.family.total Cofibrations.original).kan

def splitGraph :
    (ambient (projection (Prefix.native base).paths) ((Prefix.native base).paths (splitArrow index)).graph).Lift :=
  graphLift index (onlyTrue index) targetFibre (splitArrow index)

/-- Original Kan matching and a Cartesian stationary graph together
    do not force the original native covering mark. -/
theorem split_not_marked (vertex : index.family.total.At 0) : ¬ Marked (splitArrow index) := by
  intro marked
  have reachable :=
    ((marked_iff id splitRelabel (oldIndex index) (onlyTrue index) (onlyTrue index) (gradeIdentity index)).mp marked).2
  have equal : (false, false) = (false, true) := (reachable true ⟨vertex, rfl⟩).1
    (a₁ := (false, false)) (a₂ := (false, true)) rfl
  exact Bool.noConfusion (congrArg Prod.snd equal)

end SplitExample

end
end NatCubical.Glue.Sections.SignatureNativeGradedConstructorMatching
