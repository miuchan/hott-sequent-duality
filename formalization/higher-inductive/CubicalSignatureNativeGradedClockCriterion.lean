import CubicalSignatureNativeGradedClockDisplays

namespace NatCubical.Glue.Sections.SignatureNativeGradedClockCriterion

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeGradedClockDisplays (Discrete profile family model gradeMap profileMove displayMove display_reads arrow trackIso)
open SignatureDiscreteRelabelUniformity (Bijective)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixPaths (Total)
open SignatureNativeDependentSortDisplays (sigmaIso)
open SignatureNativeClockMatchingFactorization (ordinary ordinaryUniform Matching)
open SignatureNativeClockPrescriptionForPaths (cofibrations)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open CubicalMaps (Iso)
open DependentProduct (ArgumentSection matchingArgument)
open SignatureNativeMemberIdentityCartesian (ambient)
open SignatureNativePrefixExpressions (projection)

universe u
noncomputable section
set_option maxHeartbeats 2000000

variable {B A : Context.{u}} {K H : Type u}

/-- Only grades read at original source vertices are demanded. -/
def Occurs (grade : Map A (Discrete K)) (k : K) : Prop :=
  ∃ vertex : A.At 0, (grade.apply vertex).down = k

/-- Cubes cannot name an unrealized grade: any constant vertex
    restriction has the very same grade as the whole cube. -/
theorem occurs_at_cube (grade : Map A (Discrete K)) {d : Nat} (point : A.At d) :
    Occurs grade (grade.apply point).down :=
  ⟨A.restrict point (fun _ => .bottom), (congrArg ULift.down (grade.natural point (fun _ => .bottom))).symm⟩

variable {I J : SignatureNativeUniverseRoofs.Model B}
  (rotate : K → H) {F : K → Type u} {G : H → Type u} (relabel : ∀ k, F k → G (rotate k))
  (change : SignatureNativeUniverseRoofs.Arrow I J)
  (source : Map I.family.total (Discrete K)) (target : Map J.family.total (Discrete H))
  (grades : source.thenMap (gradeMap rotate) = change.value.thenMap target)

abbrev ReachableBijective :=
  ∀ grade, Occurs source grade → Bijective (relabel grade)

private abbrev sourceFamily := family source F
private abbrev targetFamily := family target G
private abbrev seeSource := (profile F).family.reindexFamilyMap source
private abbrev seeTarget := (profile G).family.reindexFamilyMap target
private abbrev actual := displayMove rotate relabel change source target grades

private abbrev sourceChart := sigmaIso I (sourceFamily (F := F) source)
private abbrev targetChart := sigmaIso J (targetFamily (G := G) target)
private abbrev native := arrow rotate relabel change source target grades

private theorem cast_payload {D T : Type u} (same : D = T) (value : D) : HEq (cast same value) value := by
  cases same
  rfl

include grades in
private theorem named_grade {d : Nat} (index : I.family.total.At d)
    (value : (targetFamily (G := G) target).family.total.At d)
    (fits : value.1 = change.value.apply index) :
    (target.apply value.1).down = rotate (source.apply index).down :=
  (congrArg (fun point => (target.apply point).down) fits).trans
    (congrArg (fun map => (map.apply index).down) grades).symm

private theorem read_profile {d : Nat} (point : (sourceFamily (F := F) source).family.total.At d) :
    (seeTarget (G := G) target).value.apply ((actual rotate relabel change source target grades).value.apply point) =
      (profileMove rotate relabel).value.apply ((seeSource (F := F) source).value.apply point) :=
  congrArg (fun map => map.apply point) (display_reads rotate relabel change source target grades)

private theorem profile_eq {d : Nat} {a b : (sourceFamily (F := F) source).family.total.At d}
    (same : (profileMove rotate relabel).value.apply ((seeSource (F := F) source).value.apply a) =
      (profileMove rotate relabel).value.apply ((seeSource (F := F) source).value.apply b)) (over : a.1 = b.1) :
    (actual rotate relabel change source target grades).value.apply a =
      (actual rotate relabel change source target grades).value.apply b :=
  ((profile G).family.reindexLift target).ext
    (((actual rotate relabel change source target grades).over a).trans ((congrArg change.value.apply over).trans
      ((actual rotate relabel change source target grades).over b).symm))
    ((read_profile rotate relabel change source target grades a).trans
      (same.trans (read_profile rotate relabel change source target grades b).symm))

private abbrev fOrdinary := ordinary (carrier := (Prefix.native B).carrier) (native rotate relabel change source target grades)
private abbrev fMatch := matchingArgument (fOrdinary rotate relabel change source target grades)
private abbrev fClock := Matching (Prefix.native B).paths (native rotate relabel change source target grades)

section Sufficiency

variable (reached : ReachableBijective rotate relabel source)

private def wanted {d : Nat} (index : I.family.total.At d) (value : (targetFamily (G := G) target).family.total.At d)
    (fits : value.1 = change.value.apply index) : G (rotate (source.apply index).down) :=
  cast (congrArg G (named_grade rotate change source target grades index value fits)) value.2

private def picked {d : Nat} (index : I.family.total.At d) (value : (targetFamily (G := G) target).family.total.At d)
    (fits : value.1 = change.value.apply index) : F (source.apply index).down :=
  Classical.choose ((reached _ (occurs_at_cube source index)).2 (wanted rotate change source target grades index value fits))

private theorem picked_reads {d : Nat} (index : I.family.total.At d) (value : (targetFamily (G := G) target).family.total.At d)
    (fits : value.1 = change.value.apply index) :
    relabel (source.apply index).down (picked rotate relabel change source target grades reached index value fits) =
      wanted rotate change source target grades index value fits :=
  Classical.choose_spec ((reached _ (occurs_at_cube source index)).2 (wanted rotate change source target grades index value fits))

include reached in
private theorem displayed_injective {d : Nat} {a b : (sourceFamily (F := F) source).family.total.At d}
    (over : a.1 = b.1) (same : (actual rotate relabel change source target grades).value.apply a =
      (actual rotate relabel change source target grades).value.apply b) : a = b := by
  rcases a with ⟨i, a⟩
  rcases b with ⟨j, b⟩
  change i = j at over
  subst j
  have observed :=
    (read_profile rotate relabel change source target grades ⟨i, a⟩).symm.trans
      ((congrArg (seeTarget (G := G) target).value.apply same).trans
        (read_profile rotate relabel change source target grades ⟨i, b⟩))
  have labelEquality : relabel (source.apply i).down a = relabel (source.apply i).down b :=
    eq_of_heq (Sigma.ext_iff.mp observed).2
  exact Sigma.ext rfl (heq_of_eq ((reached _ (occurs_at_cube source i)).1 labelEquality))

include reached in
/-- The requested source cube selects its own reachable grade.
    No inverse at an unrealized grade enters this construction. -/
def displayLift : (actual rotate relabel change source target grades).Lift where
  lift index value fits := ⟨index, picked rotate relabel change source target grades reached index value fits⟩
  lift_parameter _ _ _ := rfl
  lift_value index value fits := by
    let point : (sourceFamily (F := F) source).family.total.At _ :=
      ⟨index, picked rotate relabel change source target grades reached index value fits⟩
    apply ((profile G).family.reindexLift target).ext
    · exact ((actual rotate relabel change source target grades).over point).trans fits.symm
    · refine (read_profile rotate relabel change source target grades point).trans ?_
      have indexRead : (gradeMap rotate).apply (source.apply index) = target.apply value.1 :=
        (congrArg (fun map => map.apply index) grades).trans (congrArg target.apply fits).symm
      exact Sigma.ext indexRead
        ((heq_of_eq (picked_reads rotate relabel change source target grades reached index value fits)).trans (cast_payload _ value.2))
  ext := displayed_injective rotate relabel change source target grades reached

/-- The induced original native ordinary comparison is Cartesian
    using only the inverses at reachable grades. -/
def ordinaryLift : (fOrdinary rotate relabel change source target grades).Lift where
  lift base value fits := (sourceChart (F := F) source).forward.apply
    ((displayLift rotate relabel change source target grades reached).lift base ((targetChart (G := G) target).backward.apply value) fits)
  lift_parameter base value fits := (displayLift rotate relabel change source target grades reached).lift_parameter base _ fits
  lift_value base value fits := by
    let chosenLift := displayLift rotate relabel change source target grades reached
    let chosen := chosenLift.lift base ((targetChart (G := G) target).backward.apply value) fits
    let move := (actual rotate relabel change source target grades).value
    have reduced : move.apply ((sourceChart (F := F) source).backward.apply ((sourceChart (F := F) source).forward.apply chosen)) =
        (targetChart (G := G) target).backward.apply value :=
      (congrArg move.apply ((sourceChart (F := F) source).backward_forward chosen)).trans (chosenLift.lift_value base _ fits)
    exact (congrArg (targetChart (G := G) target).forward.apply reduced).trans ((targetChart (G := G) target).forward_backward value)
  ext {_ first last} bases members := by
    let move := (actual rotate relabel change source target grades).value
    have same : move.apply ((sourceChart (F := F) source).backward.apply first) =
        move.apply ((sourceChart (F := F) source).backward.apply last) :=
      Function.LeftInverse.injective (targetChart (G := G) target).backward_forward members
    exact Function.LeftInverse.injective (sourceChart (F := F) source).forward_backward
      ((displayLift rotate relabel change source target grades reached).ext bases same)

end Sufficiency


section Necessity

variable (fill : UniformFillers (over := fMatch rotate relabel change source target grades) Cofibrations.original)

private theorem payload_restriction {d e : Nat}
    (value : (Total (model I source F)).At d) (sub : CubeSub d e) :
    HEq ((sourceChart (F := F) source).backward.apply ((Total (model I source F)).restrict value sub)).2
      ((sourceChart (F := F) source).backward.apply value).2 := by
  let read := (sourceChart (F := F) source).backward
  have natural := (Sigma.ext_iff.mp (read.natural value sub)).2
  exact natural.symm.trans ((profile F).family.reindex_restrict_heq source (read.apply value).2 sub)

private theorem centre_payload {d : Nat} (member : (Total (model I source F)).At d) :
    HEq ((sourceChart (F := F) source).backward.apply member).2
      ((sourceChart (F := F) source).backward.apply
        (fill.contractedFibres.centre.apply ((fMatch rotate relabel change source target grades).apply member))).2 := by
  let contraction := fill.contractedFibres
  let chosen := contraction.line member
  have upper := (Sigma.ext_iff.mp (congrArg (sourceChart (F := F) source).backward.apply (contraction.upper member))).2
  have lower := (Sigma.ext_iff.mp (congrArg (sourceChart (F := F) source).backward.apply (contraction.lower member))).2
  exact upper.symm.trans ((payload_restriction source chosen (CubeSub.close true)).trans
    ((payload_restriction source chosen (CubeSub.close false)).symm.trans lower))

include fill in
/-- The ordinary native matching fibre has at most one discrete
    label. Both boundary restrictions of its selected contraction
    retain that label. -/
theorem ordinary_injective {d : Nat} {a b : (Total (model I source F)).At d}
    (same : (fMatch rotate relabel change source target grades).apply a =
      (fMatch rotate relabel change source target grades).apply b) : a = b := by
  apply Function.LeftInverse.injective (sourceChart (F := F) source).forward_backward
  have centres := congrArg (fun request => (sourceChart (F := F) source).backward.apply
    (fill.contractedFibres.centre.apply request)) same
  exact Sigma.ext (congrArg (fun request => request.val.1) same)
    ((centre_payload rotate relabel change source target grades fill a).trans
      ((Sigma.ext_iff.mp centres).2.trans (centre_payload rotate relabel change source target grades fill b).symm))

include fill in
theorem injective_at_cube {d : Nat} (point : I.family.total.At d) :
    Function.Injective (relabel (source.apply point).down) := by
  intro a b same
  let src := sourceChart (F := F) source
  let dst := targetChart (G := G) target
  let first := src.forward.apply ⟨point, a⟩
  let last := src.forward.apply ⟨point, b⟩
  have profiles : (profileMove rotate relabel).value.apply ((seeSource (F := F) source).value.apply ⟨point, a⟩) =
      (profileMove rotate relabel).value.apply ((seeSource (F := F) source).value.apply ⟨point, b⟩) :=
    Sigma.ext rfl (heq_of_eq same)
  have values : (fOrdinary rotate relabel change source target grades).value.apply first =
      (fOrdinary rotate relabel change source target grades).value.apply last :=
    congrArg (fun member => dst.forward.apply ((actual rotate relabel change source target grades).value.apply member))
      (src.backward_forward ⟨point, a⟩) |>.trans
      ((congrArg dst.forward.apply (profile_eq rotate relabel change source target grades profiles rfl)).trans
        (congrArg (fun member => dst.forward.apply ((actual rotate relabel change source target grades).value.apply member))
          (src.backward_forward ⟨point, b⟩)).symm)
  have chosen : first = last := ordinary_injective rotate relabel change source target grades fill (Subtype.ext (Prod.ext rfl values))
  have labels : (⟨point, a⟩ : (sourceFamily (F := F) source).family.total.At d) = ⟨point, b⟩ :=
    Function.LeftInverse.injective src.backward_forward chosen
  exact eq_of_heq (Sigma.ext_iff.mp labels).2

include fill in
theorem surjective_at_cube {d : Nat} (point : I.family.total.At d) :
    Function.Surjective (relabel (source.apply point).down) := by
  intro label
  let src := sourceChart (F := F) source
  let dst := targetChart (G := G) target
  have gradeEq : rotate (source.apply point).down = (target.apply (change.value.apply point)).down :=
    congrArg (fun map => (map.apply point).down) grades
  let output : (targetFamily (G := G) target).family.total.At d :=
    ⟨change.value.apply point, cast (congrArg G gradeEq) label⟩
  let request := (⟨(point, dst.forward.apply output), rfl⟩ :
    ((model J target G).projection.value.pullback change.value).At d)
  let selected := fill.contractedFibres.centre.apply request
  have found := fill.contractedFibres.sectionAt request
  have sourceIndex : (src.backward.apply selected).1 = point := congrArg (fun request => request.val.1) found
  let preimage := cast (congrArg (fun index => F (source.apply index).down) sourceIndex) (src.backward.apply selected).2
  have named : src.backward.apply selected = ⟨point, preimage⟩ :=
    Sigma.ext sourceIndex (cast_payload _ (src.backward.apply selected).2).symm
  have correct := congrArg (fun request => request.val.2) found
  have readsOutput : (actual rotate relabel change source target grades).value.apply ⟨point, preimage⟩ = output :=
    Function.LeftInverse.injective dst.backward_forward
      ((congrArg (fun member => dst.forward.apply ((actual rotate relabel change source target grades).value.apply member))
        named).symm.trans correct)
  have profileReads :
      (profileMove rotate relabel).value.apply ((seeSource (F := F) source).value.apply ⟨point, preimage⟩) =
        (seeTarget (G := G) target).value.apply output :=
    (read_profile rotate relabel change source target grades ⟨point, preimage⟩).symm.trans
      (congrArg (seeTarget (G := G) target).value.apply readsOutput)
  exact ⟨preimage, eq_of_heq ((Sigma.ext_iff.mp profileReads).2.trans (cast_payload _ label))⟩

include fill in
/-- Original ordinary matching fills force the fibre relabelling to
    be bijective at every grade occurring at a source vertex. -/
theorem reachable_of_ordinary : ReachableBijective rotate relabel source := by
  intro grade occurs
  obtain ⟨vertex, read⟩ := occurs
  subst grade
  exact ⟨injective_at_cube rotate relabel change source target grades fill vertex,
    surjective_at_cube rotate relabel change source target grades fill vertex⟩

end Necessity

section Criterion

private def isoUniform {S T : Context.{u}} (iso : Iso S T) (cof : Cofibrations) :
    UniformFillers (over := iso.forward) cof :=
  UniformFillers.retract (larger := Map.identityMap T) {
    intoDomain := iso.forward
    backDomain := iso.backward
    intoBase := Map.identityMap T
    backBase := Map.identityMap T
    intoSquare _ := rfl
    backSquare := iso.forward_backward
    domainCancel := iso.backward_forward
    baseCancel _ := rfl } (UniformFillers.identity T cof)

private def ordinaryIso (reached : ReachableBijective rotate relabel source) :
    Iso (Total (model I source F)) ((model J target G).projection.value.pullback change.value) :=
  let lift := ordinaryLift rotate relabel change source target grades reached
  let choice := ArgumentSection.ofLift lift
  { forward := fMatch rotate relabel change source target grades
    backward := choice.choose
    backward_forward point := lift.ext (choice.parameter ((fMatch rotate relabel change source target grades).apply point))
      (choice.argument ((fMatch rotate relabel change source target grades).apply point))
    forward_backward point := congrArg (fun map => map.apply point) choice.reads }

/-- The fixed actual clock needs inverses only at reachable grades.
    The same construction works for arbitrary classes of extents. -/
def uniformOfReachable (reached : ReachableBijective rotate relabel source) (cof : Cofibrations) :
    UniformFillers (over := fClock rotate relabel change source target grades) cof :=
  SignatureNativeClockMatchingFactorization.uniform (Prefix.native B).paths (native rotate relabel change source target grades)
    (isoUniform (ordinaryIso rotate relabel change source target grades reached) cof)
    (isoUniform (trackIso J target G (native rotate relabel change source target grades)) cof)

theorem uniform_iff :
    Nonempty (UniformFillers (over := fClock rotate relabel change source target grades) Cofibrations.original) ↔
      ReachableBijective rotate relabel source :=
  ⟨fun ⟨fill⟩ => reachable_of_ordinary rotate relabel change source target grades
      (ordinaryUniform (Prefix.native B).paths (native rotate relabel change source target grades) fill),
    fun reached => ⟨uniformOfReachable rotate relabel change source target grades reached Cofibrations.original⟩⟩

open SignatureNativePiAdjoinedGraph (original_allowed)

/-- The same reachable-grade criterion is exact for the class
    adjoining the actual stationary graph to the original extents. -/
theorem graphUniform_iff :
    Nonempty (UniformFillers (over := fClock rotate relabel change source target grades)
      (cofibrations (Prefix.native B) (native rotate relabel change source target grades))) ↔
      ReachableBijective rotate relabel source := by
  constructor
  · rintro ⟨fill⟩
    exact (uniform_iff rotate relabel change source target grades).mp
      ⟨{ lifts := fun face allowed => fill.lifts face (original_allowed _ allowed)
         natural := fun allowed => fill.natural (original_allowed _ allowed) }⟩
  · intro reached
    exact ⟨uniformOfReachable rotate relabel change source target grades reached _⟩


open SignatureNativeDiscreteClockHistory (indexSite)
open SignatureNativeMixedCheckedClockHistory (History)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeGradedClockDisplays (graphLift)

variable {host : Host.{u}} {scope : Scope.{u}} {finish : Site (Prefix.native B).paths scope}
  (history : History host (indexSite B) finish)

/-- Every actual mixed binder history at the native index site has
    its prescribed clock-choice space contracted from the inverses
    on reachable grades alone. -/
def contractedHistory (reached : ReachableBijective rotate relabel source) :=
  let P := Prefix.native B
  let present := SignatureNativePrefixDisplayPresentation.native P.paths
  let original := arrow rotate relabel change source target grades
  let anchor := ArgumentSection.ofUniform
    (uniformOfReachable rotate relabel change source target grades reached Cofibrations.original)
  History.contractedChoices history present.endpoint present.motions original anchor
    (uniformOfReachable rotate relabel change source target grades reached (cofibrations P original))
    (History.testsOfCarrier (P := P.paths) original (graphLift J target G original) history)

end Criterion


section MissingGrade

variable {base : Context.{0}} (index : SignatureNativeUniverseRoofs.Model base)

/-- The source reaches the true grade only, even if its actual
    native index has nonstationary paths of its own. -/
def onlyTrue : Map index.family.total (Discrete Bool) :=
  ⟨fun _ => ⟨true⟩, fun _ _ => rfl⟩

def exampleFibre : Bool → Type
  | false => Bool
  | true => Unit

def exampleRelabel : ∀ bit, exampleFibre bit → exampleFibre (id bit)
  | false => fun _ => false
  | true => id

theorem missing_grade_nonbijective : ¬ Bijective (exampleRelabel false) := by
  intro bijective
  exact Bool.noConfusion (bijective.1 (a₁ := false) (a₂ := true) rfl)

theorem actual_grades_bijective : ReachableBijective id exampleRelabel (onlyTrue index) := by
  intro bit occurs
  cases bit
  · obtain ⟨vertex, contradicted⟩ := occurs
    exact Bool.noConfusion contradicted
  · exact ⟨fun _ _ same => same, fun x => ⟨x, rfl⟩⟩

private abbrev originalIndexArrow := FamilyMap.identityFamily index.family.projection

private theorem example_grades : (onlyTrue index).thenMap (gradeMap id) =
    ((originalIndexArrow index).value).thenMap (onlyTrue index) :=
  Map.equal_of_apply_eq fun _ => rfl

/-- The actual clock has uniform fills although the unrealized false
    grade has a nonbijective fibre relabelling. -/
def missing_grade_uniform (cof : Cofibrations) :
    UniformFillers (over := fClock id exampleRelabel (originalIndexArrow index)
      (onlyTrue index) (onlyTrue index) (example_grades index)) cof :=
  uniformOfReachable id exampleRelabel (originalIndexArrow index) (onlyTrue index) (onlyTrue index)
    (example_grades index) (actual_grades_bijective index) cof

end MissingGrade

end
end NatCubical.Glue.Sections.SignatureNativeGradedClockCriterion
