import CubicalSignatureNativeStationaryGraphReceipts
import CubicalSignatureDiscreteRelabelUniformity
import CubicalSignatureCubicalElements
import CubicalSignatureNativeClockMatchingFactorization
import CubicalSignatureNativeDiscreteClockHistory

namespace NatCubical.Glue.Sections.SignatureNativeGradedClockDisplays

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeDependentSorts (Model Arrow)
open SignatureNativeDependentSortDisplays (ofDisplay sigmaIso)
open SignatureNativePrefixPaths (Index Total)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativeMemberIdentityCartesian (ambient)
open SignatureNativePrefixExpressions (projection)
open SignatureNativePiClockComparison (evaluate evaluate_post)
open SignatureNativeCodeLinePullbacks (Cylinder)
open SignatureNativeCodeLineGeometry (cylinderMap)
open SignatureNativeStationaryGraphReceipts (FibreLowerInjective displayedGraphLift)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths applyPaths)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open SignatureNativePiClockReindex (cartesianFourth)
open CubicalMaps (Iso)

universe u

noncomputable section
set_option maxHeartbeats 2400000

abbrev Discrete (K : Type u) : Context.{u} :=
  SignatureCubicalElements.constantCube (ULift.{u+1,u} K)

variable {K : Type u}

/-- A fixed profile may have different small types at different
    grades. It retains the payload under every substitution. -/
def profile (F : K → Type u) : Fibrant.{u+1,u} (Discrete K) where
  family := {
    fibre := fun grade => F grade.down
    restrict := fun value _ => value
    identity := fun _ => HEq.rfl
    compose := fun _ _ _ => HEq.rfl
    congruent := by intros; exact HEq.rfl }
  kan := {
    compose := fun box _ => box.cap
    atUpper := fun box _ => box.capAt
    natural := fun _ _ _ => rfl
    full := fun box _ active => (box.lower CubeSub.identity active).symm }

variable {A E : Context.{u}} (grade : Map A (Discrete K)) (F : K → Type u)

/-- A varying index inherits the family of grades strictly, and each
    originating fibre can have its own actual type. -/
abbrev family := (profile F).reindex grade

private theorem degree_payload {d e : Nat} (value : (family grade F).family.total.At d) (sub : CubeSub d e) :
    HEq ((family grade F).family.total.restrict value sub).2 value.2 :=
  (profile F).family.reindex_restrict_heq grade value.2 sub

private theorem same_payload {d : Nat} {first last : (family grade F).family.total.At d} (same : first = last) :
    HEq first.2 last.2 := by
  cases same
  rfl

private theorem cast_payload {D T : Type u} (same : D = T) (value : D) : HEq (cast same value) value := by
  cases same
  rfl

theorem fibreLower : FibreLowerInjective (family grade F) := by
  intro d index a b same
  exact eq_of_heq (((profile F).family.reindex_restrict_heq grade a (CubeSub.close false)).symm.trans
    ((heq_of_eq same).trans ((profile F).family.reindex_restrict_heq grade b (CubeSub.close false))))

/-- The actual clock evaluation of a complete cube, using the whole
    generalized clock rather than a signed or vertex specialization. -/
abbrev evaluateCube (A : Context.{u}) := evaluate (Map.identityMap (paths A))

private def evaluation (over : Map E A) :
    FamilyMap (cylinderMap (applyPaths over)) over (evaluateCube A) where
  value := evaluateCube E
  over point := congrArg (fun map => map.apply point)
    ((evaluate_post (Map.identityMap (paths E)) over).symm.trans
      (SignatureNativePiClockComparison.evaluate_pre (applyPaths over) (Map.identityMap (paths A))))

/-- A comparison between the original complete target line and its
    value at a generalized clock. -/
abbrev targetEvaluation (over : Map E A) := evaluation over

private theorem evaluate_payload {d : Nat} (point : (Cylinder (paths (family grade F).family.total)).At d) :
    HEq (((evaluateCube (family grade F).family.total).apply point).2) point.1.2 := by
  obtain ⟨whole, time⟩ := point
  induction time using Quot.ind with
  | mk tick => exact degree_payload grade F whole (substituteNewest (tick 0))

private theorem evaluate_grade {d : Nat} (point : (Cylinder (paths A)).At d) :
    grade.apply ((evaluateCube A).apply point) = grade.apply point.1 := by
  obtain ⟨whole, time⟩ := point
  induction time using Quot.ind with
  | mk tick => exact (grade.natural whole (substituteNewest (tick 0))).symm

private def placed {d : Nat} (parameter : (Cylinder (paths A)).At d)
    (value : (family grade F).family.total.At d) (fits : value.1 = (evaluateCube A).apply parameter) :
    (Cylinder (paths (family grade F).family.total)).At d :=
  (⟨parameter.1, cast (congrArg (fun k => F k.down)
    ((congrArg grade.apply fits).trans (evaluate_grade grade parameter))) value.2⟩, parameter.2)

/-- For any varying graded index, the actual whole-family evaluation
    is Cartesian at every generalized clock. A local payload is
    carried along its original grade identification. -/
def familyEvaluationLift : (targetEvaluation (family grade F).family.projection).Lift where
  lift := placed grade F
  lift_parameter _ _ _ := rfl
  lift_value parameter value fits := by
    let selected := placed grade F parameter value fits
    exact Sigma.ext (((targetEvaluation (family grade F).family.projection).over selected).trans fits.symm)
      ((evaluate_payload grade F selected).trans (cast_payload _ value.2))
  ext {d first last} parameter values := by
    have index : first.1.1 = last.1.1 :=
      congrArg (fun point : (Cylinder (paths A)).At d => point.1) parameter
    have time : first.2 = last.2 := congrArg (fun point : (Cylinder (paths A)).At d => point.2) parameter
    exact Prod.ext (Sigma.ext index ((evaluate_payload grade F first).symm.trans
      ((same_payload grade F values).trans (evaluate_payload grade F last)))) time

section Native

variable {B : Context.{u}} (I : SignatureNativeUniverseRoofs.Model B)
  (tag : Map I.family.total (Discrete K)) (fibres : K → Type u)

/-- The actual two-sort model of the graded family over its original
    small fibrant index. -/
abbrev model : Model B := ofDisplay I (family tag fibres)

private abbrev chart := sigmaIso I (family tag fibres)

private def toNestedClock : Map (Cylinder (paths (Total (model I tag fibres))))
    (Cylinder (paths (family tag fibres).family.total)) :=
  cylinderMap (applyPaths (chart I tag fibres).backward)

private def fromNestedClock : Map (Cylinder (paths (family tag fibres).family.total))
    (Cylinder (paths (Total (model I tag fibres)))) :=
  cylinderMap (applyPaths (chart I tag fibres).forward)

private theorem nestedClock_value {d : Nat} (point : (Cylinder (paths (Total (model I tag fibres)))).At d) :
    (evaluateCube (family tag fibres).family.total).apply ((toNestedClock I tag fibres).apply point) =
      (chart I tag fibres).backward.apply ((evaluateCube (Total (model I tag fibres))).apply point) :=
  ((targetEvaluation (chart I tag fibres).backward).over point).symm

private theorem fromNestedClock_value {d : Nat} (point : (Cylinder (paths (family tag fibres).family.total)).At d) :
    (evaluateCube (Total (model I tag fibres))).apply ((fromNestedClock I tag fibres).apply point) =
      (chart I tag fibres).forward.apply ((evaluateCube (family tag fibres).family.total).apply point) :=
  ((targetEvaluation (chart I tag fibres).forward).over point).symm

/-- Recover the complete original total space trajectory of the
    native graded model, using the actual target value and clock. -/
def nativeEvaluationLift : (targetEvaluation (model I tag fibres).projection.value).Lift where
  lift parameter value fits := (fromNestedClock I tag fibres).apply
    ((familyEvaluationLift tag fibres).lift parameter ((chart I tag fibres).backward.apply value) fits)
  lift_parameter parameter value fits := (familyEvaluationLift tag fibres).lift_parameter parameter _ fits
  lift_value parameter value fits := by
    let chosen := (familyEvaluationLift tag fibres).lift parameter ((chart I tag fibres).backward.apply value) fits
    exact (fromNestedClock_value I tag fibres chosen).trans
      ((congrArg (chart I tag fibres).forward.apply
        ((familyEvaluationLift tag fibres).lift_value parameter _ fits)).trans ((chart I tag fibres).forward_backward value))
  ext {d first last} parameter values := by
    have nested : (toNestedClock I tag fibres).apply first = (toNestedClock I tag fibres).apply last :=
      (familyEvaluationLift tag fibres).ext parameter
        ((nestedClock_value I tag fibres first).trans
          ((congrArg (chart I tag fibres).backward.apply values).trans (nestedClock_value I tag fibres last).symm))
    have cancels (point : (Cylinder (paths (Total (model I tag fibres)))).At d) :
        (fromNestedClock I tag fibres).apply ((toNestedClock I tag fibres).apply point) = point :=
      Prod.ext ((chart I tag fibres).forward_backward point.1) rfl
    exact (cancels first).symm.trans ((congrArg (fromNestedClock I tag fibres).apply nested).trans (cancels last))

/-- Every incoming arrow into the graded family has the Cartesian
    stationary graph needed by the mixed checked history. -/
def graphLift {X : Model B} (arrow : Arrow X (model I tag fibres)) :
    (ambient (projection (Prefix.native B).paths) ((Prefix.native B).paths arrow).graph).Lift :=
  displayedGraphLift I (family tag fibres) (fibreLower tag fibres) arrow

end Native


section Relabelling

open SignatureDiscreteRelabelUniformity (Bijective)

variable {H : Type u} (rotate : K → H) {F : K → Type u} {G : H → Type u}
  (relabel : ∀ k, F k → G (rotate k))

def gradeMap : Map (Discrete K) (Discrete H) :=
  ⟨fun grade => ⟨rotate grade.down⟩, fun _ _ => rfl⟩

/-- A fibrewise label map on a changing grade, retaining that
    grade's own fibre rather than a single constant label type. -/
def profileMove : FamilyMap (profile F).family.projection (profile G).family.projection (gradeMap rotate) :=
  ⟨⟨fun point => ⟨(gradeMap rotate).apply point.1, relabel point.1.down point.2⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

variable (bijective : ∀ k, Bijective (relabel k))

private def targetLabel {d : Nat} (index : (Discrete K).At d) (value : (profile G).family.total.At d)
    (fits : value.1 = (gradeMap rotate).apply index) : G (rotate index.down) :=
  cast (congrArg (fun j => G j.down) fits) value.2

private def preimage {d : Nat} (index : (Discrete K).At d) (value : (profile G).family.total.At d)
    (fits : value.1 = (gradeMap rotate).apply index) : F index.down :=
  Classical.choose ((bijective index.down).2 (targetLabel rotate index value fits))

private theorem preimage_reads {d : Nat} (index : (Discrete K).At d) (value : (profile G).family.total.At d)
    (fits : value.1 = (gradeMap rotate).apply index) :
    relabel index.down (preimage rotate relabel bijective index value fits) = targetLabel rotate index value fits :=
  Classical.choose_spec ((bijective index.down).2 (targetLabel rotate index value fits))

include bijective in
private theorem profile_injective {d : Nat} {first last : (profile F).family.total.At d}
    (same : first.1 = last.1) (values : (profileMove rotate relabel).value.apply first = (profileMove rotate relabel).value.apply last) :
    first = last := by
  rcases first with ⟨first, a⟩
  rcases last with ⟨last, b⟩
  change first = last at same
  subst last
  have labels : relabel first.down a = relabel first.down b := eq_of_heq (Sigma.ext_iff.mp values).2
  exact Sigma.ext rfl (heq_of_eq ((bijective first.down).1 labels))

include bijective in
def profileLift : (profileMove rotate relabel).Lift where
  lift index value fits := ⟨index, preimage rotate relabel bijective index value fits⟩
  lift_parameter _ _ _ := rfl
  lift_value index value fits :=
    Sigma.ext fits.symm ((heq_of_eq (preimage_reads rotate relabel bijective index value fits)).trans (cast_payload _ value.2))
  ext := profile_injective rotate relabel bijective

variable {B : Context.{u}} {I J : SignatureNativeUniverseRoofs.Model B}
  (change : SignatureNativeUniverseRoofs.Arrow I J)
  (source : Map I.family.total (Discrete K)) (target : Map J.family.total (Discrete H))
  (grades : source.thenMap (gradeMap rotate) = change.value.thenMap target)

private def oldPayload : Map (family source F).family.total (profile G).family.total :=
  ((profile F).family.reindexFamilyMap source).value.thenMap (profileMove rotate relabel).value

include grades in
private theorem displayFits {d : Nat} (point : (family source F).family.total.At d) :
    (profile G).family.projection.apply ((oldPayload rotate relabel source).apply point) =
      target.apply (change.value.apply point.1) :=
  congrArg (fun map => map.apply point.1) grades

/-- Interpret the grade-changing map in the original dependent
    displays above the two actually varying indices. -/
def displayMove : FamilyMap (family source F).family.projection (family target G).family.projection change.value where
  value := liftMap ((profile G).family.reindexLift target) ((family source F).family.projection.thenMap change.value)
    (oldPayload rotate relabel source) (displayFits rotate relabel change source target grades)
  over point := ((profile G).family.reindexLift target).lift_parameter _ _
    (displayFits rotate relabel change source target grades point)

theorem display_reads :
    (displayMove rotate relabel change source target grades).value.thenMap ((profile G).family.reindexFamilyMap target).value =
      (oldPayload rotate relabel source) :=
  Map.equal_of_apply_eq fun point => ((profile G).family.reindexLift target).lift_value _ _
    (displayFits rotate relabel change source target grades point)

include bijective in
def displayLift : (displayMove rotate relabel change source target grades).Lift :=
  cartesianFourth ((profile F).family.reindexFamilyMap source) (profileMove rotate relabel)
    ((profile G).family.reindexFamilyMap target) (displayMove rotate relabel change source target grades)
    grades (display_reads rotate relabel change source target grades).symm
    ((profile F).family.reindexLift source) (profileLift rotate relabel bijective) ((profile G).family.reindexLift target)

/-- An actual native arrow with grade-dependent labels and a varying
    index map, preserving the originally specified grading square. -/
def arrow : Arrow (model I source F) (model J target G) where
  index := change
  total :=
    ⟨((chart I source F).backward.thenMap (displayMove rotate relabel change source target grades).value).thenMap
      (chart J target G).forward,
      fun point => (congrArg J.family.projection.apply
        ((displayMove rotate relabel change source target grades).over ((chart I source F).backward.apply point))).trans
        (change.over ((chart I source F).backward.apply point).1)⟩
  commutes := FamilyMap.equal_of_value_eq fun point =>
    ((displayMove rotate relabel change source target grades).over ((chart I source F).backward.apply point)).symm

include bijective in
/-- The actual relative ordinary matching lifts are supplied by
    the given bijections, independently at each retained grade. -/
def arrowLift : (ambient (projection (Prefix.native B).paths) (arrow rotate relabel change source target grades)).Lift where
  lift base value fits := (chart I source F).forward.apply
    ((displayLift rotate relabel bijective change source target grades).lift base ((chart J target G).backward.apply value) fits)
  lift_parameter base value fits := (displayLift rotate relabel bijective change source target grades).lift_parameter base _ fits
  lift_value base value fits := by
    let localLift := displayLift rotate relabel bijective change source target grades
    let called := localLift.lift base ((chart J target G).backward.apply value) fits
    let move := (displayMove rotate relabel change source target grades).value
    have reduced : move.apply ((chart I source F).backward.apply ((chart I source F).forward.apply called)) =
        (chart J target G).backward.apply value :=
      (congrArg move.apply ((chart I source F).backward_forward called)).trans (localLift.lift_value base _ fits)
    exact (congrArg (chart J target G).forward.apply reduced).trans ((chart J target G).forward_backward value)
  ext {_ first last} bases members := by
    let moved := (displayMove rotate relabel change source target grades).value
    have equal : moved.apply ((chart I source F).backward.apply first) = moved.apply ((chart I source F).backward.apply last) :=
      Function.LeftInverse.injective (chart J target G).backward_forward members
    exact Function.LeftInverse.injective (chart I source F).forward_backward
      ((displayLift rotate relabel bijective change source target grades).ext bases equal)

end Relabelling


section Tracks

open SignatureNativeClockMatchingFactorization (TargetTracks ClockRequests trackMatching)
open SignatureNativePathInputRule in
private theorem partial_clock_eval {D : Context.{u}} {d : Nat} (point : (Cylinder (paths D)).At d) :
    (evaluateCube D).apply point = SignatureNativePathInputRule.evaluateCube D point.1 point.2 := by
  obtain ⟨whole, time⟩ := point
  induction time using Quot.ind
  rfl

variable {B : Context.{u}} {X : Model B}
  (I : SignatureNativeUniverseRoofs.Model B) (tag : Map I.family.total (Discrete K)) (F : K → Type u)
  (arrow : Arrow X (model I tag F))

private abbrev P := Prefix.native B
private abbrev diagram := (P (B := B)).paths arrow
private abbrev rawRequests := ClockRequests (P (B := B)).paths arrow
private abbrev rawTracks := TargetTracks (P (B := B)).paths arrow

private def clockParameter : Map (rawRequests I tag F arrow) (Cylinder (paths I.family.total)) where
  apply point := ((diagram I tag F arrow).indexLine.apply point.val.1.1, point.val.1.2)
  natural point sub := Prod.ext ((diagram I tag F arrow).indexLine.natural point.val.1.1 sub) rfl

private theorem atEvaluation {d : Nat} (point : (rawRequests I tag F arrow).At d) :
    (model I tag F).projection.value.apply point.val.2 =
      (evaluateCube I.family.total).apply ((clockParameter I tag F arrow).apply point) :=
  point.property.trans (congrArg (fun map => map.apply point.val.1)
    (SignatureNativePiClockComparison.evaluate_pre (diagram I tag F arrow).indexLine (Map.identityMap _)))

private def namedClock : Map (rawRequests I tag F arrow) (Cylinder (paths (Total (model I tag F)))) :=
  liftMap (nativeEvaluationLift I tag F) (clockParameter I tag F arrow)
    ((model I tag F).projection.value.pullbackForget (evaluate (diagram I tag F arrow).indexLine)) (atEvaluation I tag F arrow)

private theorem namedClock_index {d : Nat} (point : (rawRequests I tag F arrow).At d) :
    (cylinderMap (applyPaths (model I tag F).projection.value)).apply ((namedClock I tag F arrow).apply point) =
      (clockParameter I tag F arrow).apply point :=
  (nativeEvaluationLift I tag F).lift_parameter _ _ (atEvaluation I tag F arrow point)

private theorem namedClock_value {d : Nat} (point : (rawRequests I tag F arrow).At d) :
    (evaluateCube (Total (model I tag F))).apply ((namedClock I tag F arrow).apply point) = point.val.2 :=
  (nativeEvaluationLift I tag F).lift_value _ _ (atEvaluation I tag F arrow point)

private def restoreTrack : Map (rawRequests I tag F arrow) (rawTracks I tag F arrow) where
  apply point := ⟨(point.val.1, ((namedClock I tag F arrow).apply point).1),
    congrArg Prod.fst (namedClock_index I tag F arrow point)⟩
  natural point sub := Subtype.ext (Prod.ext rfl (congrArg Prod.fst ((namedClock I tag F arrow).natural point sub)))

private theorem keepClock {d : Nat} (point : (rawRequests I tag F arrow).At d) :
    ((namedClock I tag F arrow).apply point).2 = point.val.1.2 :=
  congrArg Prod.snd (namedClock_index I tag F arrow point)

private theorem restoredValue {d : Nat} (point : (rawRequests I tag F arrow).At d) :
    (trackMatching (P (B := B)).paths arrow).apply ((restoreTrack I tag F arrow).apply point) = point := by
  apply Subtype.ext
  refine Prod.ext rfl ?_
  let named := (namedClock I tag F arrow).apply point
  have clock : (named.1, point.val.1.2) = named := Prod.ext rfl (keepClock I tag F arrow point).symm
  exact (partial_clock_eval (named.1, point.val.1.2)).symm.trans
    ((congrArg (evaluateCube (Total (model I tag F))).apply clock).trans (namedClock_value I tag F arrow point))

private theorem restoredTrack {d : Nat} (track : (rawTracks I tag F arrow).At d) :
    (restoreTrack I tag F arrow).apply ((trackMatching (P (B := B)).paths arrow).apply track) = track := by
  let request := (trackMatching (P (B := B)).paths arrow).apply track
  have same : (namedClock I tag F arrow).apply request = (track.val.2, track.val.1.2) := by
    apply (nativeEvaluationLift I tag F).ext
    · have placedTrack : (cylinderMap (applyPaths (model I tag F).projection.value)).apply
          (track.val.2, track.val.1.2) = (clockParameter I tag F arrow).apply request :=
        Prod.ext track.property rfl
      exact (namedClock_index I tag F arrow request).trans placedTrack.symm
    · exact (namedClock_value I tag F arrow request).trans (partial_clock_eval (track.val.2, track.val.1.2)).symm
  exact Subtype.ext (Prod.ext rfl (congrArg Prod.fst same))

/-- The concrete graded model identifies actual target clock requests
    with the corresponding complete target trajectories, at all ranks. -/
def trackIso : Iso (rawTracks I tag F arrow) (rawRequests I tag F arrow) where
  forward := trackMatching (P (B := B)).paths arrow
  backward := restoreTrack I tag F arrow
  backward_forward := restoredTrack I tag F arrow
  forward_backward := restoredValue I tag F arrow

end Tracks


section Uniform

open SignatureNativeClockMatchingFactorization (ordinary trackMatching Matching)
open BrownDenominators (UniformFillers)
open DependentProduct (ArgumentSection matchingArgument)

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

private def ordinaryIso {S T A D : Context.{u}} {p : Map S A} {q : Map T D} {base : Map A D}
    (move : FamilyMap p q base) (lift : move.Lift) :
    Iso S (q.pullback base) :=
  let names := ArgumentSection.ofLift lift
  { forward := matchingArgument move
    backward := names.choose
    backward_forward point := lift.ext (names.parameter ((matchingArgument move).apply point))
      (names.argument ((matchingArgument move).apply point))
    forward_backward point := congrArg (fun map => map.apply point) names.reads }

open SignatureDiscreteRelabelUniformity (Bijective)

variable {B : Context.{u}} {I J : SignatureNativeUniverseRoofs.Model B}
  {H : Type u} (rotate : K → H) {F : K → Type u} {G : H → Type u}
  (relabel : ∀ k, F k → G (rotate k)) (bijective : ∀ k, Bijective (relabel k))
  (change : SignatureNativeUniverseRoofs.Arrow I J)
  (source : Map I.family.total (Discrete K)) (target : Map J.family.total (Discrete H))
  (grades : source.thenMap (gradeMap rotate) = change.value.thenMap target)

include bijective in
/-- The actual native original clock inherits uniform matching in
    any extent class from the grade-dependent fibre bijections. -/
def uniform (cof : Cofibrations) :
    UniformFillers (over := Matching (Prefix.native B).paths (arrow rotate relabel change source target grades)) cof :=
  let original := arrow rotate relabel change source target grades
  SignatureNativeClockMatchingFactorization.uniform (Prefix.native B).paths original
    (isoUniform (ordinaryIso (ordinary (carrier := (Prefix.native B).carrier) original) (arrowLift rotate relabel bijective change source target grades)) cof)
    (isoUniform (trackIso J target G original) cof)


open SignatureNativeDiscreteClockHistory (indexSite)
open SignatureNativeMixedCheckedClockHistory (History)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixDisplayPresentation (native)
open SignatureNativeClockPrescriptionForPaths (cofibrations)

variable {host : Host.{u}} {scope : Scope.{u}} {finish : Site (Prefix.native B).paths scope}
  (history : History host (indexSite B) finish)

include bijective in
/-- Every mixed checked history from the actual index site has its
    original prescribed choice space contracted for grade-wise
    bijections. All graph and uniform filling receipts are supplied
    by the original native graded displays. -/
def contractedHistory :=
  let original := arrow rotate relabel change source target grades
  let P := Prefix.native B
  let display := native P.paths
  let anchor := ArgumentSection.ofUniform
    (uniform rotate relabel bijective change source target grades Cofibrations.original)
  History.contractedChoices history display.endpoint display.motions original anchor
    (uniform rotate relabel bijective change source target grades (cofibrations P original))
    (History.testsOfCarrier (P := P.paths) original (graphLift J target G original) history)

end Uniform

section Example

open SignatureNativeSetTransportProfiles (discrete)
open SignatureNativeClockMatchingFactorization (Matching)
open BrownDenominators (UniformFillers)

variable (base : Context.{0})

/-- A grade-preserving substitution in the current cube need not fix
    its grade under a model arrow. Here the native index changes
    the grade, while the underlying base cube is retained. -/
def bitIndex := discrete base Bool

def bitGrade : Map (bitIndex base).family.total (Discrete Bool) :=
  ⟨fun point => ⟨point.2⟩, fun _ _ => rfl⟩

def flipIndex : SignatureNativeUniverseRoofs.Arrow (bitIndex base) (bitIndex base) :=
  ⟨⟨fun point => ⟨point.1, !point.2⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

def sourceLabels : Bool → Type
  | false => Unit
  | true => Bool

def targetLabels : Bool → Type
  | false => Bool
  | true => Unit

def changeLabels : ∀ bit, sourceLabels bit → targetLabels (!bit)
  | false => id
  | true => Bool.not

theorem changeLabels_bijective (bit : Bool) : SignatureDiscreteRelabelUniformity.Bijective (changeLabels bit) := by
  cases bit
  · exact ⟨fun _ _ equal => equal, fun value => ⟨value, rfl⟩⟩
  · exact ⟨fun first last equal => (Bool.not_not first).symm.trans ((congrArg Bool.not equal).trans (Bool.not_not last)), fun value => ⟨!value, Bool.not_not value⟩⟩

private theorem example_grade :
    (bitGrade base).thenMap (gradeMap Bool.not) = (flipIndex base).value.thenMap (bitGrade base) :=
  Map.equal_of_apply_eq fun _ => rfl

/-- Both fibres genuinely vary with grade, and this native arrow
    changes the grade and the Boolean labels. -/
def bitArrow : Arrow (model (bitIndex base) (bitGrade base) sourceLabels)
    (model (bitIndex base) (bitGrade base) targetLabels) :=
  arrow Bool.not changeLabels (flipIndex base) (bitGrade base) (bitGrade base) (example_grade base)

theorem bitIndex_flip {d : Nat} (name : base.At d) :
    ((bitGrade base).apply ((flipIndex base).value.apply ⟨name, true⟩)).down = false := rfl

private def bitSource {d : Nat} (name : base.At d) : (Total (model (bitIndex base) (bitGrade base) sourceLabels)).At d :=
  (chart (bitIndex base) (bitGrade base) sourceLabels).forward.apply ⟨⟨name, true⟩, false⟩

/-- At a genuine native source cube, the arrow simultaneously changes
    its index grade and its old Boolean label. -/
theorem bitArrow_read {d : Nat} (name : base.At d) :
    let reached := (chart (bitIndex base) (bitGrade base) targetLabels).backward.apply
      ((bitArrow base).total.value.apply (bitSource base name))
    reached.1.2 = false ∧ HEq reached.2 true := by
  let original : (family (bitGrade base) sourceLabels).family.total.At d := ⟨⟨name, true⟩, false⟩
  let next := displayMove Bool.not changeLabels (flipIndex base) (bitGrade base) (bitGrade base) (example_grade base)
  have reached : (chart (bitIndex base) (bitGrade base) targetLabels).backward.apply
      ((bitArrow base).total.value.apply (bitSource base name)) = next.value.apply original :=
    ((chart (bitIndex base) (bitGrade base) targetLabels).backward_forward _).trans
      (congrArg next.value.apply ((chart (bitIndex base) (bitGrade base) sourceLabels).backward_forward original))
  change _ ∧ _
  rw [reached]
  constructor
  · exact congrArg (fun point : (bitIndex base).family.total.At d => point.2) (next.over original)
  · have read := congrArg (fun map => map.apply original)
      (display_reads Bool.not changeLabels (flipIndex base) (bitGrade base) (bitGrade base) (example_grade base))
    exact (Sigma.ext_iff.mp read).2

def bitUniform (cof : Cofibrations) : UniformFillers (over := Matching (Prefix.native base).paths (bitArrow base)) cof :=
  uniform Bool.not changeLabels changeLabels_bijective (flipIndex base) (bitGrade base) (bitGrade base) (example_grade base) cof

end Example

end
end NatCubical.Glue.Sections.SignatureNativeGradedClockDisplays
