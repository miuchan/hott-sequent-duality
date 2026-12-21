import CubicalSignatureNativePointedMappingPaths
import CubicalSignatureAlgebraMapPathComposition

namespace NatCubical.Glue.Sections.SignatureNativePointedRoofDecorations

open BoundSides (CubeSub Dimension)
open SignatureIdentityCompiler (Context)
open SignatureNativePointedRoofs (Model Roof)
open SignatureNativePointedMappingPaths (CoherentMap factor factor_first factor_last factor_along)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers
  (Cocycle)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor)

universe u

noncomputable section

variable {B : Context.{u}} {source target : Model B}

/-- The chosen section is an ordinary native arrow. The point path
lies in the strict fibre of the original marked left leg. -/
structure DecoratedRoof (source target : Model B) where
  roof : Roof source target
  sectionArrow : SignatureNativeUniverseRoofs.Arrow source.family roof.apex.family
  split : sectionArrow.thenFamily roof.left.value = FamilyMap.identityFamily source.family.family.projection
  pointPath : RelativeMapHomotopy source.point roof.left.value.value
  lower : (pointPath.atEnd false).value = source.point.thenMap sectionArrow.value
  upper : (pointPath.atEnd true).value = roof.apex.point

namespace DecoratedRoof

variable (decorated : DecoratedRoof source target)

def evaluateArrow : SignatureNativeUniverseRoofs.Arrow source.family target.family :=
  decorated.sectionArrow.thenFamily decorated.roof.right.value

/-- Evaluate the complete point path using the actual right leg. -/
def evaluateLine : RelativeMapHomotopy (Map.identityMap B) target.family.family.projection where
  line point := decorated.roof.right.value.value.apply (decorated.pointPath.line point)
  lineAt point :=
    let entry := decorated.pointPath.line point
    (decorated.roof.right.value.over entry).trans ((decorated.roof.left.value.over entry).symm.trans
      ((congrArg source.family.family.projection.apply (decorated.pointPath.lineAt point)).trans
        ((source.family.family.projection.natural (source.point.apply point) CubeSub.weaken).symm.trans
          (congrArg (fun base => B.restrict base CubeSub.weaken) (source.sectionAt point)))))
  natural point sub := (decorated.roof.right.value.value.natural (decorated.pointPath.line point) sub.lift).trans
    (congrArg decorated.roof.right.value.value.apply (decorated.pointPath.natural point sub))

private theorem evaluated_end (side : Bool) :
    ((decorated.evaluateLine).atEnd side).value =
      (decorated.pointPath.atEnd side).value.thenMap decorated.roof.right.value.value :=
  Map.equal_of_apply_eq fun point => decorated.roof.right.value.value.natural (decorated.pointPath.line point) (CubeSub.close side)

def evaluate : CoherentMap source target where
  arrow := decorated.evaluateArrow
  homotopy := decorated.evaluateLine
  lower := (decorated.evaluated_end false).trans
    (congrArg (fun name => name.thenMap decorated.roof.right.value.value) decorated.lower)
  upper := (decorated.evaluated_end true).trans
    ((congrArg (fun name => name.thenMap decorated.roof.right.value.value) decorated.upper).trans decorated.roof.right.point_eq)

theorem evaluate_line {d : Nat} (point : B.At d) :
    decorated.evaluate.homotopy.line point =
      decorated.roof.right.value.value.apply (decorated.pointPath.line point) :=
  rfl

/-- A refinement preserves the actual section and every cube of the point path. -/
structure Refinement (first next : DecoratedRoof source target) where
  underlying : SignatureNativePointedRoofs.Refinement first.roof next.roof
  section_eq : first.sectionArrow.thenFamily underlying.value.value = next.sectionArrow
  path_eq : ∀ {d} (point : B.At d),
    underlying.value.value.value.apply (first.pointPath.line point) = next.pointPath.line point

namespace Refinement

variable {first middle last : DecoratedRoof source target}

def identity (decorated : DecoratedRoof source target) : Refinement decorated decorated :=
  ⟨Cocycle.Refinement.identity (D := SignatureNativePointedRoofs.category B) SignatureNativePointedRoofs.Marked decorated.roof,
    FamilyMap.equal_of_value_eq fun _ => rfl, fun _ => rfl⟩

def thenMap (one : Refinement first middle) (two : Refinement middle last) : Refinement first last :=
  ⟨Cocycle.Refinement.compose (D := SignatureNativePointedRoofs.category B) SignatureNativePointedRoofs.Marked one.underlying two.underlying,
    (congrArg (fun sectionArrow => sectionArrow.thenFamily two.underlying.value.value) one.section_eq).trans two.section_eq,
    fun point => (congrArg two.underlying.value.value.value.apply (one.path_eq point)).trans (two.path_eq point)⟩

theorem ext {one two : Refinement first last} (same : one.underlying.value = two.underlying.value) : one = two := by
  have sameUnderlying := Cocycle.Refinement.ext (D := SignatureNativePointedRoofs.category B) (W := SignatureNativePointedRoofs.Marked)
    (one := one.underlying) (two := two.underlying) same
  cases one
  cases two
  cases sameUnderlying
  rfl

private theorem coherent_ext {one two : CoherentMap source target}
    (arrows : one.arrow = two.arrow) (lines : ∀ {d} (point : B.At d), one.homotopy.line point = two.homotopy.line point) :
    one = two := by
  have equalLines : @one.homotopy.line = @two.homotopy.line := funext fun _ => funext lines
  cases one
  cases two
  cases arrows
  rename_i h l u h' l' u'
  cases h
  cases h'
  cases equalLines
  rfl

/-- The chosen section and point path read the same coherent map across a decorated refinement. -/
theorem evaluate_eq (move : Refinement first next) : first.evaluate = next.evaluate := by
  have right := congrArg SignatureNativePointedRoofs.Arrow.value move.underlying.right
  apply coherent_ext
  · exact (congrArg first.sectionArrow.thenFamily right.symm).trans
      (congrArg (fun sectionArrow => sectionArrow.thenFamily next.roof.right.value) move.section_eq)
  · intro d point
    exact (congrArg (fun arrow => arrow.value.apply (first.pointPath.line point)) right.symm).trans
      (congrArg next.roof.right.value.value.apply (move.path_eq point))

end Refinement

/-- The actual strict pointed roof category with the additional retained data. -/
def category (source target : Model B) : SortCategory where
  Obj := DecoratedRoof source target
  Hom := Refinement
  id := Refinement.identity
  thenDo := Refinement.thenMap
  id_then _ := Refinement.ext (SignatureNativePointedRoofs.Arrow.ext (FamilyMap.equal_of_value_eq fun _ => rfl))
  then_id _ := Refinement.ext (SignatureNativePointedRoofs.Arrow.ext (FamilyMap.equal_of_value_eq fun _ => rfl))
  assoc _ _ _ := Refinement.ext (SignatureNativePointedRoofs.Arrow.ext (FamilyMap.equal_of_value_eq fun _ => rfl))

def forget (source target : Model B) : Functor (category source target) (SignatureNativePointedRoofs.roofs source target) where
  obj := fun (roof : DecoratedRoof source target) => roof.roof
  map := fun {a b} (move : Refinement a b) => move.underlying
  map_id _ := rfl
  map_comp _ _ := rfl

end DecoratedRoof

section Connection

open SignatureAlgebraMapCubes (Parameters forget)
open CCHMGeometry (Formula)

variable {T : Presheaf.{u+1}} {over : Map T B}
  (h : RelativeMapHomotopy (Map.identityMap B) over)

private def newAxis {d : Nat} : Dimension (d+1) := .literal 0 true

private def rewriteNewest {d : Nat} (time : Dimension (d+1)) : CubeSub (d+1) (d+1) :=
  Fin.cases time CubeSub.weaken

private theorem rewriteNewest_lift {d e : Nat} (time : Dimension (d+1)) (sub : CubeSub d e) :
    (rewriteNewest time).thenDo sub.lift =
      sub.lift.thenDo (rewriteNewest (time.subst sub.lift)) := by
  funext name
  refine Fin.cases rfl (fun i => ?_) name
  change (sub i).subst CubeSub.weaken = ((sub i).subst CubeSub.weaken).subst (rewriteNewest (time.subst sub.lift))
  rw [Dimension.subst_compose]
  rfl

private theorem rewriteNewest_close {d : Nat} (time : Dimension (d+1)) (side : Bool) :
    (rewriteNewest time).thenDo (CubeSub.close side) = substituteNewest (time.subst (CubeSub.close side)) := by
  funext name
  exact Fin.cases rfl (fun _ => rfl) name

private def prefixClock {d : Nat} (clock : CubeSub 1 d) : Dimension (d+1) :=
  .meet newAxis ((clock 0).subst CubeSub.weaken)

private theorem prefixClock_lift {d e : Nat} (clock : CubeSub 1 d) (sub : CubeSub d e) :
    (prefixClock clock).subst sub.lift = prefixClock (clock.thenDo sub) := by
  change Dimension.meet newAxis (((clock 0).subst CubeSub.weaken).subst sub.lift) =
    Dimension.meet newAxis (((clock 0).subst sub).subst CubeSub.weaken)
  rw [Dimension.subst_compose, weaken_lift, Dimension.subst_compose]

private def prefixAt {d : Nat} (point : B.At d) (clock : CubeSub 1 d) : T.At (d+1) :=
  T.restrict (h.line point) (rewriteNewest (prefixClock clock))

private theorem prefixAt_natural {d e : Nat} (point : B.At d) (clock : CubeSub 1 d) (sub : CubeSub d e) :
    T.restrict (prefixAt h point clock) sub.lift = prefixAt h (B.restrict point sub) (clock.thenDo sub) := by
  unfold prefixAt
  rw [T.compose, rewriteNewest_lift, ← T.compose, h.natural, prefixClock_lift]

private theorem prefixAt_over {d : Nat} (point : B.At d) (clock : CubeSub 1 d) :
    over.apply (prefixAt h point clock) = B.restrict point CubeSub.weaken := by
  unfold prefixAt
  rw [← over.natural, h.lineAt, B.compose]
  rfl

private theorem prefixAt_congruent {d : Nat} (point : B.At d) {a b : CubeSub 1 d} (same : CubeEquivalent a b) :
    prefixAt h point a = prefixAt h point b := by
  apply T.congruent
  intro name valuation
  refine Fin.cases ?_ (fun _ => rfl) name
  have held := (same.after CubeSub.weaken) 0 valuation
  exact congrArg (fun bit => Formula.eval valuation newAxis.erase && bit) held

/-- With exterior clock t, the original path is read at the new
coordinate r through the connection r ∧ t. -/
def prefixLine : RelativeMapHomotopy (forget B 1) over where
  line probe := Quot.lift (prefixAt h probe.1) (fun _ _ same => prefixAt_congruent h probe.1 same) probe.2
  lineAt probe := by
    rcases probe with ⟨point, clock⟩
    induction clock using Quot.ind with
    | mk clock => exact prefixAt_over h point clock
  natural probe sub := by
    rcases probe with ⟨point, clock⟩
    induction clock using Quot.ind with
    | mk clock => exact prefixAt_natural h point clock sub

private def clockEnd (side : Bool) (d : Nat) : CubeSub 1 d :=
  fun _ => if side then .top else .bottom

private def endpointProbe (side : Bool) : Map B (Parameters B 1) where
  apply point := (point, Quot.mk _ (clockEnd side _))
  natural point sub := Prod.ext rfl (by cases side <;> rfl)

private def axisProbe {d : Nat} (point : B.At d) : (Parameters B 1).At (d+1) :=
  (B.restrict point CubeSub.weaken, Quot.mk _ (fun _ => newAxis))

private theorem axisProbe_natural {d e : Nat} (point : B.At d) (sub : CubeSub d e) :
    (Parameters B 1).restrict (axisProbe point) sub.lift = axisProbe (B.restrict point sub) :=
  Prod.ext (restrict_weaken_lift B point sub) rfl

private theorem axisProbe_close {d : Nat} (point : B.At d) (side : Bool) :
    (Parameters B 1).restrict (axisProbe point) (CubeSub.close side) = (endpointProbe side).apply point :=
  Prod.ext (restrict_weaken_close B point side) rfl

private theorem prefixClock_close {d : Nat} (clock : CubeSub 1 d) (side : Bool) :
    (prefixClock clock).subst (CubeSub.close side) =
      .meet (if side then .top else .bottom) (clock 0) := by
  change Dimension.meet (if side then .top else .bottom) (((clock 0).subst CubeSub.weaken).subst (CubeSub.close side)) = _
  rw [Dimension.subst_compose, weaken_close, Dimension.subst_identity]

private theorem prefixAt_end {d : Nat} (point : B.At d) (clock : CubeSub 1 d) (side : Bool) :
    T.restrict (prefixAt h point clock) (CubeSub.close side) =
      T.restrict (h.line point) (substituteNewest (if side then clock 0 else .bottom)) := by
  unfold prefixAt
  rw [T.compose, rewriteNewest_close, prefixClock_close]
  apply T.congruent
  intro name valuation
  refine Fin.cases ?_ (fun _ => rfl) name
  cases side
  · rfl
  · change (true && Formula.eval valuation (clock 0).erase) = Formula.eval valuation (clock 0).erase
    rfl

private theorem prefixLine_lower {d : Nat} (point : (Parameters B 1).At d) :
    T.restrict ((prefixLine h).line point) (CubeSub.close false) = (h.atEnd false).value.apply point.1 := by
  rcases point with ⟨point, clock⟩
  induction clock using Quot.ind with
  | mk clock => exact prefixAt_end h point clock false

private theorem prefixLine_zero {d : Nat} (point : B.At d) :
    (prefixLine h).line ((endpointProbe false).apply point) =
      T.restrict ((h.atEnd false).value.apply point) CubeSub.weaken := by
  change prefixAt h point (clockEnd false d) = T.restrict (T.restrict (h.line point) (CubeSub.close false)) CubeSub.weaken
  unfold prefixAt
  rw [T.compose]
  apply T.congruent
  intro name valuation
  exact Fin.cases (Bool.and_false _) (fun _ => rfl) name

private theorem prefixLine_one {d : Nat} (point : B.At d) :
    (prefixLine h).line ((endpointProbe true).apply point) = h.line point := by
  change prefixAt h point (clockEnd true d) = h.line point
  unfold prefixAt
  refine (T.congruent (h.line point) ?_).trans (T.identity _)
  intro name valuation
  exact Fin.cases (Bool.and_true _) (fun _ => rfl) name

private theorem prefixLine_axis {d : Nat} (point : B.At d) :
    T.restrict ((prefixLine h).line (axisProbe point)) (CubeSub.close true) = h.line point := by
  change T.restrict (prefixAt h (B.restrict point CubeSub.weaken) (fun _ => newAxis)) (CubeSub.close true) = _
  refine (prefixAt_end h _ _ true).trans ?_
  rw [← h.natural, T.compose]
  exact (congrArg (T.restrict (h.line point)) (substituteNewest_lift_weaken d)).trans (T.identity _)

end Connection

section Graph

open SignatureAlgebraMapCubes (Parameters forget)

variable (value : CoherentMap source target)

private abbrev startModel := source.family.family.total

private theorem graph_end (side : Bool) :
    ((RelativeMapHomotopy.stationary value.arrow).atEnd side).value = value.arrow.value :=
  congrArg FamilyMap.value (RelativeMapHomotopy.stationary_end value.arrow side)

private def stationaryFactor : Map (startModel (source := source)) value.apex.family.family.total :=
  factor value.arrow source.family.family.projection (Map.identityMap _) rfl
    (RelativeMapHomotopy.stationary value.arrow) (graph_end value false)

private def graphSection : SignatureNativeUniverseRoofs.Arrow source.family value.apex.family :=
  ⟨stationaryFactor value, fun point => congrArg (fun name => name.apply point)
    (SignatureNativePointedMappingPaths.factor_over value.arrow source.family.family.projection (Map.identityMap _) rfl
      (RelativeMapHomotopy.stationary value.arrow) (graph_end value false))⟩

private theorem graphSection_left :
    (graphSection value).thenFamily value.left.value = FamilyMap.identityFamily source.family.family.projection :=
  FamilyMap.equal_of_value_eq fun point => congrArg (fun name => name.apply point)
    (factor_first value.arrow source.family.family.projection (Map.identityMap _) rfl
      (RelativeMapHomotopy.stationary value.arrow) (graph_end value false))

private theorem graphSection_right : (graphSection value).thenFamily value.right.value = value.arrow :=
  FamilyMap.equal_of_value_eq fun point => congrArg (fun name => name.apply point)
    ((factor_last value.arrow source.family.family.projection (Map.identityMap _) rfl
      (RelativeMapHomotopy.stationary value.arrow) (graph_end value false)).trans (graph_end value true))

private def timedStart : Map (Parameters B 1) (startModel (source := source)) :=
  (forget B 1).thenMap source.point

private theorem timedStart_over : (timedStart (source := source)).thenMap source.family.family.projection = forget B 1 :=
  Map.equal_of_apply_eq fun point => source.sectionAt point.1

private theorem timed_lower :
    ((prefixLine value.homotopy).atEnd false).value = (timedStart (source := source)).thenMap value.arrow.value :=
  Map.equal_of_apply_eq fun point => (prefixLine_lower value.homotopy point).trans
    (congrArg (fun name => name.apply point.1) value.lower)

private def sweep : Map (Parameters B 1) value.apex.family.family.total :=
  factor value.arrow (forget B 1) timedStart timedStart_over (prefixLine value.homotopy) (timed_lower value)

private theorem sweep_first :
    (sweep value).thenMap value.left.value.value = timedStart (source := source) :=
  factor_first value.arrow (forget B 1) timedStart timedStart_over (prefixLine value.homotopy) (timed_lower value)

private theorem sweep_last :
    (sweep value).thenMap value.right.value.value = ((prefixLine value.homotopy).atEnd true).value :=
  factor_last value.arrow (forget B 1) timedStart timedStart_over (prefixLine value.homotopy) (timed_lower value)

private def graphPointPath : RelativeMapHomotopy source.point value.left.value.value where
  line point := (sweep value).apply (axisProbe point)
  lineAt point := (congrArg (fun name => name.apply (axisProbe point)) (sweep_first value)).trans
    (source.point.natural point CubeSub.weaken).symm
  natural point sub := ((sweep value).natural (axisProbe point) sub.lift).trans
    (congrArg (sweep value).apply (axisProbe_natural point sub))

private theorem graphPointPath_end (side : Bool) :
    ((graphPointPath value).atEnd side).value = (endpointProbe side).thenMap (sweep value) :=
  Map.equal_of_apply_eq fun point => ((sweep value).natural (axisProbe point) (CubeSub.close side)).trans
    (congrArg (sweep value).apply (axisProbe_close point side))

private def imagePoint : FamilyMap (Map.identityMap B) target.family.family.projection (Map.identityMap B) :=
  ⟨source.point.thenMap value.arrow.value, fun point =>
    (value.arrow.over (source.point.apply point)).trans (source.sectionAt point)⟩

private theorem sweep_zero :
    (endpointProbe false).thenMap (sweep value) = source.point.thenMap (graphSection value).value := by
  let atSource : source.point.thenMap source.family.family.projection = Map.identityMap B :=
    Map.equal_of_apply_eq source.sectionAt
  let named := RelativeMapHomotopy.stationary (imagePoint value)
  let lower : (named.atEnd false).value = source.point.thenMap value.arrow.value :=
    congrArg FamilyMap.value (RelativeMapHomotopy.stationary_end (imagePoint value) false)
  refine (factor_along value.arrow (forget B 1) timedStart timedStart_over (prefixLine value.homotopy) (timed_lower value)
    (endpointProbe false) (Map.identityMap B) source.point atSource named lower rfl ?_).trans ?_
  · intro d point
    exact (prefixLine_zero value.homotopy point).trans
      (congrArg (fun name => target.family.family.total.restrict (name.apply point) CubeSub.weaken) value.lower)
  · exact (factor_along value.arrow source.family.family.projection (Map.identityMap _) rfl
      (RelativeMapHomotopy.stationary value.arrow) (graph_end value false)
      source.point (Map.identityMap B) source.point atSource named lower rfl (fun _ => rfl)).symm

private theorem sweep_one :
    (endpointProbe true).thenMap (sweep value) = value.apex.point :=
  factor_along value.arrow (forget B 1) timedStart timedStart_over (prefixLine value.homotopy) (timed_lower value)
    (endpointProbe true) (Map.identityMap B) source.point (Map.equal_of_apply_eq source.sectionAt)
    value.homotopy value.lower rfl (prefixLine_one value.homotopy)

/-- The graph section and its point path are chosen from the original native map.
The path at time t records the full prefix of the prescribed coherence. -/
def graph : DecoratedRoof source target where
  roof := value.toRoof
  sectionArrow := graphSection value
  split := graphSection_left value
  pointPath := graphPointPath value
  lower := (graphPointPath_end value false).trans (sweep_zero value)
  upper := (graphPointPath_end value true).trans (sweep_one value)

/-- The evaluation returns the original underlying map and the original whole point path. -/
theorem evaluate_graph : (graph value).evaluate = value := by
  apply DecoratedRoof.Refinement.coherent_ext
  · exact graphSection_right value
  · intro d point
    exact (congrArg (fun name => name.apply (axisProbe point)) (sweep_last value)).trans
      (prefixLine_axis value.homotopy point)

end Graph

end
end NatCubical.Glue.Sections.SignatureNativePointedRoofDecorations
