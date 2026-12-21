import CubicalSignatureNativeMixedCheckedClockHistory
import CubicalSignatureNativeSetTransportProfiles

namespace NatCubical.Glue.Sections.SignatureNativeStationaryGraphReceipts

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths Diagram Name Index Total)
open SignatureNativePrefixExpressions (projection)
open SignatureNativeMemberIdentityCartesian (ambient)
open SignatureNativeMixedCheckedClockHistory (History)
open SignatureNativeDependentSorts (Model Arrow)
open SignatureNativeDependentSortDisplays (ofDisplay sigmaIso)
open SignatureNativeSetTransportProfiles (discrete)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativePrefixLexicalSites (Site)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths endpoint constant applyPaths)
open RoofLocalization (Functor)

universe u x y
noncomputable section
set_option maxHeartbeats 1800000

section Criterion

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {X Y : C.Obj} (f : C.Hom X Y)

private abbrev path := P f
private abbrev input := carrier.obj X
private abbrev output := carrier.obj Y
private abbrev apex := carrier.obj (path (P := P) f).apex
private abbrev old := carrier.map f
private abbrev graph := carrier.map (P f).graph
private abbrev left := carrier.map (P f).left

private theorem graph_left_index :
    (graph (P := P) f).index.value.thenMap (left (P := P) f).index.value = Map.identityMap (Index (input (carrier := carrier) (X := X))) :=
  (congrArg (fun move => move.index.value) (carrier.map_comp (P f).graph (P f).left)).symm.trans
    ((congrArg (fun arrow => (carrier.map arrow).index.value) (P f).graph_left).trans
      (congrArg (fun move => move.index.value) (carrier.map_id X)))

private theorem graph_left_total :
    (graph (P := P) f).total.value.thenMap (left (P := P) f).total.value = Map.identityMap (Total (input (carrier := carrier) (X := X))) :=
  (congrArg (fun move => move.total.value) (carrier.map_comp (P f).graph (P f).left)).symm.trans
    ((congrArg (fun arrow => (carrier.map arrow).total.value) (P f).graph_left).trans
      (congrArg (fun move => move.total.value) (carrier.map_id X)))

private abbrev capIndex {S : Context.{u}} (cap : Map S (Total (input (carrier := carrier) (X := X)))) :=
  ((cap.thenMap (input (carrier := carrier) (X := X)).projection.value).thenMap (old (carrier := carrier) f).index.value).thenMap
    (constant (Index (output (carrier := carrier) (Y := Y))))

private abbrev capLine {S : Context.{u}} (cap : Map S (Total (input (carrier := carrier) (X := X)))) :=
  (cap.thenMap (old (carrier := carrier) f).total.value).thenMap (constant (Total (output (carrier := carrier) (Y := Y))))

/-- Over the stationary original index and with a given reached lower
    cap, the entire target line is forced to be the stationary cap.
    The statement quantifies over arbitrary generalized names. -/
def StationaryAt : Prop :=
  ∀ {S : Context.{u}} (cap : Map S (Total (input (carrier := carrier) (X := X))))
    (line : Map S (paths (Total (output (carrier := carrier) (Y := Y))))),
    line.thenMap (applyPaths (output (carrier := carrier) (Y := Y)).projection.value) = capIndex f cap →
    line.thenMap (endpoint _ false) = cap.thenMap (old (carrier := carrier) f).total.value →
    line = capLine f cap

private abbrev Requests :=
  (apex (P := P) f).projection.value.pullback (graph (P := P) f).index.value

private abbrev requestApex :=
  (apex (P := P) f).projection.value.pullbackForget (graph (P := P) f).index.value

private abbrev requestCap := (requestApex (P := P) f).thenMap (left (P := P) f).total.value

private theorem requestCap_index {d : Nat} (point : (Requests (P := P) f).At d) :
    (input (carrier := carrier) (X := X)).projection.value.apply ((requestCap (P := P) f).apply point) = point.val.1 :=
  ((left (P := P) f).commutes_at point.val.2).symm.trans
    ((congrArg (left (P := P) f).index.value.apply point.property).trans
      (congrArg (fun map => map.apply point.val.1) (graph_left_index (P := P) f)))

private theorem request_line_projects :
    ((requestApex (P := P) f).thenMap (P f).totalLine).thenMap (applyPaths (output (carrier := carrier) (Y := Y)).projection.value) =
      capIndex f (requestCap (P := P) f) := by
  apply Map.equal_of_apply_eq
  intro d point
  exact (congrArg (fun map => map.apply point.val.2) (P f).projects).trans
    ((congrArg (P f).indexLine.apply point.property).trans
      ((congrArg (fun map => map.apply point.val.1) (P f).index_graph).trans
        (congrArg ((old (carrier := carrier) f).index.value.thenMap (constant (Index (output (carrier := carrier) (Y := Y))))).apply
          (requestCap_index (P := P) f point)).symm))

private theorem request_graph (rigid : StationaryAt (carrier := carrier) f) :
    (requestCap (P := P) f).thenMap (graph (P := P) f).total.value = requestApex (P := P) f := by
  let drawn := (requestCap (P := P) f).thenMap (graph (P := P) f).total.value
  apply (P f).ext (a := drawn)
  · exact Map.equal_of_apply_eq fun point =>
      ((graph (P := P) f).commutes_at ((requestCap (P := P) f).apply point)).symm.trans
        ((congrArg (graph (P := P) f).index.value.apply (requestCap_index (P := P) f point)).trans point.property.symm)
  · exact congrArg (requestCap (P := P) f).thenMap (graph_left_total (P := P) f)
  · exact (congrArg (requestCap (P := P) f).thenMap (P f).total_graph).trans
      (rigid (requestCap (P := P) f) ((requestApex (P := P) f).thenMap (P f).totalLine)
        (request_line_projects (P := P) f) (congrArg (requestApex (P := P) f).thenMap (P f).total_lower)).symm

/-- The inverse image of a complete stationary path is its actual
    lower source member. Stability forces the whole graph readback. -/
def graphLift (rigid : StationaryAt (carrier := carrier) f) : (ambient (projection P) (P f).graph).Lift where
  lift _ named _ := (left (P := P) f).total.value.apply named
  lift_parameter index named fits := requestCap_index (P := P) f ⟨(index, named), fits⟩
  lift_value index named fits :=
    congrArg (fun map => map.apply ⟨(index, named), fits⟩) (request_graph (P := P) f rigid)
  ext {_ first next} _ same :=
    (congrArg (fun map => map.apply first) (graph_left_total (P := P) f)).symm.trans
      ((congrArg (left (P := P) f).total.value.apply same).trans
        (congrArg (fun map => map.apply next) (graph_left_total (P := P) f)))

private def namedStationary {S : Context.{u}} (cap : Map S (Total (input (carrier := carrier) (X := X))))
    (line : Map S (paths (Total (output (carrier := carrier) (Y := Y)))))
    (projects : line.thenMap (applyPaths (output (carrier := carrier) (Y := Y)).projection.value) = capIndex f cap)
    (lower : line.thenMap (endpoint _ false) = cap.thenMap (old (carrier := carrier) f).total.value) :
    Name (old (carrier := carrier) f) (left (P := P) f) (P f).indexLine S where
  index := (cap.thenMap (input (carrier := carrier) (X := X)).projection.value).thenMap (graph (P := P) f).index.value
  value := cap
  line := line
  over := (congrArg (cap.thenMap (input (carrier := carrier) (X := X)).projection.value).thenMap
    (graph_left_index (P := P) f)).symm
  starts := lower
  projects := projects.trans
    (congrArg (cap.thenMap (input (carrier := carrier) (X := X)).projection.value).thenMap (P f).index_graph).symm

/-- A Cartesian graph receipt makes every named stationary-index
    path with the same lower cap strictly stationary in the total. -/
theorem stationary_of_graph (receipt : (ambient (projection P) (P f).graph).Lift) :
    StationaryAt (carrier := carrier) f := by
  intro S cap line projects lower
  let data := namedStationary (P := P) f cap line projects lower
  let named := (P f).read data
  have value : named = cap.thenMap (graph (P := P) f).total.value := by
    apply Map.equal_of_apply_eq
    intro d point
    have fit := congrArg (fun map => map.apply point) ((P f).read_index data)
    let lifted := receipt.lift ((cap.thenMap (input (carrier := carrier) (X := X)).projection.value).apply point)
      (named.apply point) fit
    have draws := receipt.lift_value _ _ fit
    have capRead := congrArg (fun map => map.apply point) ((P f).read_left data)
    have liftedIsCap : lifted = cap.apply point :=
      (congrArg (fun map => map.apply lifted) (graph_left_total (P := P) f)).symm.trans
        ((congrArg (left (P := P) f).total.value.apply draws).trans capRead)
    exact draws.symm.trans (congrArg (graph (P := P) f).total.value.apply liftedIsCap)
  exact ((P f).read_line data).symm.trans
    ((congrArg (fun map => map.thenMap (P f).totalLine) value).trans
      (congrArg cap.thenMap (P f).total_graph))

/-- Exact test for a Cartesian graph of an actual native path diagram. -/
theorem graph_iff_stationary : Nonempty ((ambient (projection P) (P f).graph).Lift) ↔
    StationaryAt (carrier := carrier) f :=
  ⟨fun ⟨receipt⟩ => stationary_of_graph (P := P) f receipt, fun rigid => ⟨graphLift (P := P) f rigid⟩⟩

variable {host : Host.{u}} {a b : Scope.{u}} {start : Site P a} {finish : Site P b}

/-- The one stationary-path calculation supplies all graph receipts
    along any finite genuinely checked mixed history. -/
def mixedReceipts (rigid : StationaryAt (carrier := carrier) f) (history : History host start finish) :
    History.GraphTests f history :=
  History.testsOfCarrier f (graphLift f rigid) history

end Criterion

section DiscreteLabels

variable {B : Context.{u}}

/-- The whole relative path is determined by its index path and its
    lower endpoint. The target display need not have thin fibres. -/
def LowerDeterminesPath (model : Model B) : Prop :=
  ∀ {d : Nat} {first last : (Total model).At (d+1)},
    model.projection.value.apply first = model.projection.value.apply last →
    (Total model).restrict first (CubeSub.close false) = (Total model).restrict last (CubeSub.close false) →
    first = last

theorem stationary_of_lowerDetermines {C : SortCategory.{x,y}}
    {carrier : Functor C (SignatureNativeDependentSorts.category B)} {X Y : C.Obj} (f : C.Hom X Y)
    (rigid : LowerDeterminesPath (carrier.obj Y)) :
    StationaryAt (carrier := carrier) f := by
  intro S cap line projects lower
  apply Map.equal_of_apply_eq
  intro d point
  apply rigid
  · exact (congrArg (fun map => map.apply point) projects).trans
      ((congrArg (fun index => (Index (carrier.obj Y)).restrict index CubeSub.weaken)
        ((carrier.map f).commutes_at (cap.apply point))).trans
        ((carrier.obj Y).projection.value.natural ((carrier.map f).total.value.apply (cap.apply point)) CubeSub.weaken))
  · exact (congrArg (fun map => map.apply point) lower).trans
      (restrict_weaken_close (Total (carrier.obj Y)) ((carrier.map f).total.value.apply (cap.apply point)) false).symm

/-- A genuinely dependent display can satisfy the same test when
    lower restriction is injective in each original displayed fibre. -/
def FibreLowerInjective {A : Context.{u}} (family : Fibrant.{u+1,u} A) : Prop :=
  ∀ {d : Nat} (index : A.At (d+1)),
    Function.Injective (fun value : family.family.fibre index => family.family.restrict value (CubeSub.close false))

private theorem displayedLower {A : Context.{u}} (family : Fibrant.{u+1,u} A) (injective : FibreLowerInjective family)
    {d : Nat} {first last : family.family.total.At (d+1)}
    (index : first.1 = last.1)
    (lower : family.family.total.restrict first (CubeSub.close false) =
      family.family.total.restrict last (CubeSub.close false)) : first = last := by
  rcases first with ⟨first, a⟩
  rcases last with ⟨last, b⟩
  change first = last at index
  subst last
  have same : family.family.restrict a (CubeSub.close false) = family.family.restrict b (CubeSub.close false) :=
    eq_of_heq (Sigma.ext_iff.mp lower).2
  exact Sigma.ext rfl (heq_of_eq (injective first same))

theorem lowerDetermines_of_display (I : SignatureNativeUniverseRoofs.Model B)
    (family : Fibrant.{u+1,u} I.family.total) (injective : FibreLowerInjective family) :
    LowerDeterminesPath (ofDisplay I family) := by
  intro d first last sameIndex lower
  let chart := sigmaIso I family
  have readLower : family.family.total.restrict (chart.backward.apply first) (CubeSub.close false) =
      family.family.total.restrict (chart.backward.apply last) (CubeSub.close false) :=
    (chart.backward.natural first (CubeSub.close false)).trans
      ((congrArg chart.backward.apply lower).trans (chart.backward.natural last (CubeSub.close false)).symm)
  have whole := displayedLower family injective sameIndex readLower
  exact (chart.forward_backward first).symm.trans
    ((congrArg chart.forward.apply whole).trans (chart.forward_backward last))

/-- Any actual map into the displayed target has the native graph
    receipt, with no condition on the source display or the map. -/
def displayedGraphLift {X : Model B} (I : SignatureNativeUniverseRoofs.Model B)
    (family : Fibrant.{u+1,u} I.family.total) (injective : FibreLowerInjective family)
    (arrow : Arrow X (ofDisplay I family)) :
    (ambient (projection (Prefix.native B).paths) ((Prefix.native B).paths arrow).graph).Lift :=
  graphLift (P := (Prefix.native B).paths) arrow
    (stationary_of_lowerDetermines (carrier := (Prefix.native B).carrier) arrow (lowerDetermines_of_display I family injective))

variable (I : SignatureNativeUniverseRoofs.Model B) (L : Type u)

/-- The native total sort with an actual independent, discrete
    small label over a varying fibrant index. -/
def labelled : Model B := ofDisplay I (discrete I.family.total L)

private abbrev labelChart := sigmaIso I (discrete I.family.total L)

private theorem discreteLower : FibreLowerInjective (discrete I.family.total L) :=
  fun _ _ _ same => same

theorem labelPaths : LowerDeterminesPath (labelled I L) :=
  lowerDetermines_of_display I (discrete I.family.total L) (discreteLower I L)

def intoLabelledGraphLift {X : Model B} (arrow : Arrow X (labelled I L)) :
    (ambient (projection (Prefix.native B).paths) ((Prefix.native B).paths arrow).graph).Lift :=
  displayedGraphLift I (discrete I.family.total L) (discreteLower I L) arrow

variable {I} {L}
variable {J : SignatureNativeUniverseRoofs.Model B} {M : Type u}
  (changeIndex : SignatureNativeUniverseRoofs.Arrow I J) (relabel : L → M)

private def moveLabel :
    Map (discrete I.family.total L).family.total (discrete J.family.total M).family.total where
  apply point := ⟨changeIndex.value.apply point.1, relabel point.2⟩
  natural point sub := Sigma.ext (changeIndex.value.natural point.1 sub) HEq.rfl

/-- The actual native arrow changes the index by any strict map,
    and changes each independent label by the given function. -/
def labelArrow : Arrow (labelled I L) (labelled J M) where
  index := changeIndex
  total := ⟨((labelChart I L).backward.thenMap (moveLabel changeIndex relabel)).thenMap (labelChart J M).forward,
    fun point => changeIndex.over ((labelChart I L).backward.apply point).1⟩
  commutes := FamilyMap.equal_of_value_eq fun _ => rfl

/-- Neither injectivity nor surjectivity of the label map is used
    to construct the graph receipt at the original moving index. -/
def labelGraphLift :
    (ambient (projection (Prefix.native B).paths) ((Prefix.native B).paths (labelArrow changeIndex relabel)).graph).Lift :=
  intoLabelledGraphLift J M (labelArrow changeIndex relabel)

theorem distinct_labels (I : SignatureNativeUniverseRoofs.Model B) {L : Type u} {first last : L}
    (different : first ≠ last) {d : Nat} (point : I.family.total.At d) :
    (labelChart I L).forward.apply ⟨point, first⟩ ≠ (labelChart I L).forward.apply ⟨point, last⟩ := by
  intro same
  apply different
  exact congrArg (fun value : (discrete I.family.total L).family.total.At d => value.2)
    (congrArg (labelChart I L).backward.apply same)

theorem labelArrow_collapses {d : Nat} (point : I.family.total.At d) {first last : L}
    (same : relabel first = relabel last) :
    (labelArrow changeIndex relabel).total.value.apply ((labelChart I L).forward.apply ⟨point, first⟩) =
      (labelArrow changeIndex relabel).total.value.apply ((labelChart I L).forward.apply ⟨point, last⟩) :=
  congrArg (fun label : M => (labelChart J M).forward.apply ⟨changeIndex.value.apply point, label⟩) same

variable {host : Host.{u}} {a b : Scope.{u}}
  {start : Site (Prefix.native B).paths a} {finish : Site (Prefix.native B).paths b}

/-- All graph tests of an actual mixed history are supplied on the
    native moving-index arrow with any independent label map. -/
def labelHistoryReceipts (history : History host start finish) :
    History.GraphTests (P := (Prefix.native B).paths) (labelArrow changeIndex relabel) history :=
  History.testsOfCarrier (P := (Prefix.native B).paths) (labelArrow changeIndex relabel) (labelGraphLift changeIndex relabel) history

end DiscreteLabels

section SplitExample

variable {base : Context.{0}} {I J : SignatureNativeUniverseRoofs.Model base}
    (move : SignatureNativeUniverseRoofs.Arrow I J)

/-- The split projection keeps two target labels and identifies
    genuine distinct native source members at each inhabited index. -/
theorem split_projection_noninjective {d : Nat} (point : I.family.total.At d) :
    ∃ first last : (Total (labelled I (Bool × Bool))).At d, first ≠ last ∧
      (labelArrow move (Prod.fst : Bool × Bool → Bool)).total.value.apply first =
        (labelArrow move (Prod.fst : Bool × Bool → Bool)).total.value.apply last := by
  refine ⟨(labelChart I (Bool × Bool)).forward.apply ⟨point, (false, false)⟩,
    (labelChart I (Bool × Bool)).forward.apply ⟨point, (false, true)⟩, ?_, labelArrow_collapses move Prod.fst point rfl⟩
  exact distinct_labels I (fun equal => Bool.noConfusion (congrArg Prod.snd equal)) point

end SplitExample


end
end NatCubical.Glue.Sections.SignatureNativeStationaryGraphReceipts
