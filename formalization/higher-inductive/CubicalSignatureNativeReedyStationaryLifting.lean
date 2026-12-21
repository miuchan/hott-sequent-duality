import CubicalSignatureNativeReedyDiagramLifting
import CubicalSignatureBrownMappingPathFibration
import CubicalPrincipalMatchingGlobalTarget

namespace NatCubical.Glue.Sections.SignatureNativeReedyStationaryLifting

open BoundSides (CubeSub)
open PrincipalMatching (SortCategory Diagram DiagramMap)
open PrincipalMatching.ScheduledTarget (composeMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDiagramMatching (Shape matching matchingMap matchingCone relativeMatching)
open BrownMappingPathFibration (RelativeEnds relativeEnds relativeEndsMap relativeEndsKan pullbackKan)
open CubicalMaps (Iso)

universe u

noncomputable section

variable {J : SortCategory.{u+1,u+1}} {C D : Diagram.{u+1,u+1,u+1} J} (f : DiagramMap C D)

private abbrev proj (i : J.Obj) := f.component i

/-- Whole paths with a specified stationary value in the profile. -/
def stationaryAt (i : J.Obj) : Presheaf.{u+1} where
  At d := {data : (D.carrier i).At d × (C.carrier i).At (d+1) //
    (proj f i).apply data.2 = (D.carrier i).restrict data.1 CubeSub.weaken}
  restrict point sub := ⟨((D.carrier i).restrict point.val.1 sub, (C.carrier i).restrict point.val.2 sub.lift),
    ((proj f i).natural point.val.2 sub.lift).symm.trans
      ((congrArg (fun value => (D.carrier i).restrict value sub.lift) point.property).trans
        (restrict_weaken_lift (D.carrier i) point.val.1 sub))⟩
  identity point := Subtype.ext (Prod.ext ((D.carrier i).identity point.val.1)
    ((congrArg ((C.carrier i).restrict point.val.2) (cube_lift_identity _)).trans ((C.carrier i).identity point.val.2)))
  compose point first next := Subtype.ext (Prod.ext ((D.carrier i).compose point.val.1 first next)
    (((C.carrier i).compose point.val.2 first.lift next.lift).trans
      (congrArg ((C.carrier i).restrict point.val.2) (CubeSub.lift_compose first next))))
  congruent := by
    intro d e point first next equal
    exact Subtype.ext (Prod.ext ((D.carrier i).congruent point.val.1 equal)
      ((C.carrier i).congruent point.val.2 equal.lift))

/-- Two endpoints with equal original profiles. -/
def endpointAt (i : J.Obj) : Presheaf.{u+1} where
  At d := {data : (C.carrier i).At d × (C.carrier i).At d // (proj f i).apply data.1 = (proj f i).apply data.2}
  restrict point sub := ⟨((C.carrier i).restrict point.val.1 sub, (C.carrier i).restrict point.val.2 sub),
    ((proj f i).natural point.val.1 sub).symm.trans
      ((congrArg (fun value => (D.carrier i).restrict value sub) point.property).trans
        ((proj f i).natural point.val.2 sub))⟩
  identity point := Subtype.ext (Prod.ext ((C.carrier i).identity point.val.1) ((C.carrier i).identity point.val.2))
  compose point first next := Subtype.ext (Prod.ext ((C.carrier i).compose point.val.1 first next)
    ((C.carrier i).compose point.val.2 first next))
  congruent := by
    intro d e point first next equal
    exact Subtype.ext (Prod.ext ((C.carrier i).congruent point.val.1 equal)
      ((C.carrier i).congruent point.val.2 equal))

private def pathAction {i j : J.Obj} (edge : J.Hom i j) : Map (stationaryAt f i) (stationaryAt f j) where
  apply point := ⟨((D.arrow edge).apply point.val.1, (C.arrow edge).apply point.val.2),
    (f.commutes edge point.val.2).symm.trans
      ((congrArg (D.arrow edge).apply point.property).trans
        ((D.arrow edge).natural point.val.1 CubeSub.weaken).symm)⟩
  natural point sub := Subtype.ext (Prod.ext ((D.arrow edge).natural point.val.1 sub)
    ((C.arrow edge).natural point.val.2 sub.lift))

private def endpointAction {i j : J.Obj} (edge : J.Hom i j) : Map (endpointAt f i) (endpointAt f j) where
  apply point := ⟨((C.arrow edge).apply point.val.1, (C.arrow edge).apply point.val.2),
    (f.commutes edge point.val.1).symm.trans
      ((congrArg (D.arrow edge).apply point.property).trans (f.commutes edge point.val.2))⟩
  natural point sub := Subtype.ext (Prod.ext ((C.arrow edge).natural point.val.1 sub)
    ((C.arrow edge).natural point.val.2 sub))

def stationary : Diagram.{u+1,u+1,u+1} J where
  carrier := stationaryAt f
  arrow := pathAction f
  identity point := Subtype.ext (Prod.ext (D.identity point.val.1) (C.identity point.val.2))
  compose first next point := Subtype.ext (Prod.ext (D.compose first next point.val.1) (C.compose first next point.val.2))

def endPairs : Diagram.{u+1,u+1,u+1} J where
  carrier := endpointAt f
  arrow := endpointAction f
  identity point := Subtype.ext (Prod.ext (C.identity point.val.1) (C.identity point.val.2))
  compose first next point := Subtype.ext (Prod.ext (C.compose first next point.val.1) (C.compose first next point.val.2))

private theorem end_over {i : J.Obj} {d : Nat} (point : (stationaryAt f i).At d) (sign : Bool) :
    (proj f i).apply ((C.carrier i).restrict point.val.2 (CubeSub.close sign)) = point.val.1 :=
  ((proj f i).natural point.val.2 (CubeSub.close sign)).symm.trans
    ((congrArg (fun value => (D.carrier i).restrict value (CubeSub.close sign)) point.property).trans
      (restrict_weaken_close (D.carrier i) point.val.1 sign))

private def endpointPair (i : J.Obj) : Map (stationaryAt f i) (endpointAt f i) where
  apply point := ⟨((C.carrier i).restrict point.val.2 (CubeSub.close false),
    (C.carrier i).restrict point.val.2 (CubeSub.close true)),
    (end_over f point false).trans (end_over f point true).symm⟩
  natural point sub := Subtype.ext (Prod.ext (Box.end_restrict point.val.2 sub false) (Box.end_restrict point.val.2 sub true))

def endpoints : DiagramMap (stationary f) (endPairs f) where
  component := endpointPair f
  commutes edge point := Subtype.ext (Prod.ext ((C.arrow edge).natural point.val.2 (CubeSub.close false)).symm
    ((C.arrow edge).natural point.val.2 (CubeSub.close true)).symm)

def constant : DiagramMap C (stationary f) where
  component i :=
    ⟨fun point => ⟨((proj f i).apply point, (C.carrier i).restrict point BoundSides.CubeSub.weaken),
      ((proj f i).natural point BoundSides.CubeSub.weaken).symm⟩,
      fun point sub => Subtype.ext (Prod.ext ((proj f i).natural point sub) (restrict_weaken_lift _ point sub))⟩
  commutes edge point := Subtype.ext (Prod.ext (f.commutes edge point) ((C.arrow edge).natural point CubeSub.weaken).symm)

section LocalKan

variable (shape : Shape J) (i : shape.Node)

private abbrev requestSpace := (matchingMap shape (endpoints f) i).pullback (matchingCone shape (endPairs f) i)
private abbrev rel := relativeMatching shape f i
private abbrev relSpace := (matchingMap shape f i).pullback (matchingCone shape D i)

private abbrev atEnd {d : Nat} (request : (requestSpace f shape i).At d) (side : Bool) :=
  if side then request.val.1.val.2 else request.val.1.val.1

private def matchingLine {d : Nat} (request : (requestSpace f shape i).At d) :
    (relSpace f shape i).At (d+1) :=
  ⟨((D.carrier (shape.sort i)).restrict ((proj f (shape.sort i)).apply request.val.1.val.1) CubeSub.weaken,
    ⟨fun edge => (request.val.2.val edge).val.2, fun edge further =>
      congrArg (fun point => point.val.2) (request.val.2.property edge further)⟩),
    Subtype.ext (funext fun j => funext fun edge => by
      have cap := congrArg (fun values => (values.val edge).val.1) request.property
      have projects := (end_over f (request.val.2.val edge) false).symm.trans
        ((congrArg (proj f (shape.sort j)).apply cap).trans (f.commutes (shape.arrow edge) request.val.1.val.1).symm)
      exact (request.val.2.val edge).property.trans
        ((congrArg (fun point => (D.carrier (shape.sort j)).restrict point CubeSub.weaken) projects).trans
          ((D.arrow (shape.arrow edge)).natural ((proj f (shape.sort i)).apply request.val.1.val.1) CubeSub.weaken)))⟩

private theorem matching_end {d : Nat} (request : (requestSpace f shape i).At d) (side : Bool) :
    (rel f shape i).apply (atEnd f shape i request side) =
      (relSpace f shape i).restrict (matchingLine f shape i request) (CubeSub.close side) := by
  apply Subtype.ext
  apply Prod.ext
  · cases side
    · exact (restrict_weaken_close _ _ false).symm
    · exact request.val.1.property.symm.trans (restrict_weaken_close _ _ true).symm
  · apply Subtype.ext
    funext j edge
    cases side
    · exact (congrArg (fun values => (values.val edge).val.1) request.property).symm
    · exact (congrArg (fun values => (values.val edge).val.2) request.property).symm

private def liftsRequest : Map (requestSpace f shape i) (relativeEnds (rel f shape i)) where
  apply request := ⟨matchingLine f shape i request, atEnd f shape i request, matching_end f shape i request⟩
  natural request sub := RelativeEnds.ext _
    (Subtype.ext (Prod.ext ((restrict_weaken_lift _ _ sub).trans
      (congrArg (fun value => (D.carrier (shape.sort i)).restrict value CubeSub.weaken)
        ((proj f (shape.sort i)).natural request.val.1.val.1 sub))) (Subtype.ext rfl)))
    (funext fun side => by cases side <;> rfl)

private abbrev liftsSpace := (relativeEndsMap (rel f shape i)).pullback (liftsRequest f shape i)

private def readLift : Map ((stationary f).carrier (shape.sort i)) (liftsSpace f shape i) where
  apply point := ⟨((relativeMatching shape (endpoints f) i).apply point, point.val.2), by
    apply RelativeEnds.ext
    · exact Subtype.ext (Prod.ext (point.property.trans
      (congrArg (fun value => (D.carrier (shape.sort i)).restrict value CubeSub.weaken)
        (end_over f point false)).symm) (Subtype.ext rfl))
    · funext side
      cases side <;> rfl⟩
  natural point sub := Subtype.ext (Prod.ext ((relativeMatching shape (endpoints f) i).natural point sub) rfl)

private def writeLift : Map (liftsSpace f shape i) ((stationary f).carrier (shape.sort i)) where
  apply point := ⟨((proj f (shape.sort i)).apply point.val.1.val.1.val.1, point.val.2),
    congrArg (fun ends => ends.named.val.1) point.property⟩
  natural point sub := Subtype.ext (Prod.ext ((proj f (shape.sort i)).natural point.val.1.val.1.val.1 sub) rfl)

private theorem write_read {d : Nat} (point : ((stationary f).carrier (shape.sort i)).At d) :
    (writeLift f shape i).apply ((readLift f shape i).apply point) = point :=
  Subtype.ext (Prod.ext (end_over f point false) rfl)

private theorem read_write {d : Nat} (point : (liftsSpace f shape i).At d) :
    (readLift f shape i).apply ((writeLift f shape i).apply point) = point := by
  apply Subtype.ext
  refine Prod.ext ?_ rfl
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · apply Subtype.ext
    exact Prod.ext (congrArg (fun value => value.point false) point.property)
      (congrArg (fun value => value.point true) point.property)
  · apply Subtype.ext
    funext j edge
    apply Subtype.ext
    have capEq := congrArg (fun value => value.point false) point.property
    have lineEq := congrArg (fun value => value.named.val.2.val edge) point.property
    refine Prod.ext ?_ lineEq
    exact ((f.commutes (shape.arrow edge) point.val.1.val.1.val.1).trans
      (congrArg (fun value => (proj f (shape.sort j)).apply ((C.arrow (shape.arrow edge)).apply value)) capEq.symm)).trans
      ((congrArg (proj f (shape.sort j)).apply ((C.arrow (shape.arrow edge)).natural
        point.val.2 (CubeSub.close false)).symm).trans
        ((congrArg (fun line => (proj f (shape.sort j)).apply
          ((C.carrier (shape.sort j)).restrict line (CubeSub.close false))) lineEq).trans
          (end_over f (point.val.1.val.2.val edge) false)))

private def localChart : Iso ((stationary f).carrier (shape.sort i)) (liftsSpace f shape i) where
  forward := readLift f shape i
  backward := writeLift f shape i
  backward_forward := write_read f shape i
  forward_backward := read_write f shape i

/-- Relative stationary endpoint evaluation is Reedy Kan whenever the
    original profile map is relatively Reedy Kan. -/
def endpointsKan (kan : Kan Cofibrations.original (rel f shape i)) :
    Kan Cofibrations.original (relativeMatching shape (endpoints f) i) := by
  let chart := localChart f shape i
  have projection : chart.over (relativeMatching shape (endpoints f) i) =
      (relativeEndsMap (rel f shape i)).pullbackProjection (liftsRequest f shape i) :=
    Map.equal_of_apply_eq fun point => congrArg (fun p => p.val.1) (chart.forward_backward point)
  exact chart.readKan _ (projection.symm ▸
    pullbackKan _ (liftsRequest f shape i) (relativeEndsKan _ kan))

end LocalKan

section Fill

open SignatureNativeReedyDiagramLifting (Vertex Below lift)
open SignatureNativeKanLeftLifting (Lifts)

variable (shape : Shape J) {A B : Diagram.{u+1,u+1,u+1} J}
  (insert : DiagramMap A B) (first next : DiagramMap B C)
  (sameProfile : ∀ i, (first.component i).thenMap (f.component i) = (next.component i).thenMap (f.component i))
  (sameSeed : ∀ i, (insert.component i).thenMap (first.component i) = (insert.component i).thenMap (next.component i))

private def endpointsRequest : DiagramMap B (endPairs f) where
  component i := ⟨fun point => ⟨((first.component i).apply point, (next.component i).apply point),
    congrArg (fun move => move.apply point) (sameProfile i)⟩, fun point sub =>
      Subtype.ext (Prod.ext ((first.component i).natural point sub) ((next.component i).natural point sub))⟩
  commutes edge point := Subtype.ext (Prod.ext (first.commutes edge point) (next.commutes edge point))

private abbrev seedPath := composeMap (composeMap insert first) (constant f)

include sameSeed in
private theorem seedFits (i : shape.Node) :
    ((seedPath f insert first).component (shape.sort i)).thenMap ((endpoints f).component (shape.sort i)) =
      (insert.component (shape.sort i)).thenMap ((endpointsRequest f first next sameProfile).component (shape.sort i)) := by
  apply Map.equal_of_apply_eq
  intro d point
  let src := (first.component (shape.sort i)).apply ((insert.component (shape.sort i)).apply point)
  exact Subtype.ext (Prod.ext (restrict_weaken_close (C.carrier (shape.sort i)) src false)
    ((restrict_weaken_close (C.carrier (shape.sort i)) src true).trans
      (congrArg (fun move => move.apply point) (sameSeed (shape.sort i)))))

variable (fixed : shape.Node → Prop) [DecidablePred fixed]
  (closed : ∀ {i j}, shape.Edge i j → fixed i → fixed j)
  (sameBoundary : ∀ i, fixed i → first.component (shape.sort i) = next.component (shape.sort i))

private def boundary (i : shape.Node) (hit : fixed i) :
    Vertex shape insert (endpoints f) (seedPath f insert first) (endpointsRequest f first next sameProfile) i where
  value := (composeMap first (constant f)).component (shape.sort i)
  seed := rfl
  base := Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext
    (restrict_weaken_close (C.carrier (shape.sort i)) ((first.component (shape.sort i)).apply point) false)
    ((restrict_weaken_close (C.carrier (shape.sort i)) ((first.component (shape.sort i)).apply point) true).trans
      (congrArg (fun move => move.apply point) (sameBoundary i hit))))

/-- Any two lifts with the same profile that agree on the seed and
    the prescribed boundary are joined by one strict diagram of
    stationary paths. It fixes the full seed and boundary, with no
    separate choice of inter-vertex paths or higher compatibility. -/
def stationaryLift (leftLifts : ∀ i, SignatureNativeKanLeftLifting.Lifts (insert.component (shape.sort i)))
    (matchKan : ∀ i, ¬ fixed i → Kan Cofibrations.original (relativeMatching shape f i))
    (rank : Nat) :
    Below shape insert (endpoints f) (seedPath f insert first) (endpointsRequest f first next sameProfile)
      fixed (boundary f shape insert first next sameProfile fixed sameBoundary) rank :=
  lift shape insert (endpoints f) (seedPath f insert first) (endpointsRequest f first next sameProfile)
    fixed (@closed) (boundary f shape insert first next sameProfile fixed sameBoundary)
    (fun edge _ => Map.equal_of_apply_eq ((composeMap first (constant f)).commutes (shape.arrow edge)))
    (seedFits f shape insert first next sameProfile sameSeed) leftLifts
    (fun i miss => endpointsKan f shape i (matchKan i miss)) rank

variable {rank : Nat}
  (solution : Below shape insert (endpoints f) (seedPath f insert first) (endpointsRequest f first next sameProfile)
    fixed (boundary f shape insert first next sameProfile fixed sameBoundary) rank)

private abbrev localMap (i : shape.Node) (present : shape.rank i < rank) := (solution.vertex i present).value

omit [DecidablePred fixed] in
private theorem local_profile (i : shape.Node) (present : shape.rank i < rank) {d : Nat}
    (point : (B.carrier (shape.sort i)).At d) :
    ((localMap f shape insert first next sameProfile fixed sameBoundary solution i present).apply point).val.1 =
      (f.component (shape.sort i)).apply ((first.component (shape.sort i)).apply point) :=
  (end_over f ((localMap f shape insert first next sameProfile fixed sameBoundary solution i present).apply point) false).symm.trans
    (congrArg (f.component (shape.sort i)).apply (congrArg (fun map => (map.apply point).val.1)
      (solution.vertex i present).base))

/-- Read the complete stationary homotopy on the actual carrier at
    each diagram vertex. -/
def line (i : shape.Node) (present : shape.rank i < rank) :
    RelativeMapHomotopy ((first.component (shape.sort i)).thenMap (f.component (shape.sort i)))
      (f.component (shape.sort i)) where
  line point := ((localMap f shape insert first next sameProfile fixed sameBoundary solution i present).apply point).val.2
  lineAt point :=
    ((localMap f shape insert first next sameProfile fixed sameBoundary solution i present).apply point).property.trans
      (congrArg (fun value => (D.carrier (shape.sort i)).restrict value CubeSub.weaken)
        (local_profile f shape insert first next sameProfile fixed sameBoundary solution i present point))
  natural point sub := congrArg (fun value => value.val.2)
    ((localMap f shape insert first next sameProfile fixed sameBoundary solution i present).natural point sub)

omit [DecidablePred fixed] in
theorem line_end (i : shape.Node) (present : shape.rank i < rank) (side : Bool) :
    ((line f shape insert first next sameProfile fixed sameBoundary solution i present).atEnd side).value =
      if side then next.component (shape.sort i) else first.component (shape.sort i) := by
  apply Map.equal_of_apply_eq
  intro d point
  cases side
  · exact congrArg (fun map => (map.apply point).val.1) (solution.vertex i present).base
  · exact congrArg (fun map => (map.apply point).val.2) (solution.vertex i present).base

omit [DecidablePred fixed] in
theorem line_seed (i : shape.Node) (present : shape.rank i < rank) {d : Nat}
    (point : (A.carrier (shape.sort i)).At d) :
    (line f shape insert first next sameProfile fixed sameBoundary solution i present).line
      ((insert.component (shape.sort i)).apply point) =
    (C.carrier (shape.sort i)).restrict ((first.component (shape.sort i)).apply
      ((insert.component (shape.sort i)).apply point)) CubeSub.weaken :=
  congrArg (fun map => (map.apply point).val.2) (solution.vertex i present).seed

omit [DecidablePred fixed] in
theorem line_boundary (i : shape.Node) (present : shape.rank i < rank) (hit : fixed i) {d : Nat}
    (point : (B.carrier (shape.sort i)).At d) :
    (line f shape insert first next sameProfile fixed sameBoundary solution i present).line point =
      (C.carrier (shape.sort i)).restrict ((first.component (shape.sort i)).apply point) CubeSub.weaken :=
  congrArg (fun row => (row.value.apply point).val.2) (solution.readsBoundary i present hit)

omit [DecidablePred fixed] in
theorem line_natural {i j : shape.Node} (edge : shape.Edge i j) (p : shape.rank i < rank) (q : shape.rank j < rank)
    {d : Nat} (point : (B.carrier (shape.sort i)).At d) :
    (C.arrow (shape.arrow edge)).apply ((line f shape insert first next sameProfile fixed sameBoundary solution i p).line point) =
      (line f shape insert first next sameProfile fixed sameBoundary solution j q).line
        ((B.arrow (shape.arrow edge)).apply point) :=
  congrArg (fun map => (map.apply point).val.2) (solution.natural edge p q)

end Fill

end
end NatCubical.Glue.Sections.SignatureNativeReedyStationaryLifting
