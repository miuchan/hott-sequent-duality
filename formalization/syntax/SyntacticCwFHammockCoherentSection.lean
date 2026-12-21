import SyntacticCwFHammockDiagramMapping
import SyntacticCwFHammockDerivedEntranceComponents
import CubicalSignatureSimplicialDiagramPoints
import CubicalSignatureSimplicialDiagramCompletion
import CubicalSignatureSimplicialDiagramPathNames
import CubicalSignatureSimplicialWeightZeroSkeleton

namespace SyntacticCwF.Hammock.CoherentSection

open NatCubical.Glue.Sections
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Transformation Inverse)
open GuardedCarrierReflection
open GuardedCarrierReflection.LocalizedEquivalence (compose reverse)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialDiagramMapping
  (Diagram mapping pre post namePoint namePoint_pre namePoint_post namePoint_atPoint atPoint_namePoint
    atPoint atHomotopy transformation_ext)
open SignatureSimplicialDiagramCompletion renaming completed → Q, unit → eta, map → completeMap
open SignatureSimplicialDiagramCompletion (kan completeInverse)
open SignatureSimplicialFunctorialHornCompletion (completeStrict completeStrict_reads)
open SignatureSimplicialKanHomotopyCategory renaming unit → completionUnit
open SignatureSimplicialKanHomotopyCategory (KanComplex)
open SignatureSimplicialFibrantReduction (nativeRealization)
open SignatureSimplicialHomotopyCategory (Zigzag)
open SignatureSimplicialNamedHomotopyFibre (targetInverse)
open SignatureSimplicialDiagramPathNames (nameFactor nameFactor_right readFactor)
open SignatureSimplicialFiltrationLifting (Lifts)
open SignatureRoofLocalizedRepresentable (roofs graph graphReflectsHomotopy)
open SignatureSimplicialRepresentableBar renaming representable → homDiagram
open DerivedRoofEntrance (Entrance hammockDiagram)
open Components (classOf mapClasses PointTypes simplicialComponents)

universe u v
noncomputable section

private abbrev R := nativeRealization.functor
private abbrev K := SignatureSimplicialKanHomotopyCategory.category

private def inverseFromSquares {D : SortCategory.{u,v}} {H H₁ H₂ A A₁ A₂ : D.Obj}
    {a : D.Hom A H₁} {b : D.Hom H A₁} {qa : D.Hom A₁ H₂} {qb : D.Hom H₁ A₂}
    {i : D.Hom H H₁} {j : D.Hom A A₁} {k : D.Hom H₁ H₂} {l : D.Hom A₁ A₂}
    (ii : Inverse i) (ij : Inverse j) (ik : Inverse k) (il : Inverse l)
    (right : D.thenDo b qa = D.thenDo i k) (left : D.thenDo a qb = D.thenDo j l)
    (naturality : D.thenDo a k = D.thenDo j qa) : Inverse a := by
  let projector := D.thenDo ii.inv b
  have reads : D.thenDo projector qa = k :=
    (D.assoc _ _ _).trans ((congrArg (D.thenDo ii.inv) right).trans
      ((D.assoc _ _ _).symm.trans ((congrArg (fun f => D.thenDo f k) ii.inv_forward).trans (D.id_then _))))
  let inverse := D.thenDo projector ij.inv
  have rightRead : D.thenDo inverse a = D.id _ := by
    apply Inverse.cancel_right ik
    calc
      D.thenDo (D.thenDo inverse a) k = D.thenDo inverse (D.thenDo a k) := D.assoc _ _ _
      _ = D.thenDo inverse (D.thenDo j qa) := congrArg (D.thenDo inverse) naturality
      _ = D.thenDo projector (D.thenDo (D.thenDo ij.inv j) qa) :=
        (D.assoc _ _ _).trans (congrArg (D.thenDo projector) (D.assoc _ _ _).symm)
      _ = D.thenDo projector qa :=
        congrArg (D.thenDo projector) ((congrArg (fun f => D.thenDo f qa) ij.inv_forward).trans (D.id_then _))
      _ = D.thenDo (D.id _) k := reads.trans (D.id_then _).symm
  let combined : Inverse (D.thenDo a qb) := left.symm ▸ composeInverse ij il
  let before := D.thenDo qb combined.inv
  have retract : D.thenDo a before = D.id _ := (D.assoc _ _ _).symm.trans combined.forward_inv
  have same : before = inverse :=
    (D.id_then before).symm.trans ((congrArg (fun f => D.thenDo f before) rightRead.symm).trans
      ((D.assoc _ _ _).trans ((congrArg (D.thenDo inverse) retract).trans (D.then_id inverse))))
  exact ⟨inverse, (congrArg (D.thenDo a) same).symm.trans retract, rightRead⟩

private theorem realizePoints {C : SortCategory.{u,u}} {F G : Diagram.{u,u} C}
    {p q : Simplicial.Map Simplicial.Point (mapping F G)} (z : Zigzag p q) (Y : C.Obj) :
    R.map ((atPoint p).component Y) = R.map ((atPoint q).component Y) := by
  induction z with
  | refl _ => rfl
  | forward h => exact nativeRealization.homotopy (atHomotopy h Y)
  | backward h => exact (nativeRealization.homotopy (atHomotopy h Y)).symm
  | trans _ _ p q => exact p.trans q

private theorem realizeNamed {C : SortCategory.{u,u}} {F G : Diagram.{u,u} C}
    {a b : Transformation F G} (z : Zigzag (namePoint a) (namePoint b)) (Y : C.Obj) :
    R.map (a.component Y) = R.map (b.component Y) := by
  simpa only [atPoint_namePoint] using realizePoints z Y

private def twiceUnit {C : SortCategory.{u,u}} (F : Diagram.{u,u} C) : Transformation F (Q (Q F)) :=
  compose (eta F) (eta (Q F))

private theorem prePoint {C : SortCategory.{u,u}} {F G H : Diagram.{u,u} C}
    {p q : Transformation G H} (z : Zigzag (namePoint p) (namePoint q)) (a : Transformation F G) :
    Zigzag (namePoint (compose a p)) (namePoint (compose a q)) := by
  simpa only [namePoint_pre] using z.postcompose (pre a)

private theorem postPointZigzag {C : SortCategory.{u,u}} {F G H : Diagram.{u,u} C}
    {p q : Transformation F G} (z : Zigzag (namePoint p) (namePoint q)) (a : Transformation G H) :
    Zigzag (namePoint (compose p a)) (namePoint (compose q a)) := by
  simpa only [namePoint_post] using z.postcompose (post a)

/-- At a strict representable, reflection of point homotopies only
    requires injectivity on components of the coefficient at its source. -/
private theorem reflectYoneda {C : SortCategory.{u,u}} (X : C.Obj)
    {F : Diagram.{u,u} C} {p q : Simplicial.Map Simplicial.Point (mapping (homDiagram X) F)}
    (z : Zigzag (p.thenMap (SignatureSimplicialDiagramYoneda.read X F))
      (q.thenMap (SignatureSimplicialDiagramYoneda.read X F))) : Zigzag p q := by
  let read := SignatureSimplicialDiagramYoneda.read X F
  let chart := SignatureSimplicialDiagramYoneda.chart X F
  have recalled := z.postcompose chart.inv
  change Zigzag (p.thenMap (read.thenMap chart.inv)) (q.thenMap (read.thenMap chart.inv)) at recalled
  have restores : read.thenMap chart.inv = Simplicial.Map.identity _ := chart.forward_inv
  rw [restores] at recalled
  exact recalled

private theorem reflectRepresented {C : SortCategory.{u,u}} (X : C.Obj)
    {F G : Diagram.{u,u} C} (move : Transformation F G)
    (inj : Function.Injective (mapClasses (move.component X)))
    {p q : Simplicial.Map Simplicial.Point (mapping (homDiagram X) F)}
    (z : Zigzag (p.thenMap (post move)) (q.thenMap (post move))) : Zigzag p q := by
  let readF := SignatureSimplicialDiagramYoneda.read X F
  let readG := SignatureSimplicialDiagramYoneda.read X G
  have seen := Components.of_zigzag (z.postcompose readG)
  have agree : classOf ((p.thenMap readF).apply PUnit.unit) =
      classOf ((q.thenMap readF).apply PUnit.unit) := inj seen
  exact reflectYoneda X (Components.zigzag_of_components agree)

variable {C : SortCategory.{u,u}} (M : Marking C) (X : C.Obj)

private abbrev H := hammockDiagram M X
private abbrev A := roofs M X
private abbrev p := RepresentableWeight.forwardGraph M X
private abbrev q := graph M X

variable (d : Entrance M X)

private abbrev e : Transformation (A M X) (Q (H M X)) := d.maps M X

/-- The chosen coherent entrance agrees with the original forward
    graph as a point of the strict natural mapping space. -/
theorem namedGraph :
    Zigzag (namePoint (compose (q M X) (e M X d))) (namePoint (compose (p M X) (eta (H M X)))) := by
  have onRoof : namePoint (compose (q M X) (e M X d)) = d.point.thenMap (pre (q M X)) :=
    (namePoint_pre (q M X) (e M X d)).symm.trans
      (congrArg (fun t => t.thenMap (pre (q M X))) (namePoint_atPoint d.point))
  have onHammock : compose (p M X) (eta (H M X)) = DerivedRoofEntrance.graphTarget M X :=
    transformation_ext fun _ => rfl
  rw [onRoof, onHammock]
  exact d.agrees

/-- The one distinguished section test for the coherent entrance. Its
    reverse is a strict natural map on the whole original hammock, and
    its comparison is one point zigzag in the strict mapping object. -/
structure Section where
  reverse : Transformation (H M X) (Q (A M X))
  right : Zigzag (namePoint (compose reverse (completeMap (e M X d)))) (namePoint (twiceUnit (H M X)))

/-- The strict mapping-path factor of the completed coherent entrance. -/
abbrev testDiagram := SignatureSimplicialDiagramPathFactor.factor (completeMap (e M X d))

/-- The twofold completion unit, kept on the original full hammock. -/
abbrev testTarget := twiceUnit (H M X)

/-- The pointwise Kan projection of the named mapping-path diagram. -/
abbrev testProjection := SignatureSimplicialDiagramPathFactor.right (completeMap (e M X d))

private def representedKan {C : SortCategory.{u,u}} (x : C.Obj) (F : Diagram.{u,u} C)
    (fib : SignatureSimplicialHorn.Kan (Simplicial.point (F.obj x))) :
    SignatureSimplicialHorn.Kan (Simplicial.point (mapping (homDiagram x) F)) := fun horn =>
  let chart := SignatureSimplicialDiagramYoneda.chart x F
  Lifts.acrossIso (fib horn) (SignatureSimplicialDiagramYoneda.read x F) chart.inv
    (Simplicial.Map.identity _) (Simplicial.Map.identity _) chart.forward_inv rfl rfl rfl

private theorem originalGraphMotion :
    Nonempty (Simplicial.Homotopy
      (namePoint (compose (compose (q M X) (eta (A M X))) (completeMap (e M X d))))
      (namePoint (compose (p M X) (testTarget M X)))) := by
  have relation := postPointZigzag (namedGraph M X d) (eta (Q (H M X)))
  have naturality := congrArg (compose (q M X)) (SignatureSimplicialDiagramCompletion.natural (e M X d))
  let target : KanComplex.{u} :=
    ⟨_, ⟨representedKan X (Q (Q (H M X))) (kan (Q (H M X)) X)⟩⟩
  exact SignatureSimplicialKanFibrationInversion.zigzagHasHomotopy (K := target) (naturality.symm ▸ relation)

/-- The top of the strict lift already exists on the literal forward
    graph. It contains the original roof graph and an actual natural
    interval to the named twice-completed forward graph. -/
def graphMotion :
    Simplicial.Homotopy
      (namePoint (compose (compose (q M X) (eta (A M X))) (completeMap (e M X d))))
      (namePoint (compose (p M X) (testTarget M X))) :=
  Classical.choice (originalGraphMotion M X d)

def graphLift : Transformation (homDiagram X) (testDiagram M X d) :=
  nameFactor (completeMap (e M X d)) (graphMotion M X d)

theorem graphLift_upper : compose (graphLift M X d) (testProjection M X d) =
    compose (p M X) (testTarget M X) :=
  nameFactor_right _ (graphMotion M X d)

/-- The strict lift uses a pointwise Kan projection, independently
    of the existence of any entrance inverse. -/
def testFibration (Y : C.Obj) : SignatureSimplicialHorn.Kan ((testProjection M X d).component Y) :=
  SignatureSimplicialDiagramPathFactor.targetKan _ (kan (A M X) Y) (kan (Q (H M X)) Y)

/-- Extending the particular strict graph lift over the actual full
    original hammock suffices for the one-sided section test. -/
structure GraphExtension where
  lift : Transformation (H M X) (testDiagram M X d)
  readsGraph : compose (p M X) lift = graphLift M X d
  readsTarget : compose lift (testProjection M X d) = testTarget M X

def GraphExtension.toSection (s : GraphExtension M X d) : Section M X d := by
  refine ⟨compose s.lift (SignatureSimplicialDiagramPathFactor.left (completeMap (e M X d))), .forward ?_⟩
  change Simplicial.Homotopy _ (namePoint (testTarget M X))
  rw [← s.readsTarget]
  exact readFactor (completeMap (e M X d)) s.lift

variable (locality : ∀ {Y Z} (f : C.Hom Y Z), M.weak f → Inverse (R.map ((A M X).map f)))
include locality

def completedComponentsInverse (Y : C.Obj) :
    Inverse (E := PointTypes) (mapClasses ((completeMap (e M X d)).component Y)) := by
  let a := (e M X d).component Y
  let D := simplicialComponents
  have square := (D.map_comp a _).symm.trans
    ((congrArg D.map (completeStrict_reads a).symm).trans (D.map_comp _ _))
  exact InvertibleSquare.bottom square (Components.classesInverse _ targetInverse)
    (Components.classesInverse _ targetInverse) (DerivedEntranceComponents.entranceInverse M X d locality Y)

private theorem injectiveCompletedEntrance : Function.Injective (mapClasses ((completeMap (e M X d)).component X)) := by
  let inv := completedComponentsInverse M X d locality X
  intro a b equal
  exact (congrFun inv.forward_inv a).symm.trans ((congrArg inv.inv equal).trans (congrFun inv.forward_inv b))

variable (s : Section M X d)

private theorem sectionGraph :
    Zigzag (namePoint (compose (p M X) s.reverse)) (namePoint (compose (q M X) (eta (A M X)))) := by
  apply reflectRepresented X (completeMap (e M X d)) (injectiveCompletedEntrance M X d locality)
  rw [namePoint_post, namePoint_post]
  have first := prePoint s.right (p M X)
  have last := postPointZigzag (namedGraph M X d) (eta (Q (H M X)))
  have naturality := SignatureSimplicialDiagramCompletion.natural (e M X d)
  have target : compose (compose (q M X) (eta (A M X))) (completeMap (e M X d)) =
      compose (compose (q M X) (e M X d)) (eta (Q (H M X))) := by
    exact congrArg (compose (q M X)) naturality
  exact target.symm ▸ first.trans last.symm

/-- The right comparison forces the reverse to preserve the roof
    graph on components. The local representable property of the roof
    diagram then supplies a single coherent left comparison. -/
theorem leftComparison :
    Nonempty (Simplicial.Homotopy
      (namePoint (compose (e M X d) (completeMap s.reverse))) (namePoint (twiceUnit (A M X)))) := by
  apply graphReflectsHomotopy M X (Q (Q (A M X))) (kan (Q (A M X)))
    (fun f marked => completeInverse _ (completeInverse _ (locality f marked)))
  rw [namePoint_pre, namePoint_pre]
  have first := postPointZigzag (namedGraph M X d) (completeMap s.reverse)
  have next := postPointZigzag (sectionGraph M X d locality s) (eta (Q (A M X)))
  have same : compose (compose (p M X) (eta (H M X))) (completeMap s.reverse) =
      compose (compose (p M X) s.reverse) (eta (Q (A M X))) :=
    congrArg (compose (p M X)) (SignatureSimplicialDiagramCompletion.natural s.reverse)
  exact first.trans (same.symm ▸ next)

/-- The actual coherent entrance is inverted at every target from a
    single right section in the diagram mapping object. The source
    component calculation and local roof representability force its
    left inverse without requiring a second section test. -/
def inverseOfSection (Y : C.Obj) : Inverse (R.map ((e M X d).component Y)) := by
  let a := R.map ((e M X d).component Y)
  let b := R.map (s.reverse.component Y)
  let qa := R.map ((completeMap (e M X d)).component Y)
  let qb := R.map ((completeMap s.reverse).component Y)
  let i := R.map ((eta (H M X)).component Y)
  let j := R.map ((eta (A M X)).component Y)
  let k := R.map ((eta (Q (H M X))).component Y)
  let l := R.map ((eta (Q (A M X))).component Y)
  let ii : Inverse i := targetInverse
  let ij : Inverse j := targetInverse
  let ik : Inverse k := targetInverse
  let il : Inverse l := targetInverse
  have right : K.thenDo b qa = K.thenDo i k :=
    (R.map_comp _ _).symm.trans ((realizeNamed s.right Y).trans (R.map_comp _ _))
  have left : K.thenDo a qb = K.thenDo j l :=
    (R.map_comp _ _).symm.trans
      ((realizeNamed (.forward (Classical.choice (leftComparison M X d locality s))) Y).trans (R.map_comp _ _))
  have naturality : K.thenDo a k = K.thenDo j qa :=
    (R.map_comp _ _).symm.trans
      ((congrArg R.map (completeStrict_reads ((e M X d).component Y)).symm).trans (R.map_comp _ _))
  exact inverseFromSquares ii ij ik il right left naturality

omit locality in
/-- If the entrance is an objectwise realized equivalence, the
    original hammock mapping diagram supplies a point over the
    distinguished identity component. -/
def sectionOfInverses (inverted : ∀ Y, Inverse (R.map ((e M X d).component Y))) : Section M X d := by
  let move := completeMap (e M X d)
  let push := post (F := H M X) move
  have equivalence : Inverse (R.map push) :=
    DiagramMapping.postInverse M X move (kan (A M X)) (kan (Q (H M X)))
      (fun Y => completeInverse _ (inverted Y))
  let existsPoint := Components.point_preimage push equivalence (namePoint (twiceUnit (H M X)))
  let chosen := Classical.choose existsPoint
  refine ⟨atPoint chosen, ?_⟩
  rw [← namePoint_post, namePoint_atPoint]
  exact Classical.choose_spec existsPoint

omit locality in
/-- Inverting all original targets produces an exact lift of the
    prescribed graph into the mapping-path diagram. The weighted
    construction keeps this graph on every parameter simplex. -/
def graphExtensionOfInverses (inverted : ∀ Y, Inverse (R.map ((e M X d).component Y))) :
    GraphExtension M X d :=
  let move := completeMap (e M X d)
  let trivial := SignatureSimplicialDiagramPathFactor.right_trivial move (kan (A M X)) (kan (Q (H M X)))
    (fun Y => completeInverse _ (inverted Y))
  let lift := DiagramMapping.liftFromForwardGraph M X (testProjection M X d) trivial
    (graphLift M X d) (testTarget M X) (graphLift_upper M X d)
  ⟨lift.val, lift.property.1, lift.property.2⟩

omit s in
/-- Under original roof locality, one named coherent section per
    source is necessary and sufficient for the full original
    hammock entrance equivalence at every target. -/
theorem sections_iff_inverses :
    Nonempty (Section M X d) ↔ ∀ Y, Nonempty (Inverse (R.map ((e M X d).component Y))) :=
  ⟨fun h Y => ⟨inverseOfSection M X d locality (Classical.choice h) Y⟩,
    fun h => ⟨sectionOfInverses M X d (fun Y => Classical.choice (h Y))⟩⟩

omit s in
/-- The specific strict graph-extension problem is equivalent to
    realized inversion of the coherent entrance on all targets. -/
theorem graphExtensions_iff_inverses :
    Nonempty (GraphExtension M X d) ↔ ∀ Y, Nonempty (Inverse (R.map ((e M X d).component Y))) :=
  ⟨fun h Y => ⟨inverseOfSection M X d locality (GraphExtension.toSection M X d (Classical.choice h)) Y⟩,
    fun h => ⟨graphExtensionOfInverses M X d (fun Y => Classical.choice (h Y))⟩⟩

omit locality s in
def liftRepresentableOfComponents {F G : Diagram.{u,u} C} (Y : C.Obj) (move : Transformation F G)
    (targetKan : SignatureSimplicialHorn.Kan (Simplicial.point (G.obj Y)))
    (surj : Function.Surjective (mapClasses (move.component Y))) (b : Transformation (homDiagram Y) G) :
    { a : Transformation (homDiagram Y) (SignatureSimplicialDiagramPathFactor.factor move) //
      compose a (SignatureSimplicialDiagramPathFactor.right move) = b } := by
  let read := SignatureSimplicialDiagramYoneda.read Y G
  let chart := SignatureSimplicialDiagramYoneda.chart Y F
  let ex := Components.point_preimage_of_surjective (move.component Y) surj ((namePoint b).thenMap read)
  let point := Classical.choose ex
  let source := point.thenMap chart.inv
  have restores : chart.inv.thenMap (SignatureSimplicialDiagramYoneda.read Y F) = Simplicial.Map.identity _ :=
    chart.inv_forward
  have reads : (source.thenMap (post move)).thenMap read = point.thenMap (move.component Y) := by
    have square : (post (F := homDiagram Y) move).thenMap read =
        (SignatureSimplicialDiagramYoneda.read Y F).thenMap (move.component Y) :=
      Simplicial.Map.ext fun _ => rfl
    exact (congrArg source.thenMap square).trans
      (congrArg (fun m => (point.thenMap m).thenMap (move.component Y)) restores)
  have comparison := reflectYoneda Y (reads.symm ▸ Classical.choose_spec ex)
  have named : Zigzag (namePoint (compose (atPoint source) move)) (namePoint b) := by
    rw [← namePoint_post, namePoint_atPoint]
    exact comparison
  let target : KanComplex.{u} := ⟨_, ⟨representedKan Y G targetKan⟩⟩
  let path := Classical.choice (SignatureSimplicialKanFibrationInversion.zigzagHasHomotopy (K := target) named)
  exact ⟨nameFactor move path, nameFactor_right move path⟩

private abbrev actualWeight := RepresentableWeight.weight M X
private abbrev emptyVertex := RepresentableWeight.emptyGenerator M X 0

/-- The zero skeleton of the actual represented hammock diagram
    includes into the original reduced hammock via its strict chart. -/
abbrev zeroStage := SignatureSimplicialWeightSkeleta.stage (actualWeight M X) 1

omit locality s in
def zeroIntoHammock : Transformation (zeroStage M X) (H M X) :=
  compose (SignatureSimplicialWeightSkeleta.intoWeight (actualWeight M X) 1)
    (reverse (RepresentableWeight.comparison M X) (RepresentableWeight.chartInverse M X))

omit locality s in
private theorem originalZeroGraph :
    compose (SignatureSimplicialWeightZeroSkeleton.name (actualWeight M X) (emptyVertex M X))
      (zeroIntoHammock M X) = p M X := by
  let W := actualWeight M X
  let v := emptyVertex M X
  let fromWeight := reverse (RepresentableWeight.comparison M X) (RepresentableWeight.chartInverse M X)
  have chart : compose (SignatureSimplicialWeightZeroSkeleton.name W v) (zeroIntoHammock M X) =
      compose (SignatureSimplicialWeightVertex.summand W v) fromWeight :=
    congrArg (fun m => compose m fromWeight) (SignatureSimplicialWeightZeroSkeleton.name_reads W v)
  exact chart.trans
    ((congrArg (fun m => compose m fromWeight) (RepresentableWeight.graphReads M X)).symm.trans
      (transformation_ext fun Y => congrArg ((p M X).component Y).thenMap (RepresentableWeight.chartInverse M X Y).forward_inv))

/-- The strict extension already exists over every degree-zero
    generating cell and all of its degeneracies, with the original
    prescribed graph included. -/
structure ZeroExtension where
  lift : Transformation (zeroStage M X) (testDiagram M X d)
  readsGraph : compose (SignatureSimplicialWeightZeroSkeleton.name (actualWeight M X) (emptyVertex M X)) lift =
    graphLift M X d
  readsTarget : compose lift (testProjection M X d) = compose (zeroIntoHammock M X) (testTarget M X)

omit s in
def zeroExtension : ZeroExtension M X d := by
  classical
  let W := actualWeight M X
  let v : W.shapes.grade 0 := emptyVertex M X
  let move := completeMap (e M X d)
  let under := compose (zeroIntoHammock M X) (testTarget M X)
  let family (g : W.shapes.grade 0) : { lift : Transformation (homDiagram (SignatureSimplicialWeightSkeleta.lastSource W g))
      (testDiagram M X d) // compose lift (testProjection M X d) = compose (SignatureSimplicialWeightZeroSkeleton.name W g) under } :=
    if same : g = v then by
      subst g
      exact ⟨graphLift M X d, (graphLift_upper M X d).trans
        (congrArg (fun m => compose m (testTarget M X)) (originalZeroGraph M X).symm)⟩
    else
      let Y := SignatureSimplicialWeightSkeleta.lastSource W g
      let inv := completedComponentsInverse M X d locality Y
      liftRepresentableOfComponents Y move (kan (Q (H M X)) Y)
        (fun x => ⟨inv.inv x, congrFun inv.inv_forward x⟩) (compose (SignatureSimplicialWeightZeroSkeleton.name W g) under)
  let chosen := SignatureSimplicialWeightZeroSkeleton.assemble W (fun g => (family g).val)
  refine ⟨chosen, (SignatureSimplicialWeightZeroSkeleton.assemble_reads W _ v).trans ?_, ?_⟩
  · dsimp only [family]
    rw [dite_eq_left (rfl : v = v)]
  · apply SignatureSimplicialWeightZeroSkeleton.ext W
    intro g
    exact (congrArg (fun m => compose m (testProjection M X d))
      (SignatureSimplicialWeightZeroSkeleton.assemble_reads W _ g)).trans (family g).property

end
end SyntacticCwF.Hammock.CoherentSection
