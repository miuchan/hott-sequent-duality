import SyntacticCwFHammockCoherentSection
import SyntacticCwFHammockBackwardForwardWords
import CubicalSignatureMarkedOnlyNerves
import CubicalSignatureSimplicialEdgeBoundary

namespace SyntacticCwF.Hammock.MarkedRoofDiagram

open NatCubical.Glue.Sections
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation Inverse)
open RoofNerves
open GuardedCarrierReflection.LocalizedEquivalence (compose)
open SignatureCocycleNerveInitiality (constant)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialDiagramMapping (Diagram transformation_ext pre namePoint namePoint_pre)
open SignatureSimplicialRepresentableBar renaming representable → homDiagram
open SignatureSimplicialRepresentableBar (Simplex diagram)
open SignatureSimplicialConstantWeightedLimit (Terminal)
open SignatureRoofWeightedGraphEvaluation (summand)
open SignatureSimplicialFibrantReduction (nativeRealization)
open SignatureSimplicialDiagramCompletion renaming completed → Q, unit → eta, map → completeMap
open SignatureSimplicialDiagramCompletion (kan completeInverse)
open SignatureSimplicialDiagramPathNames (nameFactor nameFactor_right nameFactor_pre)
open SignatureSimplicialMonoProduct (image imageName imageRead imageName_read imageRead_name)
open SignatureSimplicialBoundaryProduct (Subobject)
open SignatureSimplicialWeightSkeleta (restrictTo intoSubobject)
open RepresentableDegrees (nameLast readLast_names)

universe u
noncomputable section

variable {C : SortCategory.{u,u}} (M : Marking C) (X : C.Obj)

private abbrev covered := SignatureMarkedRoofOverComma.category M.weak X

private def refinements : Marking (covered M X) where
  weak f := M.weak f.val
  identity _ := M.identity _
  compose := M.compose

abbrev index := SignatureMarkedOnlyNerves.category (refinements M X)

private def unmark : Functor (index M X) (covered M X) :=
  ⟨id, Subtype.val, fun _ => rfl, fun _ _ => rfl⟩

abbrev domains := (unmark M X).comp (SignatureMarkedRoofOverComma.forget M.weak X)

/-- The denominator category with original marked triangle refinements
    is terminal at the actual identity denominator. -/
def identityDenominator : Terminal (index M X) where
  obj := ⟨X, C.id X, M.identity X⟩
  arrow Q := ⟨⟨Q.name, C.then_id _⟩, Q.marked⟩
  unique f := Subtype.ext (Subtype.ext ((C.then_id f.val.val).symm.trans f.val.property))

/-- Strict roofs with original marked vertical refinements, written
    as the last-vertex bar of their marked denominator category. -/
abbrev markedRoofs := diagram (domains M X)

abbrev graph := summand (identityDenominator M X) (domains M X)

private def forgetBar : Transformation (markedRoofs M X)
    (diagram (SignatureMarkedRoofOverComma.forget M.weak X)) where
  component _ := ⟨fun q => ⟨q.1.comp (unmark M X), q.2⟩, fun _ _ => rfl⟩
  natural _ := rfl

/-- Forget only that the strict refinements are originally marked. -/
def toRoofs : Transformation (markedRoofs M X) (SignatureRoofLocalizedRepresentable.roofs M X) :=
  compose (forgetBar M X) (SignatureRoofLocalizedRepresentable.asRoof M X)

theorem toRoofs_graph : compose (graph M X) (toRoofs M X) = SignatureRoofLocalizedRepresentable.graph M X := by
  apply transformation_ext
  intro Y
  let route := SignatureRoofLocalizedRepresentable.atTarget M X Y
  let chart := SignatureRoofLocalizedRepresentable.atTargetInverse M X Y
  apply Inverse.cancel_right chart
  apply Simplicial.Map.ext
  intro n f
  have readBack := congrArg (fun t => t.apply (n := n) (((forgetBar M X).component Y).apply
    (((graph M X).component Y).apply f))) chart.inv_forward
  exact readBack.trans (SignatureRoofRepresentableReplacement.graph_reads M X (target := Y) f).symm

private def apex {n : Nat} (chain : Nerve.Simplex (index M X) n) : Column M n :=
  ⟨chain.comp (domains M X), fun step => (chain.map step).property⟩

private def leftLeg {n : Nat} (chain : Nerve.Simplex (index M X) n) :
    Column.Hom (apex M X chain) (Column.constant M n X) :=
  ⟨fun i => (chain.obj i).name, fun {i _} step =>
    (chain.map step).val.property.trans (C.then_id (chain.obj i).name).symm⟩

private def backwardLeg {n : Nat} (chain : Nerve.Simplex (index M X) n) :
    Edge (Column.marking M n) .backward (Column.constant M n X) (apex M X chain) :=
  ⟨leftLeg M X chain, fun i => (chain.obj i).marked⟩

/-- The unreduced native two-column shape of a marked roof. -/
def chartRoof {Y : C.Obj} {n : Nat} (s : Simplex (domains M X) Y n) :
    BackwardForwardWords.Roof (Column.marking M n) (Column.constant M n X) (Column.constant M n Y) :=
  ⟨apex M X s.1, backwardLeg M X s.1, nameLast M s.2⟩

private abbrev word {Y : C.Obj} {n : Nat} (s : Simplex (domains M X) Y n) :=
  BackwardForwardWords.word (Column.marking M n) (chartRoof M X s)

private def readChartRoof {Y : C.Obj} {n : Nat}
    (r : BackwardForwardWords.Roof (Column.marking M n) (Column.constant M n X) (Column.constant M n Y)) :
    Simplex (domains M X) Y n := by
  let chain : Nerve.Simplex (index M X) n :=
    { obj i := ⟨r.apex.diagram.obj i, r.back.val.component i, r.back.property i⟩
      map {i _} step := ⟨⟨r.apex.diagram.map step,
        (r.back.val.natural step).trans (C.then_id (r.back.val.component i))⟩, r.apex.marked step⟩
      map_id i := Subtype.ext (Subtype.ext (r.apex.diagram.map_id i))
      map_comp a b := Subtype.ext (Subtype.ext (r.apex.diagram.map_comp a b)) }
  exact ⟨chain, r.forward.component (Fin.last n)⟩

private theorem readChartRoof_reads {Y : C.Obj} {n : Nat} (s : Simplex (domains M X) Y n) :
    readChartRoof M X (chartRoof M X s) = s :=
  Sigma.ext rfl (heq_of_eq (RepresentableDegrees.nameLast_reads M (A := apex M X s.1) s.2))

theorem chartRoof_injective (Y : C.Obj) (n : Nat) :
    Function.Injective (chartRoof M X (Y := Y) (n := n)) := fun {s t} same =>
  (readChartRoof_reads M X s).symm.trans ((congrArg (readChartRoof M X) same).trans (readChartRoof_reads M X t))

theorem chartRoof_graph {Y : C.Obj} (n : Nat) (f : C.Hom X Y) :
    chartRoof M X (((graph M X).component Y).apply (n := n) f) =
      ⟨Column.constant M n X, Edge.identity (Column.marking M n) .backward (Column.constant M n X),
        Column.constantHom M n f⟩ := by
  let head := Edge.identity (Column.marking M n) .backward (Column.constant M n X)
  let wrap (r : Column.Hom (Column.constant M n X) (Column.constant M n Y)) :
      BackwardForwardWords.Roof (Column.marking M n) (Column.constant M n X) (Column.constant M n Y) :=
    ⟨Column.constant M n X, head, r⟩
  have tail : nameLast M (A := Column.constant M n X) (n := n) f = Column.constantHom M n f :=
    Column.hom_ext fun _ => C.id_then f
  exact congrArg wrap tail

private theorem graphOfUnitBack {Y : C.Obj} {n : Nat}
    (r : BackwardForwardWords.Roof (Column.marking M n) (Column.constant M n X) (Column.constant M n Y))
    (unit : r.back.IsUnit) :
    ∃ f : C.Hom X Y, r = ⟨Column.constant M n X,
      Edge.identity (Column.marking M n) .backward (Column.constant M n X), Column.constantHom M n f⟩ := by
  obtain ⟨middle, cover, exit⟩ := r
  obtain ⟨eq, reads⟩ := unit
  change Column.constant M n X = middle at eq
  subst middle
  have same : cover = _ := eq_of_heq reads
  subst cover
  let f := exit.component (Fin.last n)
  let wrap (next : Column.Hom (Column.constant M n X) (Column.constant M n Y)) :
      BackwardForwardWords.Roof (Column.marking M n) (Column.constant M n X) (Column.constant M n Y) :=
    ⟨Column.constant M n X, Edge.identity (Column.marking M n) .backward (Column.constant M n X), next⟩
  have tail : nameLast M (A := Column.constant M n X) (n := n) f = Column.constantHom M n f :=
    Column.hom_ext fun _ => C.id_then f
  exact ⟨f, congrArg wrap ((readLast_names M exit).symm.trans tail)⟩

theorem isGraphOfUnitBack {Y : C.Obj} {n : Nat} (s : Simplex (domains M X) Y n)
    (unit : (chartRoof M X s).back.IsUnit) :
    ∃ f : C.Hom X Y, s = ((graph M X).component Y).apply (n := n) f := by
  obtain ⟨f, eq⟩ := graphOfUnitBack M X (chartRoof M X s) unit
  exact ⟨f, chartRoof_injective M X Y n (eq.trans (chartRoof_graph M X n f).symm)⟩

private theorem word_restrict {Y : C.Obj} {m n : Nat} (a : Nerve.OrdinalMap m n) (s : Simplex (domains M X) Y n) :
    (word M X s).map (Column.marking M m) (Column.restrictFunctor M a) (fun _ h => Column.restrict_marked a h) =
      word M X (SignatureSimplicialRepresentableBar.restrict (domains M X) a s) := by
  let leg := (Column.restrictFunctor M a).map (nameLast M (A := apex M X s.1) s.2)
  have same : leg = nameLast M (SignatureSimplicialRepresentableBar.restrict (domains M X) a s).2 :=
    (readLast_names M leg).symm
  exact congrArg (fun r => Word.cons .backward (backwardLeg M X (Nerve.restrict s.1 a)) (.cons .forward r (.nil _))) same

private def render (Y : C.Obj) : Simplicial.Map ((markedRoofs M X).obj Y) (mappingSpace M X Y) :=
  ⟨fun s => Word.reduce (word M X s), fun a s =>
    ((restrict_word M a (word M X s)).trans (congrArg Word.reduce (word_restrict M X a s))).symm⟩

private theorem render_post {Y Z : C.Obj} (f : C.Hom Y Z) :
    ((markedRoofs M X).map f).thenMap (render M X Z) =
      (render M X Y).thenMap (postPoint M X (forward M f)) := by
  apply Simplicial.Map.ext
  intro n s
  let head := backwardLeg M X s.1
  let right : Edge (Column.marking M n) .forward (apex M X s.1) (Column.constant M n Y) := nameLast M s.2
  let original := word M X s
  let next := forwardWord M n f
  have fused : Word.Step (original.append next)
      (.cons .backward head (.cons .forward (Column.thenDo right (Column.constantHom M n f)) (.nil _))) :=
    .inside head (.fuse right (Column.constantHom M n f) (.nil _))
  have combines : Column.thenDo right (Column.constantHom M n f) = nameLast M (C.thenDo s.2 f) :=
    Column.hom_ext fun _ => C.assoc _ _ _
  exact (congrArg (fun r => Word.reduce (.cons .backward head (.cons .forward r (.nil _)))) combines).symm.trans
    ((Word.reduce_eq_of_steps (.single fused)).symm.trans (Word.reduce_append original next).symm)

/-- Route the actual whole chains of marked refinements to the
    original reduced hammock by their two strict roof columns. -/
def toHammock : Transformation (markedRoofs M X) (DerivedRoofEntrance.hammockDiagram M X) :=
  ⟨render M X, render_post M X⟩

theorem toHammock_word {Y : C.Obj} {n : Nat} (s : Simplex (domains M X) Y n) :
    ((toHammock M X).component Y).apply s =
      Word.reduce (BackwardForwardWords.word (Column.marking M n) (chartRoof M X s)) := rfl

/-- Reducing these marked two-column ladders is injective, even where
    one or both identity columns have disappeared. -/
theorem toHammock_mono (Y : C.Obj) (n : Nat) :
    Function.Injective (((toHammock M X).component Y).apply (n := n)) := by
  intro s t same
  have agree : chartRoof M X s = chartRoof M X t :=
    BackwardForwardWords.reduce_injective (Column.marking M n) same
  exact (readChartRoof_reads M X s).symm.trans ((congrArg (readChartRoof M X) agree).trans (readChartRoof_reads M X t))

theorem toHammock_graph : compose (graph M X) (toHammock M X) =
    RepresentableWeight.forwardGraph M X := by
  apply transformation_ext
  intro Y
  apply Simplicial.Map.ext
  intro n f
  let c := (Simplicial.vertex (identityDenominator M X).obj).apply (n := n) PUnit.unit
  have head : backwardLeg M X c =
      Edge.identity (Column.marking M n) .backward (Column.constant M n X) := rfl
  have right : nameLast M (A := apex M X c) f = Column.constantHom M n f :=
    Column.hom_ext fun _ => C.id_then f
  change Word.reduce (.cons .backward (backwardLeg M X c) (.cons .forward (nameLast M f) (.nil _))) =
    (forward M f).apply PUnit.unit
  rw [head, right]
  exact Word.reduce_eq_of_steps (.single (Word.Step.drop .backward (forwardWord M n f)))

variable (d : DerivedRoofEntrance.Entrance M X)

private abbrev forward := RepresentableWeight.forwardGraph M X
private abbrev roof := SignatureRoofLocalizedRepresentable.roofs M X
private abbrev originalGraph := SignatureRoofLocalizedRepresentable.graph M X
private abbrev hammock := DerivedRoofEntrance.hammockDiagram M X
private abbrev move := completeMap (d.maps M X)
private abbrev target := CoherentSection.testTarget M X

private abbrev lower := compose (toRoofs M X) (eta (roof M X))
private abbrev upper := compose (toHammock M X) (target M X)

private theorem readLower :
    compose (graph M X) (lower M X) = compose (originalGraph M X) (eta (roof M X)) :=
  congrArg (fun t => compose t (eta (roof M X))) (toRoofs_graph M X)

private theorem readUpper :
    compose (graph M X) (upper M X) = compose (forward M X) (target M X) :=
  congrArg (fun t => compose t (target M X)) (toHammock_graph M X)

private def shortMotion :
    { lift : Simplicial.Homotopy (namePoint (compose (lower M X) (move M X d))) (namePoint (upper M X)) //
      ∀ {n} (time : Nerve.OrdinalMap n 1),
        (pre (graph M X)).apply (lift.value PUnit.unit time) = (CoherentSection.graphMotion M X d).value PUnit.unit time } := by
  let H := Q (Q (hammock M X))
  let p := pre (G := H) (graph M X)
  have inverted : Inverse (nativeRealization.functor.map p) :=
    SignatureSimplicialBarLocality.summandInverse (identityDenominator M X) (domains M X) H
      (kan (Q (hammock M X))) (fun i => completeInverse _ (DerivedRoofEntrance.markedTarget M X i.name i.marked))
  have fib : SignatureSimplicialHorn.Kan p :=
    SignatureSimplicialBarLocality.summandKan (identityDenominator M X) (domains M X) H (kan (Q (hammock M X)))
  let trivial : SignatureSimplicialTrivialExtension.Trivial p :=
    SignatureSimplicialFibrationRecognition.trivialOfInverted p fib inverted
  have lowerRead : (namePoint (compose (lower M X) (move M X d))).thenMap p =
      namePoint (compose (compose (originalGraph M X) (eta (roof M X))) (move M X d)) :=
    (namePoint_pre (graph M X) (compose (lower M X) (move M X d))).trans
      (congrArg (fun t => namePoint (compose t (move M X d))) (readLower M X))
  have upperRead : (namePoint (upper M X)).thenMap p =
      namePoint (compose (forward M X) (target M X)) :=
    (namePoint_pre (graph M X) (upper M X)).trans (congrArg namePoint (readUpper M X))
  exact SignatureSimplicialEdgeBoundary.liftPointMotion p trivial (CoherentSection.graphMotion M X d) lowerRead upperRead

/-- The named strict graph lift extends over the full original
    backward-forward roof ladders with marked refinements. This
    comparison retains the actual original target rather than replacing
    its hammock by a saturated one. -/
def strictLift : Transformation (markedRoofs M X) (CoherentSection.testDiagram M X d) :=
  nameFactor (move M X d) (shortMotion M X d).val

theorem strictLift_graph :
    compose (graph M X) (strictLift M X d) = CoherentSection.graphLift M X d :=
  nameFactor_pre (graph M X) (move M X d) (shortMotion M X d).val (CoherentSection.graphMotion M X d)
    (readLower M X) (readUpper M X) (fun time => ((shortMotion M X d).property time).symm)

theorem strictLift_reads :
    compose (strictLift M X d) (CoherentSection.testProjection M X d) =
      compose (toHammock M X) (CoherentSection.testTarget M X) :=
  nameFactor_right (move M X d) (shortMotion M X d).val

/-- The actual subdiagram of reduced ladders coming from a single
    backward marked column followed by a forward column. -/
def shortHammocks : Diagram.{u,u} C where
  obj Y := (image ((toHammock M X).component Y)).domain
  map f := ⟨fun x => ⟨((hammock M X).map f).apply x.val, by
    obtain ⟨source, same⟩ := x.property
    exact ⟨((markedRoofs M X).map f).apply source,
      (congrArg (fun t => t.apply source) ((toHammock M X).natural f)).trans
        (congrArg ((hammock M X).map f).apply same)⟩⟩, fun a x =>
    Subtype.ext (((hammock M X).map f).natural a x.val)⟩
  map_id _ := Simplicial.Map.ext fun x => Subtype.ext
    (congrArg (fun t => t.apply x.val) ((hammock M X).map_id _))
  map_comp f g := Simplicial.Map.ext fun x => Subtype.ext
    (congrArg (fun t => t.apply x.val) ((hammock M X).map_comp f g))

def includeShort : Transformation (shortHammocks M X) (hammock M X) :=
  ⟨fun Y => (image ((toHammock M X).component Y)).include_, fun _ => rfl⟩

def nameShort : Transformation (markedRoofs M X) (shortHammocks M X) :=
  ⟨fun Y => imageName ((toHammock M X).component Y), fun f => Simplicial.Map.ext fun x =>
    Subtype.ext (congrArg (fun t => t.apply x) ((toHammock M X).natural f))⟩

private def nameShortInverse (Y : C.Obj) :
    Inverse (E := Simplicial.category) ((nameShort M X).component Y) :=
  ⟨imageRead _ (toHammock_mono M X Y), imageName_read _ (toHammock_mono M X Y),
    imageRead_name _ (toHammock_mono M X Y)⟩

def readShort : Transformation (shortHammocks M X) (markedRoofs M X) :=
  GuardedCarrierReflection.LocalizedEquivalence.reverse (nameShort M X) (nameShortInverse M X)

private abbrev W := RepresentableWeight.weight M X

/-- The represented prefix of a marked denominator chain. This
    removes the identity backward column when appropriate. -/
def roofPrefix {n : Nat} (chain : Nerve.Simplex (index M X) n) : (W M X).shapes.grade n :=
  BackwardForwardWords.backwardPrefix (Column.marking M n) (backwardLeg M X chain)

private theorem render_write {Y : C.Obj} {n : Nat} (s : Simplex (domains M X) Y n) :
    (render M X Y).apply s = RepresentableDegrees.write M X ⟨roofPrefix M X s.1, s.2⟩ :=
  (BackwardForwardWords.backwardPrefix_assemble (Column.marking M n) (chartRoof M X s)).symm

private theorem render_read {Y : C.Obj} {n : Nat} (s : Simplex (domains M X) Y n) :
    RepresentableDegrees.read M X ((render M X Y).apply s) = ⟨roofPrefix M X s.1, s.2⟩ :=
  (congrArg (RepresentableDegrees.read M X) (render_write M X s)).trans (RepresentableDegrees.read_write M X _)

theorem toHammock_read {Y : C.Obj} {n : Nat} (s : Simplex (domains M X) Y n) :
    RepresentableDegrees.read M X (((toHammock M X).component Y).apply s) = ⟨roofPrefix M X s.1, s.2⟩ :=
  render_read M X s

theorem prefix_restrict {m n : Nat} (a : Nerve.OrdinalMap m n) (chain : Nerve.Simplex (index M X) n) :
    roofPrefix M X (Nerve.restrict chain a) = (W M X).shapes.restrict a (roofPrefix M X chain) := by
  let Y := (domains M X).obj (chain.obj (Fin.last n))
  let s : Simplex (domains M X) Y n := ⟨chain, C.id Y⟩
  let moved := SignatureSimplicialRepresentableBar.restrict (domains M X) a s
  let original := (render M X Y).apply s
  let readShape (k : Nat) (h : Grade M k X Y) := (RepresentableDegrees.read M X h).1
  change roofPrefix M X moved.1 = (RepresentableDegrees.restrictedGenerator M X a (roofPrefix M X s.1)).1
  have first : roofPrefix M X moved.1 = readShape m ((render M X Y).apply moved) :=
    (congrArg Sigma.fst (render_read M X moved)).symm
  have second : readShape m ((render M X Y).apply moved) = readShape m ((restriction M a).map original) :=
    congrArg (readShape m) ((render M X Y).natural a s)
  have third : readShape m ((restriction M a).map original) =
      (RepresentableDegrees.restrictedGenerator M X a (readShape n original)).1 :=
    congrArg Sigma.fst (RepresentableDegrees.read_restrict M X a original)
  have fourth : (RepresentableDegrees.restrictedGenerator M X a (readShape n original)).1 =
      (RepresentableDegrees.restrictedGenerator M X a (roofPrefix M X s.1)).1 :=
    congrArg (fun q => (RepresentableDegrees.restrictedGenerator M X a q).1)
      (congrArg Sigma.fst (render_read M X s))
  exact first.trans (second.trans (third.trans fourth))

/-- Membership in the marked-roof subdiagram depends solely on the
    represented indexing prefix, independent of the original right leg. -/
def shortShapes : Subobject (W M X).shapes where
  holds q := ∃ chain, roofPrefix M X chain = q
  restrict a _ h := by
    obtain ⟨chain, equality⟩ := h
    exact ⟨Nerve.restrict chain a, (prefix_restrict M X a chain).trans (congrArg ((W M X).shapes.restrict a) equality)⟩

private def chainOfHead {n : Nat} {A : Column M n}
    (back : Edge (Column.marking M n) .backward (Column.constant M n X) A) :
    Nerve.Simplex (index M X) n :=
  (readChartRoof M X ⟨A, back, nameLast M (A := A) (C.id (A.diagram.obj (Fin.last n)))⟩).1

private theorem prefix_chainOfHead {n : Nat} {A : Column M n}
    (back : Edge (Column.marking M n) .backward (Column.constant M n X) A) :
    roofPrefix M X (chainOfHead M X back) = BackwardForwardWords.backwardPrefix (Column.marking M n) back := by
  have same : apex M X (chainOfHead M X back) = A := Column.ext rfl
  have reads : HEq (leftLeg M X (chainOfHead M X back)) back.val :=
    Column.hom_heq same rfl (fun _ => HEq.rfl)
  have compare {B D : Column M n} (e : B = D)
      (f : Edge (Column.marking M n) .backward (Column.constant M n X) B)
      (g : Edge (Column.marking M n) .backward (Column.constant M n X) D)
      (same : HEq f.val g.val) :
      BackwardForwardWords.backwardPrefix (Column.marking M n) f =
        BackwardForwardWords.backwardPrefix (Column.marking M n) g := by
    cases e
    exact congrArg (BackwardForwardWords.backwardPrefix (Column.marking M n)) (Subtype.ext (eq_of_heq same))
  exact compare same _ back reads

/-- The short shape subobject is exactly the set of reduced prefixes
    of length at most one. A nonempty such prefix is backward, since
    the final forward leg has already been split off. -/
theorem shortShapes_iff_length {n : Nat} (q : (W M X).shapes.grade n) :
    (shortShapes M X).holds q ↔ (Word.FinalForward.before q).length ≤ 1 := by
  constructor
  · rintro ⟨chain, same⟩
    rw [← same]
    exact Word.length_reduce_le _
  · rintro bound
    obtain ⟨tip, ⟨⟨word, normal⟩, guard⟩⟩ := q
    obtain ⟨back, reads⟩ := BackwardForwardWords.backwardName (Column.marking M n) word normal guard bound
    exact ⟨chainOfHead M X back, (prefix_chainOfHead M X back).trans reads⟩

theorem outside_shortShapes_iff {n : Nat} (q : (W M X).shapes.grade n) :
    ¬ (shortShapes M X).holds q ↔ 2 ≤ (Word.FinalForward.before q).length := by
  rw [shortShapes_iff_length]
  omega

private abbrev unchart :=
  GuardedCarrierReflection.LocalizedEquivalence.reverse (RepresentableWeight.comparison M X) (RepresentableWeight.chartInverse M X)

private theorem write_hasRoof {Y : C.Obj} {n : Nat} (point : RepresentableDegrees.Names M X Y n)
    (h : (shortShapes M X).holds point.1) :
    (image ((toHammock M X).component Y)).holds (RepresentableDegrees.write M X point) := by
  obtain ⟨q, f⟩ := point
  obtain ⟨chain, same⟩ := h
  change roofPrefix M X chain = q at same
  subst q
  exact ⟨⟨chain, f⟩, render_write M X _⟩

/-- The corresponding shape subweight names the actual short
    hammock with its original target leg. -/
def fromShortWeight : Transformation (restrictTo (W M X) (shortShapes M X)) (shortHammocks M X) where
  component Y := ⟨fun x => ⟨((unchart M X).component Y).apply x.val, write_hasRoof M X x.val x.property⟩,
    fun a x => Subtype.ext (((unchart M X).component Y).natural a x.val)⟩
  natural f := Simplicial.Map.ext fun x =>
    Subtype.ext (congrArg (fun t => t.apply x.val) ((unchart M X).natural f))

theorem fromShortWeight_reads :
    compose (fromShortWeight M X) (includeShort M X) =
      compose (intoSubobject (W M X) (shortShapes M X)) (unchart M X) := rfl

private theorem read_hasPrefix {Y : C.Obj} {n : Nat} (x : Grade M n X Y)
    (h : (image ((toHammock M X).component Y)).holds x) :
    (shortShapes M X).holds (RepresentableDegrees.read M X x).1 := by
  obtain ⟨name, same⟩ := h
  exact ⟨name.1, (congrArg Sigma.fst (render_read M X name)).symm.trans
    (congrArg (fun z => (RepresentableDegrees.read M X z).1) same)⟩

/-- Recover the exact shape and arrow of a short hammock in the
    strict represented coordinates of the original diagram. -/
def toShortWeight : Transformation (shortHammocks M X) (restrictTo (W M X) (shortShapes M X)) where
  component Y := ⟨fun x => ⟨(RepresentableWeight.comparison M X |>.component Y).apply x.val,
      read_hasPrefix M X x.val x.property⟩,
    fun a x => Subtype.ext (((RepresentableWeight.comparison M X).component Y).natural a x.val)⟩
  natural f := Simplicial.Map.ext fun x =>
    Subtype.ext (congrArg (fun t => t.apply x.val) ((RepresentableWeight.comparison M X).natural f))

theorem shortWeight_roundtrip :
    compose (toShortWeight M X) (fromShortWeight M X) = ⟨fun Y => Simplicial.Map.identity ((shortHammocks M X).obj Y), fun _ => rfl⟩ :=
  transformation_ext fun Y => Simplicial.Map.ext fun x =>
    Subtype.ext (congrArg (fun t => t.apply x.val) (RepresentableWeight.chartInverse M X Y).forward_inv)

theorem toShortWeight_reads :
    compose (toShortWeight M X) (intoSubobject (W M X) (shortShapes M X)) =
      compose (includeShort M X) (RepresentableWeight.comparison M X) := rfl

def shortGraph : Transformation (homDiagram X) (shortHammocks M X) :=
  compose (graph M X) (nameShort M X)

theorem shortGraph_reads :
    compose (shortGraph M X) (includeShort M X) = RepresentableWeight.forwardGraph M X :=
  toHammock_graph M X

/-- The strict lift on marked roofs is a lift on their literal image in
    the original reduced hammock, preserving the prescribed graph
    homotopy and the prescribed completed diagram map. -/
def liftShort : Transformation (shortHammocks M X) (CoherentSection.testDiagram M X d) :=
  compose (readShort M X) (strictLift M X d)

theorem liftShort_graph :
    compose (shortGraph M X) (liftShort M X d) = CoherentSection.graphLift M X d := by
  exact (transformation_ext fun Y =>
    congrArg (fun t => (((graph M X).component Y).thenMap t).thenMap ((strictLift M X d).component Y))
      (nameShortInverse M X Y).forward_inv).trans (strictLift_graph M X d)

theorem liftShort_target :
    compose (liftShort M X d) (CoherentSection.testProjection M X d) =
      compose (includeShort M X) (CoherentSection.testTarget M X) := by
  exact (congrArg (compose (readShort M X)) (strictLift_reads M X d)).trans
    (transformation_ext fun Y => congrArg (fun t => (t.thenMap ((includeShort M X).component Y)).thenMap
      ((CoherentSection.testTarget M X).component Y)) (nameShortInverse M X Y).inv_forward)

end
end SyntacticCwF.Hammock.MarkedRoofDiagram
