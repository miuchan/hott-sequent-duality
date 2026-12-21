import SyntacticCwFHammockComponents
import CubicalSignatureSimplicialZeroBoundary

namespace SyntacticCwF.Hammock.Components

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor Inverse)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial Realization)

universe u v w
noncomputable section

private def toZero (n : Nat) : Nerve.OrdinalMap n 0 := ⟨fun _ => 0, fun _ => Nat.le_refl _⟩

private theorem toZero_unique {n : Nat} (map : Nerve.OrdinalMap n 0) : map = toZero n := by
  cases map with
  | mk values increases =>
    have same : values = fun _ => (0 : Fin 1) := funext fun i => Fin.ext (by have h := (values i).isLt; omega)
    cases same
    rfl

private def atVertex {S : Simplicial.{u}} (vertex : S.grade 0) : Simplicial.Map Simplicial.Point S where
  apply {n} _ := S.restrict (toZero n) vertex
  natural shape _ := ((S.comp shape (toZero _) vertex).trans
    (congrArg (fun t => S.restrict t vertex) (toZero_unique (shape.comp (toZero _))))).symm

private theorem atVertex_reads {S : Simplicial.{u}} (vertex : S.grade 0) :
    (atVertex vertex).apply (n := 0) PUnit.unit = vertex :=
  (congrArg (fun t => S.restrict t vertex) (toZero_unique (Nerve.OrdinalMap.identity 0)).symm).trans (S.ident vertex)

private theorem atVertex_point {S : Simplicial.{u}} (point : Simplicial.Map Simplicial.Point S) :
    atVertex (point.apply (n := 0) PUnit.unit) = point :=
  Simplicial.Map.ext fun {_} ⟨⟩ => (point.natural (toZero _) PUnit.unit).symm

private theorem constant_factors (n : Nat) (side : Bool) :
    (toZero n).comp (Nerve.constantTime 0 side) = Nerve.constantTime n side := rfl

private def edgeMotion {S : Simplicial.{u}} {a b : S.grade 0} (line : S.grade 1)
    (lower : S.restrict (Nerve.constantTime 0 false) line = a)
    (upper : S.restrict (Nerve.constantTime 0 true) line = b) :
    Simplicial.Homotopy (atVertex a) (atVertex b) where
  value _ clock := S.restrict clock line
  zero {n} _ := (congrArg (fun t => S.restrict t line) (constant_factors n false).symm).trans
    ((S.comp (toZero n) (Nerve.constantTime 0 false) line).symm.trans (congrArg (S.restrict (toZero n)) lower))
  one {n} _ := (congrArg (fun t => S.restrict t line) (constant_factors n true).symm).trans
    ((S.comp (toZero n) (Nerve.constantTime 0 true) line).symm.trans (congrArg (S.restrict (toZero n)) upper))
  natural shape _ clock := (S.comp shape clock line).symm

section Vertices

open NatCubical.Glue.Sections
open NatCubical.Glue.Sections.SignatureSimplicialHomotopyCategory (Zigzag homClass homClass_eq_iff)
open NatCubical.Glue.Sections.SignatureSimplicialKanRealization (evaluation)
open NatCubical.Glue.Sections.SignatureSimplicialZeroBoundary (constantOrdinal cancelDiscrete extendDiscrete)

variable {S T : Simplicial.{u}}

/-- Apply a simplicial map to actual vertices and their edge classes. -/
def mapClasses (f : Simplicial.Map S T) : Points S → Points T :=
  Quot.lift (fun x => classOf (f.apply x)) (fun _ _ edge => by
    obtain ⟨line, lower, upper⟩ := edge
    exact Quot.sound ⟨f.apply line, (f.natural _ _).symm.trans (congrArg f.apply lower),
      (f.natural _ _).symm.trans (congrArg f.apply upper)⟩)

private def firstVertex {n : Nat} (x : S.grade n) : S.grade 0 := S.restrict (constantOrdinal 0) x

private theorem vertex_classes {n : Nat} (x : S.grade n) (i : Fin (n + 1)) :
    classOf (S.restrict (constantOrdinal i) x) = classOf (firstVertex x) := by
  let line : Nerve.OrdinalMap 1 n := ⟨fun j => if j = 0 then 0 else i, by
    intro a b le
    by_cases low : b = 0
    · have h : a = 0 := Fin.le_zero_iff.mp (low ▸ le)
      simp [low, h]
    · by_cases ao : a = 0 <;> simp [low, ao]⟩
  exact (Quot.sound (r := Edge S) ⟨S.restrict line x,
    S.comp (Nerve.constantTime 0 false) line x, S.comp (Nerve.constantTime 0 true) line x⟩).symm

private def componentLabels (S : Simplicial.{u}) : Simplicial.Map S (Simplicial.constant (Points S)) where
  apply x := classOf (firstVertex x)
  natural a x := ((congrArg classOf (S.comp (constantOrdinal 0) a x))).trans (vertex_classes x (a.value 0))

private theorem labels_zero (x : S.grade 0) : (componentLabels S).apply x = classOf x :=
  congrArg classOf ((congrArg (fun t => S.restrict t x) (toZero_unique (Nerve.OrdinalMap.identity 0)).symm).trans (S.ident x))

private theorem labels_map (f : Simplicial.Map S T) {n : Nat} (x : S.grade n) :
    (componentLabels T).apply (f.apply x) = mapClasses f ((componentLabels S).apply x) :=
  congrArg classOf (f.natural _ x).symm

/-- Inversion after actual Kan completion is surjective on the
    original vertex classes, even for a non-Kan original source. -/
theorem classes_surjective (f : Simplicial.Map S T) (inverted : Inverse (evaluation.map f)) :
    Function.Surjective (mapClasses f) := by
  let image : Points T → Prop := fun t => ∃ s, mapClasses f s = t
  let detected : Simplicial.Map T (Simplicial.constant (ULift.{u} Prop)) :=
    (componentLabels T).thenMap ⟨fun t => ⟨image t⟩, fun _ _ => rfl⟩
  let all : Simplicial.Map T (Simplicial.constant (ULift.{u} Prop)) := ⟨fun _ => ⟨True⟩, fun _ _ => rfl⟩
  have agrees : f.thenMap detected = f.thenMap all := by
    apply Simplicial.Map.ext
    intro n x
    exact congrArg ULift.up (propext ⟨fun _ => trivial, fun _ => ⟨_, (labels_map f x).symm⟩⟩)
  have filled := cancelDiscrete f inverted agrees
  intro t
  induction t using Quot.inductionOn with
  | _ x =>
    have detectedOn := congrArg (fun p => (p.apply (n := 0) x).down) filled
    have holds : image ((componentLabels T).apply x) := Eq.mpr detectedOn trivial
    obtain ⟨preimage, reads⟩ := holds
    exact ⟨preimage, reads.trans (labels_zero x)⟩

private def readLabels {A : Type u} (labels : Simplicial.Map T (Simplicial.constant A)) : Points T → A :=
  Quot.lift (fun v => labels.apply v) (fun _ _ edge => by
    obtain ⟨e, lower, upper⟩ := edge
    exact ((congrArg labels.apply lower).symm.trans (labels.natural _ e)).trans
      ((congrArg labels.apply upper).symm.trans (labels.natural _ e)).symm)

/-- Native realized inversion is also injective on the original
    vertex classes, by extending their discrete class labels. -/
theorem classes_injective (f : Simplicial.Map S T) (inverted : Inverse (evaluation.map f)) :
    Function.Injective (mapClasses f) := by
  let reading := extendDiscrete f inverted (componentLabels S)
  intro a b same
  refine Quot.inductionOn a (fun a => Quot.inductionOn b (fun b => ?_)) same
  intro agree
  have named (x : S.grade 0) : readLabels reading.val (mapClasses f (classOf x)) = classOf x :=
    (congrArg (fun m => m.apply x) reading.property).trans (labels_zero x)
  exact (named a).symm.trans ((congrArg (readLabels reading.val) agree).trans (named b))

/-- Realized equivalences induce bijections on the components of
    the actual original simplicial sets. -/
theorem classes_bijective (f : Simplicial.Map S T) (inverted : Inverse (evaluation.map f)) :
    Function.Injective (mapClasses f) ∧ Function.Surjective (mapClasses f) :=
  ⟨classes_injective f inverted, classes_surjective f inverted⟩

def PointTypes : SortCategory.{u+1,u} where
  Obj := Type u
  Hom A B := A → B
  id _ := id
  thenDo f g := g ∘ f
  id_then _ := rfl
  then_id _ := rfl
  assoc _ _ _ := rfl

/-- The ordinary functor of edge components. -/
def simplicialComponents : Functor Simplicial.category.{u} PointTypes.{u} where
  obj := Points
  map := mapClasses
  map_id _ := funext (fun v => Quot.inductionOn v (fun _ => rfl))
  map_comp _ _ := funext (fun v => Quot.inductionOn v (fun _ => rfl))

def classesInverse (f : Simplicial.Map S T) (inverted : Inverse (evaluation.map f)) :
    Inverse (E := PointTypes) ((simplicialComponents.{u}).map f) :=
  let supplied := classes_bijective f inverted
  let pick (p : Points T) := Classical.choose (supplied.2 p)
  let reads (p : Points T) : mapClasses f (pick p) = p := Classical.choose_spec (supplied.2 p)
  ⟨pick, funext fun x => supplied.1 (reads (mapClasses f x)), funext reads⟩

private def pointClasses (S : Simplicial.{u}) : Points S →
    NatCubical.Glue.Sections.SignatureSimplicialHomotopyCategory.Hom Simplicial.Point S :=
  Quot.lift (fun x => homClass (atVertex x)) (fun _ _ edge => by
    obtain ⟨line, lower, upper⟩ := edge
    exact homClass_eq_iff.mpr (.forward (edgeMotion line lower upper)))

/-- Surjectivity of the original edge components finds a point
    preimage up to a zigzag in the original simplicial set. -/
theorem point_preimage_of_surjective (f : Simplicial.Map S T) (surj : Function.Surjective (mapClasses f))
    (target : Simplicial.Map Simplicial.Point T) :
    ∃ source : Simplicial.Map Simplicial.Point S, Zigzag (source.thenMap f) target := by
  obtain ⟨s, agrees⟩ := surj (classOf (target.apply PUnit.unit))
  refine Quot.inductionOn s (fun vertex same => ?_) agrees
  refine ⟨atVertex vertex, homClass_eq_iff.mp ?_⟩
  have exactPoint : atVertex (f.apply vertex) = (atVertex vertex).thenMap f := by
    have rep := atVertex_point ((atVertex vertex).thenMap f)
    change atVertex (f.apply ((atVertex vertex).apply (n := 0) PUnit.unit)) = (atVertex vertex).thenMap f at rep
    exact (congrArg (fun a => atVertex (f.apply a)) (atVertex_reads vertex).symm).trans rep
  exact (congrArg homClass exactPoint).symm.trans
    ((congrArg (pointClasses T) same).trans (congrArg homClass (atVertex_point target)))

/-- A realized equivalence has a point preimage for each target
    point, with a zigzag of original simplicial homotopies. -/
theorem point_preimage (f : Simplicial.Map S T) (inverted : Inverse (evaluation.map f))
    (target : Simplicial.Map Simplicial.Point T) :
    ∃ source : Simplicial.Map Simplicial.Point S, Zigzag (source.thenMap f) target :=
  point_preimage_of_surjective f (classes_surjective f inverted) target

/-- An actual zigzag of simplicial point homotopies gives equality
    in the original edge-component quotient. -/
theorem of_zigzag {f g : Simplicial.Map Simplicial.Point S} (z : Zigzag f g) :
    classOf (f.apply PUnit.unit) = classOf (g.apply PUnit.unit) := by
  induction z with
  | refl _ => rfl
  | forward h => exact of_homotopy h
  | backward h => exact (of_homotopy h).symm
  | trans _ _ a b => exact a.trans b

/-- Equality in the original component quotient of two named points
    yields a zigzag of simplicial homotopies of the entire points. -/
theorem zigzag_of_components {f g : Simplicial.Map Simplicial.Point S}
    (same : classOf (f.apply PUnit.unit) = classOf (g.apply PUnit.unit)) : Zigzag f g :=
  homClass_eq_iff.mp ((congrArg homClass (atVertex_point f).symm).trans
    ((congrArg (pointClasses S) same).trans (congrArg homClass (atVertex_point g))))

/-- In a Kan complex, equality of original components can be realized
    by a single simplex with the two given vertices as exact endpoints. -/
theorem edgeOfEqualInKan (kan : SignatureSimplicialHorn.Kan (Simplicial.point S))
    {a b : S.grade 0} (same : classOf a = classOf b) :
    ∃ line : S.grade 1, S.restrict (Nerve.constantTime 0 false) line = a ∧
      S.restrict (Nerve.constantTime 0 true) line = b := by
  have agree : classOf ((atVertex a).apply PUnit.unit) = classOf ((atVertex b).apply PUnit.unit) := by
    rw [atVertex_reads, atVertex_reads, same]
  let target : SignatureSimplicialKanHomotopyCategory.KanComplex.{u} := ⟨S, ⟨kan⟩⟩
  obtain ⟨motion⟩ := SignatureSimplicialKanFibrationInversion.zigzagHasHomotopy (K := target)
    (zigzag_of_components agree)
  let line := motion.value PUnit.unit (Nerve.OrdinalMap.identity 1)
  exact ⟨line,
    (motion.natural (Nerve.constantTime 0 false) PUnit.unit (Nerve.OrdinalMap.identity 1)).symm.trans
      ((motion.zero PUnit.unit).trans (atVertex_reads a)),
    (motion.natural (Nerve.constantTime 0 true) PUnit.unit (Nerve.OrdinalMap.identity 1)).symm.trans
      ((motion.one PUnit.unit).trans (atVertex_reads b))⟩

end Vertices

private theorem composeAtVertex {C : SortCategory.{u,u}} {M : Marking C} {A B D : C.Obj}
    (a : Grade M 0 A B) (b : Grade M 0 B D) :
    (composePoints M (atVertex a) (atVertex b)).apply (n := 0) PUnit.unit = (degree M 0).thenDo a b := by
  change (degree M 0).thenDo ((atVertex (S := mappingSpace M A B) a).apply (n := 0) PUnit.unit)
    ((atVertex (S := mappingSpace M B D) b).apply (n := 0) PUnit.unit) = _
  erw [atVertex_reads, atVertex_reads] <;> rfl

variable {C : SortCategory.{u,u}} (M : Marking C) {D : SortCategory.{v,w}} (eval : Realization.{u,v,w} D)
  (Z : C.Obj) {A B E : C.Obj}

/-- The action of composing on the right descends along the genuine
    hammock edges. Its value is the realized map on the whole mapping
    space with source Z. -/
def post : (category M).Hom A B → D.Hom (eval.functor.obj (mappingSpace M Z A))
    (eval.functor.obj (mappingSpace M Z B)) :=
  Quot.lift (fun vertex => eval.functor.map (postPoint M Z (atVertex vertex))) (fun _ _ step => by
    obtain ⟨line, lower, upper⟩ := step
    exact eval.homotopy (postPointHomotopy M Z (edgeMotion line lower upper)))

/-- The corresponding action by composing on the left, with target Z. -/
def pre : (category M).Hom A B → D.Hom (eval.functor.obj (mappingSpace M B Z))
    (eval.functor.obj (mappingSpace M A Z)) :=
  Quot.lift (fun vertex => eval.functor.map (prePoint M Z (atVertex vertex))) (fun _ _ step => by
    obtain ⟨line, lower, upper⟩ := step
    exact eval.homotopy (prePointHomotopy M Z (edgeMotion line lower upper)))

theorem post_reads (point : Simplicial.Map Simplicial.Point (mappingSpace M A B)) :
    post M eval Z (classOf (point.apply PUnit.unit)) = eval.functor.map (postPoint M Z point) :=
  congrArg (fun name => eval.functor.map (postPoint M Z name)) (atVertex_point point)

theorem pre_reads (point : Simplicial.Map Simplicial.Point (mappingSpace M A B)) :
    pre M eval Z (classOf (point.apply PUnit.unit)) = eval.functor.map (prePoint M Z point) :=
  congrArg (fun name => eval.functor.map (prePoint M Z name)) (atVertex_point point)

theorem post_identity : post M eval Z ((category M).id A) = D.id _ :=
  (post_reads M eval Z (unit M A)).trans ((congrArg eval.functor.map
    (Simplicial.Map.ext (right_unit M))).trans (eval.functor.map_id _))

theorem pre_identity : pre M eval Z ((category M).id A) = D.id _ :=
  (pre_reads M eval Z (unit M A)).trans ((congrArg eval.functor.map
    (Simplicial.Map.ext (left_unit M))).trans (eval.functor.map_id _))

theorem post_comp (first : (category M).Hom A B) (next : (category M).Hom B E) :
    post M eval Z ((category M).thenDo first next) = D.thenDo (post M eval Z first) (post M eval Z next) := by
  induction first using Quot.inductionOn with
  | _ a =>
    induction next using Quot.inductionOn with
    | _ b =>
      let first := atVertex a
      let next := atVertex b
      have named : (category M).thenDo (classOf a) (classOf b) =
          classOf ((composePoints M first next).apply PUnit.unit) :=
        congrArg classOf (composeAtVertex a b).symm
      have reads : postPoint M Z (composePoints M first next) =
          (postPoint M Z first).thenMap (postPoint M Z next) :=
        Simplicial.Map.ext fun word => (associative M word _ _).symm
      exact (congrArg (post M eval Z) named).trans ((post_reads M eval Z _).trans
        ((congrArg eval.functor.map reads).trans (eval.functor.map_comp _ _)))

theorem pre_comp (first : (category M).Hom A B) (next : (category M).Hom B E) :
    pre M eval Z ((category M).thenDo first next) = D.thenDo (pre M eval Z next) (pre M eval Z first) := by
  induction first using Quot.inductionOn with
  | _ a =>
    induction next using Quot.inductionOn with
    | _ b =>
      let first := atVertex a
      let next := atVertex b
      have named : (category M).thenDo (classOf a) (classOf b) =
          classOf ((composePoints M first next).apply PUnit.unit) :=
        congrArg classOf (composeAtVertex a b).symm
      have reads : prePoint M Z (composePoints M first next) =
          (prePoint M Z next).thenMap (prePoint M Z first) :=
        Simplicial.Map.ext fun word => associative M _ _ word
      exact (congrArg (pre M eval Z) named).trans ((pre_reads M eval Z _).trans
        ((congrArg eval.functor.map reads).trans (eval.functor.map_comp _ _)))

/-- Inversion already known in the component category induces an
    inverse on the realized mapping space on the right. -/
def postInverse {arrow : (category M).Hom A B} (inverse : Inverse arrow) :
    Inverse (post M eval Z arrow) :=
  ⟨post M eval Z inverse.inv,
    (post_comp M eval Z _ _).symm.trans ((congrArg (post M eval Z) inverse.forward_inv).trans (post_identity M eval Z)),
    (post_comp M eval Z _ _).symm.trans ((congrArg (post M eval Z) inverse.inv_forward).trans (post_identity M eval Z))⟩

/-- Inversion already known in the component category induces an
    inverse on the realized mapping space on the left. -/
def preInverse {arrow : (category M).Hom A B} (inverse : Inverse arrow) :
    Inverse (pre M eval Z arrow) :=
  ⟨pre M eval Z inverse.inv,
    (pre_comp M eval Z _ _).symm.trans ((congrArg (pre M eval Z) inverse.inv_forward).trans (pre_identity M eval Z)),
    (pre_comp M eval Z _ _).symm.trans ((congrArg (pre M eval Z) inverse.forward_inv).trans (pre_identity M eval Z))⟩

end
end SyntacticCwF.Hammock.Components
