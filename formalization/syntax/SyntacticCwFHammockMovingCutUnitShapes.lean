import SyntacticCwFHammockMovingCutRestriction
import CubicalSignatureSimplicialWeightUnion

namespace SyntacticCwF.Hammock.MovingCutUnitShapes

open NatCubical.Glue.Sections
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation)
open RoofNerves
open GuardedCarrierReflection.LocalizedEquivalence (compose)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialDiagramMapping (Diagram transformation_ext)
open SignatureSimplicialBoundaryProduct (Subobject)
open SignatureSimplicialWeightSkeleta (restrictTo intoSubobject)
open SignatureSimplicialBarChange (reindex)
open SignatureCocycleNerveInitiality (constant)
open MovingCutDiagram

universe u v
noncomputable section

section Chart

variable {I J C : SortCategory.{u,u}} (F : Functor I J) (P : Functor J C)

private abbrev W := SignatureSimplicialBarWeight.weight P
private abbrev bar {D : SortCategory.{u,u}} (Q : Functor D C) := SignatureSimplicialRepresentableBar.diagram Q

/-- Take the actual image of the entire indexing chain, retaining all
    represented arrows from its last vertex. -/
def shapeImage : Subobject (W P).shapes where
  holds q := ∃ s : Nerve.Simplex I _, s.comp F = q
  restrict a _ h := by
    obtain ⟨s, same⟩ := h
    exact ⟨Nerve.restrict s a, congrArg (fun t => Nerve.restrict t a) same⟩

def imageChart : Transformation (bar (F.comp P)) (restrictTo (W P) (shapeImage F P)) where
  component Y := ⟨fun x => ⟨((reindex F P).component Y).apply x, ⟨x.1, rfl⟩⟩,
    fun a x => Subtype.ext (((reindex F P).component Y).natural a x)⟩
  natural f := Simplicial.Map.ext fun x => Subtype.ext (congrArg (fun t => t.apply x) ((reindex F P).natural f))

theorem imageChart_reads : compose (imageChart F P) (intoSubobject (W P) (shapeImage F P)) = reindex F P := rfl

abbrev ShapesInjective := ∀ n, Function.Injective (fun t : Nerve.Simplex I n => t.comp F)

private theorem chart_mono (injective : ShapesInjective F) (Y : C.Obj) (n : Nat) :
    Function.Injective (((imageChart F P).component Y).apply (n := n)) := by
  rintro ⟨a, first⟩ ⟨b, next⟩ same
  have ab : a = b := injective n (congrArg (fun q => q.val.1) same)
  cases ab
  have named : (⟨a.comp F, first⟩ : SignatureSimplicialRepresentableBar.Simplex P Y n) = ⟨a.comp F, next⟩ :=
    congrArg Subtype.val same
  injection named with _ tails
  exact Sigma.ext rfl (heq_of_eq tails)

private theorem chart_onto (Y : C.Obj) (n : Nat) :
    Function.Surjective (((imageChart F P).component Y).apply (n := n)) := by
  rintro ⟨⟨chain, arrow⟩, ⟨named, same⟩⟩
  change named.comp F = chain at same
  subst chain
  exact ⟨⟨named, arrow⟩, rfl⟩

private def readAt (Y : C.Obj) {n : Nat} (x : ((restrictTo (W P) (shapeImage F P)).obj Y).grade n) :=
  Classical.choose (chart_onto F P Y n x)

private theorem readAt_reads (Y : C.Obj) {n : Nat} (x : ((restrictTo (W P) (shapeImage F P)).obj Y).grade n) :
    ((imageChart F P).component Y).apply (readAt F P Y x) = x := Classical.choose_spec (chart_onto F P Y n x)

/-- Read a chain from its shape image by a strict inverse natural
    transformation. Injectivity is needed only on the indexing shape. -/
def imageRead (injective : ShapesInjective F) : Transformation (restrictTo (W P) (shapeImage F P)) (bar (F.comp P)) where
  component Y := ⟨readAt F P Y, fun a x => chart_mono F P injective Y _ <|
    (readAt_reads F P Y _).trans
      ((((imageChart F P).component Y).natural a (readAt F P Y x)).trans
        (congrArg (fun z => ((restrictTo (W P) (shapeImage F P)).obj Y).restrict a z) (readAt_reads F P Y x))).symm⟩
  natural {Y Z} f := Simplicial.Map.ext fun {n} x => chart_mono F P injective Z n <|
    (readAt_reads F P Z _).trans ((congrArg (fun t => t.apply (readAt F P Y x)) ((imageChart F P).natural f)).trans
      (congrArg ((restrictTo (W P) (shapeImage F P)).map f).apply (readAt_reads F P Y x))).symm

theorem imageRead_chart (injective : ShapesInjective F) : compose (imageRead F P injective) (imageChart F P) =
    ⟨fun _ => Simplicial.Map.identity _, fun _ => rfl⟩ :=
  transformation_ext fun Y => Simplicial.Map.ext fun x => readAt_reads F P Y x

theorem imageChart_read (injective : ShapesInjective F) : compose (imageChart F P) (imageRead F P injective) =
    ⟨fun _ => Simplicial.Map.identity _, fun _ => rfl⟩ :=
  transformation_ext fun Y => Simplicial.Map.ext fun x => chart_mono F P injective Y _ (readAt_reads F P Y (((imageChart F P).component Y).apply x))

end Chart

variable {C : SortCategory.{u,u}} (M : Marking C) (X : C.Obj)

abbrev weight := SignatureSimplicialBarWeight.weight (apexDomains M X)

private theorem cospanMoveExt {p q : Cospan M X} {f g : CospanMove M X p q}
    (cut : f.cut = g.cut) (apex : f.apex = g.apex) : f = g := by
  cases f
  cases g
  cases cut
  cases apex
  rfl

/-- The same original insertion of a literal initial identity as an
    indexing functor; neither the backward leg nor its marks change. -/
def initialIdentity : Functor (MarkedRoofDiagram.index M X) (cospans M X) where
  obj a := ⟨⟨X, C.id X⟩, a.apex, a.name, a.marked⟩
  map f := ⟨(cuts M X).id _, f.val.val, f.property, (C.then_id _).trans f.val.property.symm⟩
  map_id _ := rfl
  map_comp _ _ := cospanMoveExt M X ((cuts M X).id_then _).symm rfl

private theorem initialObjMono {a b : (MarkedRoofDiagram.index M X).Obj}
    (same : (initialIdentity M X).obj a = (initialIdentity M X).obj b) : a = b := by
  cases a with
  | mk p f pf =>
    cases b with
    | mk q g qg =>
      have apex : p = q := congrArg Cospan.apex same
      cases apex
      have back : ∀ {r s : Cospan M X}, r = s → HEq r.back s.back := fun eq => by cases eq; rfl
      have reads : f = g := eq_of_heq (back same)
      cases reads
      rfl

private theorem initialHomHEq {a b a' b' : (MarkedRoofDiagram.index M X).Obj} (left : a = a') (right : b = b')
    (f : (MarkedRoofDiagram.index M X).Hom a b) (g : (MarkedRoofDiagram.index M X).Hom a' b')
    (same : HEq ((initialIdentity M X).map f) ((initialIdentity M X).map g)) : HEq f g := by
  cases left
  cases right
  exact heq_of_eq (Subtype.ext (Subtype.ext (congrArg CospanMove.apex (eq_of_heq same))))

private theorem diagramMapHEq {I : SortCategory.{v,v}} {D : SortCategory.{u,u}} {F G : Functor I D} (same : F = G) {a b : I.Obj} (f : I.Hom a b) :
    HEq (F.map f) (G.map f) := by cases same; rfl

theorem initialShapeInjective : ShapesInjective (initialIdentity M X) := by
  intro n a b same
  have objects (i : Fin (n+1)) : a.obj i = b.obj i :=
    initialObjMono M X (congrArg (fun t => t.obj i) same)
  exact Functor.ext_pointwise objects (fun {_ _} f => initialHomHEq M X (objects _) (objects _) _ _ (diagramMapHEq same f))

theorem tailShapeInjective : ShapesInjective (identityTail M X) :=
  fun _ _ _ same => congrArg (fun t => t.comp (forget M X)) same

/-- The shape subobject of the original moving cospans with a
    literal identity as the first forward column. -/
abbrev initialShapes := shapeImage (initialIdentity M X) (apexDomains M X)

abbrev tailChart : Transformation (cutBar M X)
    (restrictTo (weight M X) (MovingCutRestriction.identityShapes M X)) :=
  imageChart (identityTail M X) (apexDomains M X)
abbrev tailRead : Transformation (restrictTo (weight M X) (MovingCutRestriction.identityShapes M X)) (cutBar M X) :=
  imageRead (identityTail M X) (apexDomains M X) (tailShapeInjective M X)

abbrev initialChart : Transformation (MarkedRoofDiagram.markedRoofs M X) (restrictTo (weight M X) (initialShapes M X)) :=
  imageChart (initialIdentity M X) (apexDomains M X)
abbrev initialRead : Transformation (restrictTo (weight M X) (initialShapes M X)) (MarkedRoofDiagram.markedRoofs M X) :=
  imageRead (initialIdentity M X) (apexDomains M X) (initialShapeInjective M X)

theorem tailChart_reads : compose (tailChart M X) (intoSubobject (weight M X) (MovingCutRestriction.identityShapes M X)) =
    includeIdentity M X := rfl
theorem initialChart_reads : compose (initialChart M X) (intoSubobject (weight M X) (initialShapes M X)) =
    includeInitialIdentity M X := rfl

theorem tailChart_read : compose (tailChart M X) (tailRead M X) = ⟨fun _ => Simplicial.Map.identity _, fun _ => rfl⟩ :=
  imageChart_read (identityTail M X) (apexDomains M X) (tailShapeInjective M X)
theorem tailRead_chart : compose (tailRead M X) (tailChart M X) = ⟨fun _ => Simplicial.Map.identity _, fun _ => rfl⟩ :=
  imageRead_chart (identityTail M X) (apexDomains M X) (tailShapeInjective M X)
theorem initialChart_read : compose (initialChart M X) (initialRead M X) = ⟨fun _ => Simplicial.Map.identity _, fun _ => rfl⟩ :=
  imageChart_read (initialIdentity M X) (apexDomains M X) (initialShapeInjective M X)
theorem initialRead_chart : compose (initialRead M X) (initialChart M X) = ⟨fun _ => Simplicial.Map.identity _, fun _ => rfl⟩ :=
  imageRead_chart (initialIdentity M X) (apexDomains M X) (initialShapeInjective M X)


private abbrev identityCut : Cut (C := C) X := ⟨X, C.id X⟩
private abbrev cutChain (n : Nat) := constant (Nerve.ordinal n) (cuts M X) (identityCut X)
private abbrev denominatorChain (n : Nat) := constant (Nerve.ordinal n) (MarkedRoofDiagram.index M X)
  (MarkedRoofDiagram.identityDenominator M X).obj

/-- The literal double-unit chain at the original object, with both
    displayed horizontal legs equal to its identity. -/
def doubleChain (n : Nat) : (weight M X).shapes.grade n :=
  constant (Nerve.ordinal n) (cospans M X) ((identityTail M X).obj (identityCut X))

/-- The entire shape intersection is the double-unit constant chain.
    This classifies arbitrary ordinal restrictions and degeneracies. -/
theorem intersection_iff {n : Nat} (q : (weight M X).shapes.grade n) :
    (MovingCutRestriction.identityShapes M X).holds q ∧ (initialShapes M X).holds q ↔ q = doubleChain M X n := by
  constructor
  · rintro ⟨⟨tail, tailEq⟩, ⟨front, frontEq⟩⟩
    have matchCuts : tail = cutChain M X n :=
      congrArg (fun s : Nerve.Simplex (cospans M X) n => s.comp (forget M X)) (tailEq.trans frontEq.symm)
    exact tailEq.symm.trans (congrArg (fun t => t.comp (identityTail M X)) matchCuts)
  · intro same
    cases same
    exact ⟨⟨cutChain M X n, rfl⟩, ⟨denominatorChain M X n, rfl⟩⟩

/-- Every represented point in the intersection reads the original
    graph summand with its full appended arrow. -/
theorem intersection_names (Y : C.Obj) {n : Nat}
    (x : (SignatureSimplicialRepresentableWeight.space (weight M X) Y).grade n)
    (inTail : (MovingCutRestriction.identityShapes M X).holds x.1) (inInitial : (initialShapes M X).holds x.1) :
    ∃ f : C.Hom X Y, ((compose (MarkedRoofDiagram.graph M X) (includeInitialIdentity M X)).component Y).apply (n := n) f = x := by
  rcases x with ⟨chain, appended⟩
  have same := (intersection_iff M X chain).mp ⟨inTail, inInitial⟩
  cases same
  exact ⟨appended, rfl⟩

/-- Read the actual original graph coordinates on both charts of
    every represented point on their intersection. -/
theorem intersection_coordinates (Y : C.Obj) {n : Nat}
    (x : (SignatureSimplicialRepresentableWeight.space (weight M X) Y).grade n)
    (inTail : (MovingCutRestriction.identityShapes M X).holds x.1) (inInitial : (initialShapes M X).holds x.1) :
    ∃ f : C.Hom X Y,
      ((tailRead M X).component Y).apply (n := n) ⟨x, inTail⟩ = ((cutIdentity M X).component Y).apply f ∧
      ((initialRead M X).component Y).apply (n := n) ⟨x, inInitial⟩ = ((MarkedRoofDiagram.graph M X).component Y).apply f := by
  obtain ⟨f, same⟩ := intersection_names M X Y x inTail inInitial
  have first : ((tailChart M X).component Y).apply (((cutIdentity M X).component Y).apply (n := n) f) = ⟨x, inTail⟩ :=
    Subtype.ext ((congrArg (fun t => (t.component Y).apply (n := n) f) (bothIdentity M X).symm).trans same)
  have next : ((initialChart M X).component Y).apply (((MarkedRoofDiagram.graph M X).component Y).apply (n := n) f) = ⟨x, inInitial⟩ :=
    Subtype.ext same
  exact ⟨f, (congrArg ((tailRead M X).component Y).apply first.symm).trans
      (congrArg (fun t => (t.component Y).apply (((cutIdentity M X).component Y).apply (n := n) f)) (tailChart_read M X)),
    (congrArg ((initialRead M X).component Y).apply next.symm).trans
      (congrArg (fun t => (t.component Y).apply (((MarkedRoofDiagram.graph M X).component Y).apply (n := n) f)) (initialChart_read M X))⟩

/-- Exact agreement on the common original graph implies agreement
    on the entire represented overlap, ready for `WeightUnion.glue`. -/
theorem agreement {H : Diagram.{u,u} C} (tail : Transformation (cutBar M X) H)
    (initial : Transformation (MarkedRoofDiagram.markedRoofs M X) H)
    (same : compose (cutIdentity M X) tail = compose (MarkedRoofDiagram.graph M X) initial) :
    SignatureSimplicialWeightUnion.Agreement (weight M X) (MovingCutRestriction.identityShapes M X) (initialShapes M X)
      (compose (tailRead M X) tail) (compose (initialRead M X) initial) := by
  intro Y n x inTail inInitial
  obtain ⟨f, readsTail, readsInitial⟩ := intersection_coordinates M X Y x inTail inInitial
  exact (congrArg (tail.component Y).apply readsTail).trans
    ((congrArg (fun m => (m.component Y).apply (n := n) f) same).trans
      (congrArg (initial.component Y).apply readsInitial).symm)


open SignatureSimplicialWeightUnion (union includeLeft includeRight)

/-- Retain the two original unit charts together, with their entire
    common represented diagram. -/
abbrev unitShapes := union (weight M X) (MovingCutRestriction.identityShapes M X) (initialShapes M X)

abbrev tailInUnion : Transformation (cutBar M X) (restrictTo (weight M X) (unitShapes M X)) :=
  compose (tailChart M X) (includeLeft (weight M X) (MovingCutRestriction.identityShapes M X) (initialShapes M X))
abbrev initialInUnion : Transformation (MarkedRoofDiagram.markedRoofs M X) (restrictTo (weight M X) (unitShapes M X)) :=
  compose (initialChart M X) (includeRight (weight M X) (MovingCutRestriction.identityShapes M X) (initialShapes M X))

theorem tailInUnion_reads : compose (tailInUnion M X) (intoSubobject (weight M X) (unitShapes M X)) =
    includeIdentity M X := rfl
theorem initialInUnion_reads : compose (initialInUnion M X) (intoSubobject (weight M X) (unitShapes M X)) =
    includeInitialIdentity M X := rfl


/-- Equality on the two original unit charts determines a natural
    map out of their full union. -/
theorem union_ext {H : Diagram.{u,u} C} {a b : Transformation (restrictTo (weight M X) (unitShapes M X)) H}
    (tail : compose (tailInUnion M X) a = compose (tailInUnion M X) b)
    (initial : compose (initialInUnion M X) a = compose (initialInUnion M X) b) : a = b := by
  let left := includeLeft (weight M X) (MovingCutRestriction.identityShapes M X) (initialShapes M X)
  let right := includeRight (weight M X) (MovingCutRestriction.identityShapes M X) (initialShapes M X)
  have leftRead : compose (tailRead M X) (tailInUnion M X) = left :=
    congrArg (fun t => compose t left) (tailRead_chart M X)
  have rightRead : compose (initialRead M X) (initialInUnion M X) = right :=
    congrArg (fun t => compose t right) (initialRead_chart M X)
  apply SignatureSimplicialWeightUnion.ext (weight M X) (MovingCutRestriction.identityShapes M X) (initialShapes M X)
  · exact (congrArg (fun t => compose t a) leftRead).symm.trans
      ((congrArg (compose (tailRead M X)) tail).trans (congrArg (fun t => compose t b) leftRead))
  · exact (congrArg (fun t => compose t a) rightRead).symm.trans
      ((congrArg (compose (initialRead M X)) initial).trans (congrArg (fun t => compose t b) rightRead))

variable {H : Diagram.{u,u} C} (tail : Transformation (cutBar M X) H) (initial : Transformation (MarkedRoofDiagram.markedRoofs M X) H)
  (same : compose (cutIdentity M X) tail = compose (MarkedRoofDiagram.graph M X) initial)

/-- Glue desired maps on the two unit charts along their actual
    double-unit overlap. -/
def glue : Transformation (restrictTo (weight M X) (unitShapes M X)) H :=
  SignatureSimplicialWeightUnion.glue (weight M X) (MovingCutRestriction.identityShapes M X) (initialShapes M X)
    (compose (tailRead M X) tail) (compose (initialRead M X) initial) (agreement M X tail initial same)

theorem glue_tail : compose (tailInUnion M X) (glue M X tail initial same) = tail :=
  (congrArg (compose (tailChart M X)) (SignatureSimplicialWeightUnion.glue_left
    (weight M X) (MovingCutRestriction.identityShapes M X) (initialShapes M X)
    (compose (tailRead M X) tail) (compose (initialRead M X) initial) (agreement M X tail initial same))).trans
    (congrArg (fun t => compose t tail) (tailChart_read M X))

theorem glue_initial : compose (initialInUnion M X) (glue M X tail initial same) = initial :=
  (congrArg (compose (initialChart M X)) (SignatureSimplicialWeightUnion.glue_right
    (weight M X) (MovingCutRestriction.identityShapes M X) (initialShapes M X)
    (compose (tailRead M X) tail) (compose (initialRead M X) initial) (agreement M X tail initial same))).trans
    (congrArg (fun t => compose t initial) (initialChart_read M X))

end
end SyntacticCwF.Hammock.MovingCutUnitShapes
