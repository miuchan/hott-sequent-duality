import CubicalSignatureNativeTransportChainComma
import CubicalSignatureStrictTransportRowCommaChart
import CubicalSignatureOrdinalDiagramFirstEdge

namespace NatCubical.Glue.Sections.SignatureNativeOrdinalTransportComma

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativeVaryingReedySpans (JointSpan transport)
open SignatureNativeMarkedTransportRowLifts (earlierSpan earlierMarks)
open SignatureMarkedRowCartesianLifts (baseArrow baseArrow_heq objectRead transformation_ext)
open SignatureOrdinalDiagramFirstEdge (suffix firstStep firstEdge prepend)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Inverse)
open GuardedCarrierReflection RoofNerves
open SignatureSimplicialFibrantReduction (nativeRealization)
open SignatureCocycleNerveInitiality (constant)
open SyntacticCwF.Hammock.ForwardArrays (ofNerve)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} {ends : Bool → Endpoint S}

private abbrev lines := SignatureNativePrefixCodeLineModels.category ends
private abbrev spans := SignatureNativeVaryingReedySpans.category ends
private abbrev F := transport ends
private abbrev p := earlierSpan ends
private abbrev q := (F (ends := ends)).comp (p (ends := ends))

private abbrev Row {n : Nat} (d : Nerve.Simplex (spans (ends := ends)) n) :=
  SignatureStrictTransportRowCommaChart.category p F d

private theorem object_ext {n : Nat} {d : Nerve.Simplex (spans (ends := ends)) n} {X Y : (Row d).Obj}
    (diagram : X.diagram = Y.diagram)
    (route : ∀ i, HEq (X.route.component i) (Y.route.component i)) : X = Y := by
  cases X
  cases Y
  cases diagram
  have same := transformation_ext (fun i => eq_of_heq (route i))
  cases same
  rfl

private theorem move_heq {n : Nat} {d : Nerve.Simplex (spans (ends := ends)) n}
    {X Y X' Y' : (Row d).Obj} (left : X = X') (right : Y = Y')
    {f : (Row d).Hom X Y} {g : (Row d).Hom X' Y'}
    (same : ∀ i, HEq (f.diagram.component i) (g.diagram.component i)) : HEq f g := by
  cases left
  cases right
  exact heq_of_eq (SignatureStrictTransportRowCommaChart.Move.ext p F d (fun i => eq_of_heq (same i)))

section Zero

variable (d : Nerve.Simplex (spans (ends := ends)) 0)

private abbrev Terminal := SignatureNativeEarlierIdentityComma.category (d.obj 0)

private def atZero : Functor (Row d) (Terminal d) where
  obj X := ⟨⟨X.diagram.obj 0, objectRead q X.held 0⟩, ⟨X.route.component 0, X.routeOld 0⟩⟩
  map f := ⟨⟨f.diagram.component 0, SignatureStrictTransportRowCommaChart.moveOld p F d f 0⟩, Subtype.ext (f.route 0)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private abbrev single (X : (Terminal d).Obj) := constant (Nerve.ordinal 0) lines X.model.val

private def singleRoute (X : (Terminal d).Obj) :
    RoofLocalization.Transformation d ((single d X).comp F) :=
  SignatureOrdinalDiagramFirstEdge.transformation
    (fun i => Fin.cases (motive := fun j => spans.Hom (d.obj j) (F.obj ((single d X).obj j)))
      X.route.val (fun j => j.elim0) i)
    (fun i => i.elim0)

private def fromZero : Functor (Terminal d) (Row d) where
  obj X := ⟨single d X, SignatureOrdinalDiagramFirstEdge.diagrams_eq_zero _ _ X.model.property,
    singleRoute d X, fun i => by
      have z := Fin.fin_one_eq_zero i
      subst i
      exact X.route.property⟩
  map f := ⟨SignatureOrdinalDiagramFirstEdge.transformation (fun _ => f.val.val) (fun i => i.elim0),
    fun i => by
      have z := Fin.fin_one_eq_zero i
      subst i
      exact congrArg Subtype.val f.property⟩
  map_id _ := SignatureStrictTransportRowCommaChart.Move.ext p F d (fun _ => rfl)
  map_comp _ _ := SignatureStrictTransportRowCommaChart.Move.ext p F d (fun _ => rfl)

private theorem zero_roundtrip : (atZero d).comp (fromZero d) = Nerve.identity (Row d) := by
  have obj (X : (Row d).Obj) : ((atZero d).comp (fromZero d)).obj X = X := by
    refine object_ext (X := ((atZero d).comp (fromZero d)).obj X) (Y := X)
      (SignatureOrdinalDiagramFirstEdge.diagrams_eq_zero _ _ rfl) ?_
    intro i
    have z := Fin.fin_one_eq_zero i
    subst i
    rfl
  refine Functor.ext_pointwise obj (fun {X Y} f => move_heq (obj X) (obj Y) ?_)
  intro i
  have z := Fin.fin_one_eq_zero i
  subst i
  rfl

private def zeroPoint : Inverse (nativeRealization.roofPoint (Row d)) :=
  nativeRealization.retractPoint (SignatureNativeEarlierIdentityComma.realizedPoint (d.obj 0))
    (atZero d) (fromZero d) ((zero_roundtrip d).symm ▸ .refl _)

end Zero

section Successor

variable {n : Nat} (d : Nerve.Simplex (spans (ends := ends)) (n+1))
  (tailPoint : Inverse (nativeRealization.roofPoint (Row (suffix d))))

private def tailRoom : SignatureNativeTransportChainComma.Room ((suffix d).obj 0) where
  category := Row (suffix d)
  targets := ⟨fun X => X.diagram.obj 0, fun f => f.diagram.component 0, fun _ => rfl, fun _ _ => rfl⟩
  route X := X.route.component 0
  natural f := f.route 0
  held X := objectRead q X.held 0
  routeOld X := X.routeOld 0
  realizedPoint := tailPoint

private abbrev HeadTail := SignatureNativeTransportChainComma.firstCategory (firstEdge d) (tailRoom d tailPoint)

private def trim (X : (Row d).Obj) : (Row (suffix d)).Obj where
  diagram := suffix X.diagram
  held := congrArg (Nerve.restrict · (SignatureOrdinalDiagramFirstEdge.suffixShape n)) X.held
  route := Nerve.restrictTransformation X.route (SignatureOrdinalDiagramFirstEdge.suffixShape n)
  routeOld i := X.routeOld i.succ

private def trimMove {X Y : (Row d).Obj} (f : (Row d).Hom X Y) :
    (Row (suffix d)).Hom (trim d X) (trim d Y) where
  diagram := Nerve.restrictTransformation f.diagram (SignatureOrdinalDiagramFirstEdge.suffixShape n)
  route i := f.route i.succ

private def split : Functor (Row d) (HeadTail d tailPoint) where
  obj X := ⟨trim d X, ⟨X.diagram.obj 0, X.route.component 0, firstEdge X.diagram,
    (X.route.natural (firstStep n)).symm, objectRead q X.held 0, X.routeOld 0⟩⟩
  map f := ⟨trimMove d f, f.diagram.component 0, f.route 0, f.diagram.natural (firstStep n)⟩
  map_id _ := SignatureNativeOneTargetExtension.Move.ext _ _ rfl rfl
  map_comp _ _ := SignatureNativeOneTargetExtension.Move.ext _ _ rfl rfl

private abbrev assembled (X : (HeadTail d tailPoint).Obj) : Nerve.Simplex (lines (ends := ends)) (n+1) :=
  prepend X.factor.apex X.tail.diagram X.factor.leg

private theorem assembledFirst (X : (HeadTail d tailPoint).Obj) :
    firstEdge (assembled d tailPoint X) = X.factor.leg :=
  SignatureOrdinalDiagramFirstEdge.prepend_first _ _ _

private theorem assembledLater (X : (HeadTail d tailPoint).Obj) (j : Fin n) :
    (ofNerve (assembled d tailPoint X)).edge j.succ = (ofNerve X.tail.diagram).edge j :=
  SignatureOrdinalDiagramFirstEdge.prepend_later _ _ _ j

private theorem sameMap {first next : Nerve.Simplex P.models n} (same : first = next) {i j}
    (f : (Nerve.ordinal n).Hom i j) : HEq (first.map f) (next.map f) := by
  cases same
  rfl

private theorem assembled_held (X : (HeadTail d tailPoint).Obj) :
    (assembled d tailPoint X).comp q = d.comp p := by
  refine SignatureOrdinalDiagramFirstEdge.diagrams_ext ?_ ?_
  · intro i
    exact Fin.cases (motive := fun j => q.obj ((assembled d tailPoint X).obj j) = p.obj (d.obj j))
      X.factor.apexOld (fun j => objectRead q X.tail.held j) i
  · intro i
    refine Fin.cases (motive := fun j => HEq ((ofNerve ((assembled d tailPoint X).comp q)).edge j)
      ((ofNerve (d.comp p)).edge j)) ?_ ?_ i
    · change HEq (q.map (firstEdge (assembled d tailPoint X))) (p.map (firstEdge d))
      refine (heq_of_eq (congrArg q.map (SignatureOrdinalDiagramFirstEdge.prepend_first _ _ _))).trans ?_
      refine (baseArrow_heq q (X := X.factor.apex) (Y := X.tail.diagram.obj 0)
        X.factor.apexOld (objectRead q X.tail.held 0) X.factor.leg).trans ?_
      exact heq_of_eq (SignatureNativeTransportChainComma.prepend_legOld (firstEdge d) (tailRoom d tailPoint) X)
    · intro j
      change HEq (q.map ((ofNerve (assembled d tailPoint X)).edge j.succ)) ((ofNerve (d.comp p)).edge j.succ)
      refine (heq_of_eq (congrArg q.map (SignatureOrdinalDiagramFirstEdge.prepend_later _ _ _ j))).trans ?_
      exact sameMap X.tail.held (i := j.castSucc) (j := j.succ) ⟨Nat.le_succ _⟩

private def routeComponent (X : (HeadTail d tailPoint).Obj) (i : Fin (n+2)) :
    spans.Hom (d.obj i) (F.obj ((assembled d tailPoint X).obj i)) :=
  Fin.cases (motive := fun j => spans.Hom (d.obj j) (F.obj ((assembled d tailPoint X).obj j)))
    X.factor.route X.tail.route.component i

private def assembledRoute (X : (HeadTail d tailPoint).Obj) :
    RoofLocalization.Transformation d ((assembled d tailPoint X).comp F) :=
  SignatureOrdinalDiagramFirstEdge.transformation (routeComponent d tailPoint X) (fun i => by
    refine Fin.cases (motive := fun j => spans.thenDo ((ofNerve d).edge j)
      (routeComponent d tailPoint X j.succ) =
        spans.thenDo (routeComponent d tailPoint X j.castSucc)
          ((ofNerve ((assembled d tailPoint X).comp F)).edge j)) ?_ ?_ i
    · change spans.thenDo (firstEdge d) (X.tail.route.component 0) =
        spans.thenDo X.factor.route (F.map (firstEdge (assembled d tailPoint X)))
      exact X.factor.triangle.symm.trans (congrArg (fun leg => spans.thenDo X.factor.route (F.map leg))
        (assembledFirst d tailPoint X).symm)
    · intro j
      change spans.thenDo ((ofNerve (suffix d)).edge j) (X.tail.route.component j.succ) =
        spans.thenDo (X.tail.route.component j.castSucc) (F.map ((ofNerve (assembled d tailPoint X)).edge j.succ))
      exact (X.tail.route.natural (a := j.castSucc) (b := j.succ) ⟨Nat.le_succ _⟩).trans
        (congrArg (fun leg => spans.thenDo (X.tail.route.component j.castSucc) (F.map leg))
          (assembledLater d tailPoint X j).symm))

private def assembleObj (X : (HeadTail d tailPoint).Obj) : (Row d).Obj where
  diagram := assembled d tailPoint X
  held := assembled_held d tailPoint X
  route := assembledRoute d tailPoint X
  routeOld i := Fin.cases (motive := fun j =>
    baseArrow p (X := d.obj j) (Y := F.obj ((assembled d tailPoint X).obj j)) rfl
      (objectRead q (assembled_held d tailPoint X) j) ((assembledRoute d tailPoint X).component j) =
    P.models.id (p.obj (d.obj j))) X.factor.routeOld X.tail.routeOld i

private def moveComponent {X Y : (HeadTail d tailPoint).Obj} (f : (HeadTail d tailPoint).Hom X Y) (i : Fin (n+2)) :
    lines.Hom ((assembled d tailPoint X).obj i) ((assembled d tailPoint Y).obj i) :=
  Fin.cases (motive := fun j => lines.Hom ((assembled d tailPoint X).obj j) ((assembled d tailPoint Y).obj j))
    f.value f.tail.diagram.component i

private def assembleMove {X Y : (HeadTail d tailPoint).Obj} (f : (HeadTail d tailPoint).Hom X Y) :
    (Row d).Hom (assembleObj d tailPoint X) (assembleObj d tailPoint Y) where
  diagram := SignatureOrdinalDiagramFirstEdge.transformation (moveComponent d tailPoint f) (fun i => by
    refine Fin.cases (motive := fun j => lines.thenDo ((ofNerve (assembled d tailPoint X)).edge j)
      (moveComponent d tailPoint f j.succ) =
        lines.thenDo (moveComponent d tailPoint f j.castSucc)
          ((ofNerve (assembled d tailPoint Y)).edge j)) ?_ ?_ i
    · change lines.thenDo (firstEdge (assembled d tailPoint X)) (f.tail.diagram.component 0) =
        lines.thenDo f.value (firstEdge (assembled d tailPoint Y))
      exact (congrArg (fun leg => lines.thenDo leg (f.tail.diagram.component 0))
        (assembledFirst d tailPoint X)).trans
        (f.leg.trans (congrArg (lines.thenDo f.value)
          (assembledFirst d tailPoint Y).symm))
    · intro j
      change lines.thenDo ((ofNerve (assembled d tailPoint X)).edge j.succ) (f.tail.diagram.component j.succ) =
        lines.thenDo (f.tail.diagram.component j.castSucc) ((ofNerve (assembled d tailPoint Y)).edge j.succ)
      exact (congrArg (fun leg => lines.thenDo leg (f.tail.diagram.component j.succ))
        (assembledLater d tailPoint X j)).trans
        ((f.tail.diagram.natural (a := j.castSucc) (b := j.succ) ⟨Nat.le_succ _⟩).trans
          (congrArg (lines.thenDo (f.tail.diagram.component j.castSucc))
            (assembledLater d tailPoint Y j).symm)))
  route i := Fin.cases (motive := fun j =>
    spans.thenDo ((assembledRoute d tailPoint X).component j)
      (F.map (moveComponent d tailPoint f j)) =
    (assembledRoute d tailPoint Y).component j)
    f.route f.tail.route i

private def assemble : Functor (HeadTail d tailPoint) (Row d) where
  obj := assembleObj d tailPoint
  map := assembleMove d tailPoint
  map_id X := SignatureStrictTransportRowCommaChart.Move.ext p F d (fun i =>
    Fin.cases (motive := fun j => (assembleMove d tailPoint ((HeadTail d tailPoint).id X)).diagram.component j =
      lines.id ((assembled d tailPoint X).obj j)) rfl (fun _ => rfl) i)
  map_comp f g := SignatureStrictTransportRowCommaChart.Move.ext p F d (fun i =>
    Fin.cases (motive := fun j =>
      (assembleMove d tailPoint ((HeadTail d tailPoint).thenDo f g)).diagram.component j =
      lines.thenDo ((assembleMove d tailPoint f).diagram.component j) ((assembleMove d tailPoint g).diagram.component j))
      rfl (fun _ => rfl) i)

private theorem roundtrip : (split d tailPoint).comp (assemble d tailPoint) = Nerve.identity (Row d) := by
  have obj (X : (Row d).Obj) : ((split d tailPoint).comp (assemble d tailPoint)).obj X = X := by
    refine object_ext (X := ((split d tailPoint).comp (assemble d tailPoint)).obj X) (Y := X)
      (SignatureOrdinalDiagramFirstEdge.prepend_restore X.diagram) ?_
    intro i
    exact Fin.cases (motive := fun j => HEq
      ((((split d tailPoint).comp (assemble d tailPoint)).obj X).route.component j) (X.route.component j))
      HEq.rfl (fun _ => HEq.rfl) i
  refine Functor.ext_pointwise obj (fun {X Y} f => move_heq (obj X) (obj Y) ?_)
  intro i
  exact Fin.cases (motive := fun j => HEq ((((split d tailPoint).comp (assemble d tailPoint)).map f).diagram.component j)
    (f.diagram.component j)) HEq.rfl (fun _ => HEq.rfl) i

private def succPoint : Inverse (nativeRealization.roofPoint (Row d)) :=
  nativeRealization.retractPoint (SignatureNativeTransportChainComma.prepend (firstEdge d) (tailRoom d tailPoint)).realizedPoint
    (split d tailPoint) (assemble d tailPoint) ((roundtrip d tailPoint).symm ▸ .refl _)

end Successor

/-- The original strict classification-row transport comma over
each finite ordinal diagram has a contractible realized nerve.
Its horizontal arrows are arbitrary native varying span maps. -/
def realizedComma : {n : Nat} → (d : Nerve.Simplex (spans (ends := ends)) n) →
    Inverse (nativeRealization.roofPoint (SignatureStrictTransportRowCommaChart.actual p F
      (earlierMarks (P := P)) d)) :=
  fun d => nativeRealization.retractPoint (point d)
    (SignatureStrictTransportRowCommaChart.read p F _ d) (SignatureStrictTransportRowCommaChart.write p F _ d)
    ((SignatureStrictTransportRowCommaChart.read_write p F _ d).symm ▸ .refl _)
where
  point : {n : Nat} → (d : Nerve.Simplex (spans (ends := ends)) n) → Inverse (nativeRealization.roofPoint (Row d))
    | 0, d => zeroPoint d
    | _+1, d => succPoint d (point (suffix d))

end
end NatCubical.Glue.Sections.SignatureNativeOrdinalTransportComma
