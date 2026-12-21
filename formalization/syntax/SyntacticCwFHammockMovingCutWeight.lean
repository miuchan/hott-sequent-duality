import SyntacticCwFHammockMovingCutFixedShape

namespace SyntacticCwF.Hammock.MovingCutWeight

open NatCubical.Glue.Sections
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Transformation)
open RoofNerves
open GuardedCarrierReflection.LocalizedEquivalence (compose reverse)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialDiagramMapping (Diagram transformation_ext)
open SignatureSimplicialRepresentableBar (Simplex)
open SignatureSimplicialRepresentableBar renaming representable → homDiagram
open SignatureSimplicialRepresentableWeight (space)
open SignatureSimplicialBoundaryProduct (Subobject)
open SignatureSimplicialWeightSkeleta (restrictTo intoSubobject lastSource subobjectInclusion)
open MovingCutDiagram (cospans cospanBar apexDomains toHammock includeIdentity includeInitialIdentity cutRead includeIdentity_hammock includeInitialIdentity_hammock)
open MovingCutCollisions (chart image intoImage includeImage)

universe u
noncomputable section

variable {C : SortCategory.{u,u}} (M : Marking C) (X : C.Obj)

abbrev weight := RepresentableWeight.weight M X
private abbrev Name (Y : C.Obj) (n : Nat) := Simplex (apexDomains M X) Y n
abbrev home {n : Nat} (chain : Nerve.Simplex (cospans M X) n) := (apexDomains M X).obj (chain.obj (Fin.last n))
abbrev head {n : Nat} (chain : Nerve.Simplex (cospans M X) n) :=
  chart M X (⟨chain, C.id (home M X chain)⟩ : Name M X (home M X chain) n)

abbrev GenuineFront {n : Nat} (chain : Nerve.Simplex (cospans M X) n) :=
  ¬ Edge.IsUnit (M := Column.marking M n) (d := .forward) (head M X chain).initial
abbrev GenuineBack {n : Nat} (chain : Nerve.Simplex (cospans M X) n) := ¬ (head M X chain).roof.back.IsUnit

/-- Keep the actual original moving F--B prefix when both columns
    survive, including its own represented tip. -/
def genuinePrefix {n : Nat} (chain : Nerve.Simplex (cospans M X) n)
    (front : GenuineFront M X chain) (back : GenuineBack M X chain) : (weight M X).shapes.grade n :=
  let f := (head M X chain).initial
  let b := (head M X chain).roof.back
  let tail := Word.cons .backward b (.nil _)
  ⟨(head M X chain).roof.apex, ⟨⟨.cons .forward f tail,
    (Word.cons_reduced (d := .forward) f tail).mpr
      ⟨front, fun impossible => Direction.noConfusion impossible,
        (Word.cons_reduced (d := .backward) b (.nil _)).mpr ⟨back, trivial, Word.nil_reduced _⟩⟩⟩,
    fun impossible => by
      change some Direction.backward = some Direction.forward at impossible
      exact Direction.noConfusion (Option.some.inj impossible)⟩⟩

/-- The named image has either the original short prefix or two
    genuine, possibly moving, F--B columns. The last original arrow
    is not part of this predicate. -/
def retained {n : Nat} (q : (weight M X).shapes.grade n) : Prop :=
  (MarkedRoofDiagram.shortShapes M X).holds q ∨
    ∃ (chain : Nerve.Simplex (cospans M X) n) (front : GenuineFront M X chain) (back : GenuineBack M X chain),
      genuinePrefix M X chain front back = q

private theorem genuine_reads {Y : C.Obj} {n : Nat} (s : Name M X Y n)
    (front : GenuineFront M X s.1) (back : GenuineBack M X s.1) :
    ((toHammock M X).component Y).apply s = RepresentableDegrees.write M X ⟨genuinePrefix M X s.1 front back, s.2⟩ := rfl

private theorem retained_of_short {Y : C.Obj} {n : Nat} (s : Simplex (MarkedRoofDiagram.domains M X) Y n) :
    retained M X (RepresentableDegrees.read M X (((MarkedRoofDiagram.toHammock M X).component Y).apply s)).1 :=
  Or.inl ⟨s.1, (congrArg Sigma.fst (MarkedRoofDiagram.toHammock_read M X s)).symm⟩

/-- Every actual moving cospan word reads a retained represented
    shape, including both literal unit cases. -/
theorem retained_of_name {Y : C.Obj} {n : Nat} (s : Name M X Y n) :
    retained M X (RepresentableDegrees.read M X (((toHammock M X).component Y).apply s)).1 := by
  classical
  by_cases back : (chart M X s).roof.back.IsUnit
  · obtain ⟨t, rfl⟩ := MovingCutCollisions.tail_of_unit M X s back
    let value := ((cutRead M X).component Y).apply t
    let short := ((MarkedRoofDiagram.graph M X).component Y).apply value
    have reads := (congrArg (fun m => (m.component Y).apply t) (includeIdentity_hammock M X)).trans
      ((congrArg (fun m => (m.component Y).apply value) (MarkedRoofDiagram.toHammock_graph M X)).symm)
    exact (congrArg (fun w => (RepresentableDegrees.read M X w).1) reads).symm ▸ retained_of_short M X short
  by_cases front : Edge.IsUnit (M := Column.marking M n) (d := .forward) (chart M X s).initial
  · obtain ⟨t, rfl⟩ := MovingCutCollisions.initial_of_unit M X s front
    have reads := congrArg (fun m => (m.component Y).apply t) (includeInitialIdentity_hammock M X)
    exact (congrArg (fun w => (RepresentableDegrees.read M X w).1) reads).symm ▸ retained_of_short M X t
  · exact Or.inr ⟨s.1, front, back, (congrArg Sigma.fst
      ((congrArg (RepresentableDegrees.read M X) (genuine_reads M X s front back)).trans (RepresentableDegrees.read_write M X _))).symm⟩

/-- An original retained indexing shape represents every original
    appended arrow, not only its generating identity arrow. -/
theorem write_retained {Y : C.Obj} {n : Nat} (x : RepresentableDegrees.Names M X Y n) (member : retained M X x.1) :
    ∃ s : Name M X Y n, ((toHammock M X).component Y).apply s = RepresentableDegrees.write M X x := by
  obtain ⟨q, f⟩ := x
  obtain short | ⟨chain, front, back, same⟩ := member
  · obtain ⟨chain, same⟩ := short
    change MarkedRoofDiagram.roofPrefix M X chain = q at same
    subst q
    let s : Simplex (MarkedRoofDiagram.domains M X) Y n := ⟨chain, f⟩
    exact ⟨((includeInitialIdentity M X).component Y).apply s,
      (congrArg (fun m => (m.component Y).apply s) (includeInitialIdentity_hammock M X)).trans
        ((RepresentableDegrees.write_read M X _).symm.trans (congrArg (RepresentableDegrees.write M X) (MarkedRoofDiagram.toHammock_read M X s)))⟩
  · change genuinePrefix M X chain front back = q at same
    subst q
    exact ⟨⟨chain, f⟩, genuine_reads M X ⟨chain, f⟩ front back⟩

/-- Every retained actual prefix has no more than the two
    genuine moving columns before the last forward arrow. -/
theorem length_bound {n : Nat} {q : (weight M X).shapes.grade n} (member : retained M X q) :
    (Word.FinalForward.before q).length ≤ 2 := by
  obtain short | ⟨chain, front, back, rfl⟩ := member
  · exact Nat.le_trans ((MarkedRoofDiagram.shortShapes_iff_length M X q).mp short) (by decide)
  · exact Nat.le_refl 2

/-- The moving reduced image determines a shape subobject of the
    actual original hammock weight, with its last-source change. -/
def shapes : Subobject (weight M X).shapes where
  holds := retained M X
  restrict {m n} a q h := by
    let home := lastSource (weight M X) q
    let named : RepresentableDegrees.Names M X home n := ⟨q, C.id home⟩
    obtain ⟨s, same⟩ := write_retained M X named h
    let render := (toHammock M X).component home
    let chart := (RepresentableWeight.comparison M X).component home
    have master : chart.apply (render.apply s) = named :=
      (congrArg chart.apply same).trans (RepresentableDegrees.read_write M X named)
    have afterRestriction :
        chart.apply (render.apply (((cospanBar M X).obj home).restrict a s)) = (space (weight M X) home).restrict a named :=
      (congrArg chart.apply (render.natural a s)).trans
        ((chart.natural a (render.apply s)).trans (congrArg ((space (weight M X) home).restrict a) master))
    change retained M X ((space (weight M X) home).restrict a named).1
    exact (congrArg Sigma.fst afterRestriction) ▸ retained_of_name M X (((cospanBar M X).obj home).restrict a s)

abbrev subdiagram := restrictTo (weight M X) (shapes M X)
private abbrev unchart := reverse (RepresentableWeight.comparison M X) (RepresentableWeight.chartInverse M X)

/-- Read a retained weighted name in the literal original moving
    reduced image, with the original appended arrow preserved. -/
def fromWeight : Transformation (subdiagram M X) (image M X) where
  component Y := ⟨fun x => ⟨((unchart M X).component Y).apply x.val, by
      obtain ⟨s, reads⟩ := write_retained M X x.val x.property
      exact ⟨PUnit.unit, s, reads⟩⟩,
    fun a x => Subtype.ext (((unchart M X).component Y).natural a x.val)⟩
  natural f := Simplicial.Map.ext fun x =>
    Subtype.ext (congrArg (fun t => t.apply x.val) ((unchart M X).natural f))

/-- Recover the represented prefix and original last arrow of a
    moving reduced word, together with its retained shape. -/
def toWeight : Transformation (image M X) (subdiagram M X) where
  component Y := ⟨fun x => ⟨((RepresentableWeight.comparison M X).component Y).apply x.val, by
      obtain ⟨_, s, same⟩ := x.property
      change retained M X (RepresentableDegrees.read M X x.val).1
      exact (congrArg (fun w => (RepresentableDegrees.read M X w).1) same) ▸ retained_of_name M X s⟩,
    fun a x => Subtype.ext (((RepresentableWeight.comparison M X).component Y).natural a x.val)⟩
  natural f := Simplicial.Map.ext fun x =>
    Subtype.ext (congrArg (fun t => t.apply x.val) ((RepresentableWeight.comparison M X).natural f))

theorem fromWeight_reads : compose (fromWeight M X) (includeImage M X) = compose (intoSubobject (weight M X) (shapes M X)) (unchart M X) := rfl

theorem toWeight_reads : compose (toWeight M X) (intoSubobject (weight M X) (shapes M X)) =
    compose (includeImage M X) (RepresentableWeight.comparison M X) := rfl

theorem fromWeight_toWeight : compose (fromWeight M X) (toWeight M X) = ⟨fun _ => Simplicial.Map.identity _, fun _ => rfl⟩ :=
  transformation_ext fun Y => Simplicial.Map.ext fun x => Subtype.ext
    (congrArg (fun m => m.apply x.val) (RepresentableWeight.chartInverse M X Y).inv_forward)

theorem toWeight_fromWeight : compose (toWeight M X) (fromWeight M X) = ⟨fun _ => Simplicial.Map.identity _, fun _ => rfl⟩ :=
  transformation_ext fun Y => Simplicial.Map.ext fun x => Subtype.ext
    (congrArg (fun m => m.apply x.val) (RepresentableWeight.chartInverse M X Y).forward_inv)


/-- The original short roofs are included in the full moving image
    via the literal initial identity chart. -/
abbrev shortInImage := compose (includeInitialIdentity M X) (intoImage M X)

abbrev shortInWeight := compose (shortInImage M X) (toWeight M X)

abbrev graphInImage := compose (MarkedRoofDiagram.graph M X) (shortInImage M X)
abbrev graphInWeight := compose (graphInImage M X) (toWeight M X)

/-- Reading the retained short names gives the actual old short
    chart included in the moving image. -/
theorem fromWeight_short : compose (shortInWeight M X) (fromWeight M X) = shortInImage M X :=
  congrArg (compose (shortInImage M X)) (toWeight_fromWeight M X)

theorem fromWeight_graph : compose (graphInWeight M X) (fromWeight M X) = graphInImage M X :=
  congrArg (compose (graphInImage M X)) (toWeight_fromWeight M X)

/-- The original forward graph still names precisely the represented
    empty zero simplex inside the whole original weight. -/
theorem graph_reads : compose (graphInWeight M X) (intoSubobject (weight M X) (shapes M X)) =
    SignatureSimplicialWeightVertex.summand (weight M X) (RepresentableWeight.emptyGenerator M X 0) := by
  have first : compose (graphInWeight M X) (intoSubobject (weight M X) (shapes M X)) =
      compose (compose (MarkedRoofDiagram.graph M X) (compose (includeInitialIdentity M X) (toHammock M X)))
        (RepresentableWeight.comparison M X) :=
    congrArg (compose (graphInImage M X)) (toWeight_reads M X)
  exact first.trans ((congrArg (fun t => compose (compose (MarkedRoofDiagram.graph M X) t) (RepresentableWeight.comparison M X))
    (includeInitialIdentity_hammock M X)).trans ((congrArg (fun t => compose t (RepresentableWeight.comparison M X))
      (MarkedRoofDiagram.toHammock_graph M X)).trans (RepresentableWeight.graphReads M X)))

/-- Transport a strict lift over the literal image to the original
    represented weight, preserving its named receiving map exactly. -/
theorem fromWeight_over {F G : Diagram.{u,u} C} (lift : Transformation (image M X) F)
    (move : Transformation F G) (target : Transformation (DerivedRoofEntrance.hammockDiagram M X) G)
    (reads : compose lift move = compose (includeImage M X) target) :
    compose (compose (fromWeight M X) lift) move = compose (intoSubobject (weight M X) (shapes M X))
      (compose (unchart M X) target) :=
  (congrArg (compose (fromWeight M X)) reads).trans (congrArg (fun t => compose t target) (fromWeight_reads M X))

/-- The previous fixed-forward union embeds into the enlarged
    moving image without modifying the actual reduced words. -/
def oldImage : Transformation (ForwardRoofCharts.extended M X) (image M X) where
  component Y := ⟨fun x => ⟨x.val, by
      obtain ⟨i, name, same⟩ := x.property
      cases i with
      | short =>
        exact ⟨PUnit.unit, ((includeInitialIdentity M X).component Y).apply name,
          (congrArg (fun t => (t.component Y).apply name) (includeInitialIdentity_hammock M X)).trans same⟩
      | prefixed U f nonunit =>
        exact ⟨PUnit.unit, ((MovingCutFixedShape.includeFixed M X f).component Y).apply name,
          (congrArg (fun t => (t.component Y).apply name) (MovingCutFixedShape.route_reads M X f nonunit)).trans same⟩⟩,
    fun _ _ => Subtype.ext rfl⟩
  natural _ := Simplicial.Map.ext fun _ => Subtype.ext rfl

theorem oldImage_reads : compose (oldImage M X) (includeImage M X) = ForwardRoofCharts.includeExtended M X := rfl

/-- Every previously retained fixed-forward prefix is also retained
    in the full moving chart. This probes the same represented source
    with its identity arrow and preserves the entire original shape. -/
theorem oldShapes_le {n : Nat} (q : (weight M X).shapes.grade n) (h : (ForwardRoofCharts.shapes M X).holds q) :
    (shapes M X).holds q := by
  let home := lastSource (weight M X) q
  let named : (space (weight M X) home).grade n := ⟨q, C.id home⟩
  let y := ((ForwardRoofCharts.fromWeight M X).component home).apply ⟨named, h⟩
  let moving := ((oldImage M X).component home).apply y
  obtain ⟨_, s, same⟩ := moving.property
  have exactArrow : ((toHammock M X).component home).apply s = RepresentableDegrees.write M X named := same
  have read := (congrArg (fun w => (RepresentableDegrees.read M X w).1) exactArrow).trans
    (congrArg Sigma.fst (RepresentableDegrees.read_write M X named))
  change retained M X q
  exact (congrArg (retained M X) read).mp (retained_of_name M X s)

abbrev oldInWeight : Transformation (restrictTo (weight M X) (ForwardRoofCharts.shapes M X)) (subdiagram M X) :=
  subobjectInclusion (weight M X) (oldShapes_le M X)

/-- Naming the old fixed-forward image via the enlarged weight gives
    exactly the same actual reduced word. -/
theorem fromWeight_old : compose (oldInWeight M X) (fromWeight M X) =
    compose (ForwardRoofCharts.fromWeight M X) (oldImage M X) :=
  transformation_ext fun _ => Simplicial.Map.ext fun _ => Subtype.ext rfl

end
end SyntacticCwF.Hammock.MovingCutWeight
