import SyntacticCwFHammockAlternatingRawNames
import SyntacticCwFHammockPrefixFiltration
import CubicalSignatureSimplicialDiagramChartImages

namespace SyntacticCwF.Hammock.PrefixSuccessorCharts

open NatCubical.Glue.Sections
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Transformation)
open RoofNerves
open GuardedCarrierReflection.LocalizedEquivalence (compose)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialDiagramMapping (Diagram transformation_ext)
open SignatureSimplicialWeightSkeleta (restrictTo subobjectInclusion intoSubobject)
open SignatureSimplicialDiagramChartImages (image)
open SignatureSimplicialRepresentableBar (Simplex diagram)
open Word.FinalForward (before lastSign)
open AlternatingColumnIndices
open AlternatingBackwardBoundary (SignsAlternate alternating_iff_signs iterate_snoc draw_snoc backward_signs)

universe u
noncomputable section

/-- A new chart of width `width + 1` is specified by its earlier
    written signs and its final backward column. -/
def History (width : Nat) :=
  {signs : List Direction // signs.length = width ∧ SignsAlternate (signs ++ [Direction.backward])}

variable {C : SortCategory.{u,u}} (M : Marking C) (X : C.Obj)

abbrev weight := RepresentableWeight.weight M X
abbrev stage (width : Nat) := restrictTo (weight M X) (PrefixFiltration.shapes M X width)
abbrev ambient (width : Nat) := intoSubobject (weight M X) (PrefixFiltration.shapes M X width)

def prior (width : Nat) : Transformation (stage M X width) (stage M X (width+1)) :=
  subobjectInclusion (weight M X) fun _ bound => Nat.le_trans bound (Nat.le_succ width)

variable {width : Nat}

abbrev chartIndex (h : History width) := extend M (signedIndex M X h.val) .backward
abbrev chartDrawing (h : History width) := extendDrawing M (signedIndex M X h.val) X (signedDrawing M X h.val) .backward
abbrev chart (h : History width) := diagram (chartIndex M X h).domains
abbrev renderChart (h : History width) := render M (chartIndex M X h) X (chartDrawing M X h)

abbrev rawWord (h : History width) {n : Nat} (q : Nerve.Simplex (chartIndex M X h).sorts n) :=
  (chartDrawing M X h).word q

abbrev ChartName (h : History width) (Y : C.Obj) (n : Nat) :=
  Simplex (chartIndex M X h).domains Y n

private theorem lastSign_list {E : SortCategory.{u,u}} {N : Marking E} {A B : E.Obj}
    (word : Word N A B) : lastSign word = (FixedShapes.wordSigns word).getLast? := by
  induction word with
  | nil => rfl
  | cons d f tail ih =>
    change (lastSign tail).orElse _ = (d :: FixedShapes.wordSigns tail).getLast?
    rw [ih, List.getLast?_cons]
    cases (FixedShapes.wordSigns tail).getLast? <;> rfl

private theorem history_of_new {n : Nat} (g : RepresentableDegrees.Generator M X n)
    (size : (before g).length = width+1) :
    ∃ h : History width, FixedShapes.wordSigns (before g) = h.val ++ [Direction.backward] := by
  let signs := FixedShapes.wordSigns (before g)
  have signLength : signs.length = width+1 := (FixedShapes.wordSigns_length _).trans size
  have notEmpty : signs.getLast? ≠ none := by
    intro absent
    have empty := List.getLast?_eq_none_iff.mp absent
    exact Nat.noConfusion ((congrArg List.length empty).symm.trans signLength)
  have notForward : signs.getLast? ≠ some .forward := fun atEnd =>
    g.2.property ((lastSign_list _).trans atEnd)
  have atBack : signs.getLast? = some .backward := by
    cases named : signs.getLast? with
    | none => exact False.elim (notEmpty named)
    | some d =>
      cases d with
      | forward => exact False.elim (notForward named)
      | backward => rfl
  obtain ⟨earlier, same⟩ := List.getLast?_eq_some_iff.mp atBack
  have length : earlier.length = width := Nat.succ.inj
    (List.length_append.symm.trans ((congrArg List.length same).symm.trans signLength))
  have alternates := (alternating_iff_signs (before g)).mp ((Word.isReduced_iff _).mp g.2.val.property).1
  exact ⟨⟨earlier, length, same ▸ alternates⟩, same⟩

private theorem chartLast (h : History width) {n : Nat} (q : Nerve.Simplex (chartIndex M X h).sorts n) :
    lastSign (rawWord M X h q) ≠ some .forward := by
  have named := (lastSign_list (rawWord M X h q)).trans
    ((congrArg List.getLast? (backward_signs M X h.val q)).trans
      (List.getLast?_eq_some_iff.mpr ⟨h.val, rfl⟩))
  rw [named]
  decide

private theorem chartOnto (h : History width) {Y : C.Obj} {n : Nat} (w : Grade M n X Y)
    (reads : FixedShapes.wordSigns (before (RepresentableDegrees.read M X w).1) =
      h.val ++ [Direction.backward]) :
    ∃ x : ChartName M X h Y n, ((renderChart M X h).component Y).apply x = w := by
  have transfer {P Q : Index M} {D : Drawing M P X} {E : Drawing M Q X}
      (same : P = Q) (drawings : HEq D E) :
      (∃ x : Simplex P.domains Y n, ((render M P X D).component Y).apply x = w) →
      ∃ x : Simplex Q.domains Y n, ((render M Q X E).component Y).apply x = w := by
    cases same
    cases drawings
    exact id
  obtain ⟨x, _, _, exactRender⟩ := AlternatingRawNames.ambient_onto M X (h.val ++ [Direction.backward]) w reads
  exact transfer (iterate_snoc M (origin M X) h.val .backward)
    (draw_snoc M (originDrawing M X) h.val .backward) ⟨x, exactRender⟩

private theorem chartInjective (h : History width) {Y : C.Obj} {n : Nat}
    {a b : ChartName M X h Y n} (aNormal : (rawWord M X h a.1).IsReduced)
    (bNormal : (rawWord M X h b.1).IsReduced)
    (same : ((renderChart M X h).component Y).apply a = ((renderChart M X h).component Y).apply b) : a = b := by
  let Valid (P : Index M) (D : Drawing M P X) := ∀ {x y : Simplex P.domains Y n},
    (D.word x.1).IsReduced → (D.word y.1).IsReduced →
    lastSign (D.word x.1) ≠ some .forward → lastSign (D.word y.1) ≠ some .forward →
    ((render M P X D).component Y).apply x = ((render M P X D).component Y).apply y → x = y
  have transfer {P Q : Index M} {D : Drawing M P X} {E : Drawing M Q X}
      (same : P = Q) (drawings : HEq D E) : Valid P D → Valid Q E := by
    cases same
    cases drawings
    exact id
  have applied : Valid (chartIndex M X h) (chartDrawing M X h) :=
    transfer (iterate_snoc M (origin M X) h.val .backward)
      (draw_snoc M (originDrawing M X) h.val .backward)
      (fun p q => AlternatingRawNames.ambient_injective_of_reduced M X (h.val ++ [Direction.backward]) p q)
  exact applied aNormal bNormal (chartLast M X h a.1) (chartLast M X h b.1) same

/-- Outside the lower width the chart is genuine. Its entire image
    and its raw boundary may still meet the earlier stage. -/
structure Routes (width : Nat) where
  newChart : ∀ h : History width, Transformation (chart M X h) (stage M X (width+1))
  reads : ∀ h, compose (newChart h) (ambient M X (width+1)) =
    compose (renderChart M X h) (RepresentableWeight.comparison M X)
  unit_old : ∀ h (Y : C.Obj) {n : Nat} (a : ChartName M X h Y n),
    (rawWord M X h a.1).HasUnit →
      (PrefixFiltration.shapes M X width).holds (((newChart h).component Y).apply a).val.1

variable (routes : Routes M X width)

def source : Option (History width) → Diagram.{u,u} C
  | none => stage M X width
  | some h => chart M X h

def route : (i : Option (History width)) → Transformation (source M X i) (stage M X (width+1))
  | none => prior M X width
  | some h => routes.newChart h

private theorem routeValue {n : Nat} (Y : C.Obj) (h : History width) (x : ChartName M X h Y n) :
    (((routes.newChart h).component Y).apply x).val =
      RepresentableDegrees.read M X (((renderChart M X h).component Y).apply x) :=
  congrArg (fun t => (t.component Y).apply x) (routes.reads h)

/-- The old width and all genuine new charts cover the actual next
    bounded weight, in each degree and for every represented arrow. -/
theorem cover {Y : C.Obj} {n : Nat} (x : ((stage M X (width+1)).obj Y).grade n) :
    ∃ i, ∃ a : ((source M X i).obj Y).grade n, ((route M X routes i).component Y).apply a = x := by
  by_cases old : (PrefixFiltration.shapes M X width).holds x.val.1
  · exact ⟨none, ⟨x.val, old⟩, Subtype.ext rfl⟩
  · have upper : (before x.val.1).length ≤ width+1 := x.property
    have atWidth : (before x.val.1).length = width+1 := Nat.le_antisymm upper (Nat.lt_of_not_le old)
    obtain ⟨h, written⟩ := history_of_new M X x.val.1 atWidth
    let w := RepresentableDegrees.write M X x.val
    have reads : RepresentableDegrees.read M X w = x.val := RepresentableDegrees.read_write M X x.val
    have changed := (congrArg (fun q => FixedShapes.wordSigns (before q.1)) reads).trans written
    obtain ⟨a, exactRender⟩ := chartOnto M X h w changed
    exact ⟨some h, a, Subtype.ext ((routeValue M X routes Y h a).trans
      ((congrArg (RepresentableDegrees.read M X) exactRender).trans reads))⟩

private theorem freshNormal {Y : C.Obj} {n : Nat} (h : History width) (a : ChartName M X h Y n)
    (fresh : ¬ (PrefixFiltration.shapes M X width).holds (((routes.newChart h).component Y).apply a).val.1) :
    (rawWord M X h a.1).IsReduced :=
  (Word.isReduced_iff _).mpr ⟨(alternating_iff_signs _).mpr ((backward_signs M X h.val a.1).symm ▸ h.property.2),
    fun unit => fresh (routes.unit_old h Y a unit)⟩

private theorem freshSigns {Y : C.Obj} {n : Nat} (h : History width) (a : ChartName M X h Y n)
    (normal : (rawWord M X h a.1).IsReduced) :
    FixedShapes.wordSigns (before (((routes.newChart h).component Y).apply a).val.1) =
      h.val ++ [Direction.backward] := by
  let g : RepresentableDegrees.Generator M X n :=
    ⟨column M (chartIndex M X h) a.1, ⟨⟨rawWord M X h a.1, normal⟩, chartLast M X h a.1⟩⟩
  have reads : (((routes.newChart h).component Y).apply a).val = ⟨g, a.2⟩ :=
    (routeValue M X routes Y h a).trans (RepresentableDegrees.read_write M X ⟨g, a.2⟩)
  exact (congrArg (fun q => FixedShapes.wordSigns (before q.1)) reads).trans (backward_signs M X h.val a.1)

private theorem renderEq {Y : C.Obj} {n : Nat} {a b : Grade M n X Y}
    (reads : RepresentableDegrees.read M X a = RepresentableDegrees.read M X b) : a = b :=
  (RepresentableDegrees.write_read M X a).symm.trans
    ((congrArg (RepresentableDegrees.write M X) reads).trans (RepresentableDegrees.write_read M X b))

/-- Over a genuinely new point the signed history and the complete
    chart name are both unique. -/
theorem new_overlap {Y : C.Obj} {n : Nat} (h j : History width)
    (a : ChartName M X h Y n) (b : ChartName M X j Y n)
    (same : ((routes.newChart h).component Y).apply a = ((routes.newChart j).component Y).apply b)
    (fresh : ¬ (PrefixFiltration.shapes M X width).holds (((routes.newChart h).component Y).apply a).val.1) :
    (⟨h, a⟩ : Σ h : History width, ChartName M X h Y n) = ⟨j, b⟩ := by
  have aNormal := freshNormal M X routes h a fresh
  have bNormal := freshNormal M X routes j b (same ▸ fresh)
  have shapeEq := congrArg (fun q => FixedShapes.wordSigns (before q.val.1)) same
  have signEq := (freshSigns M X routes h a aNormal).symm.trans
    (shapeEq.trans (freshSigns M X routes j b bNormal))
  have histories : h = j := Subtype.ext (List.append_cancel_right signEq)
  subst j
  have reads := (routeValue M X routes Y h a).symm.trans
    ((congrArg Subtype.val same).trans (routeValue M X routes Y h b))
  exact Sigma.ext rfl (heq_of_eq (chartInjective M X h aNormal bNormal (renderEq M X reads)))

private abbrev imageSource (i : ULift.{u} (Option (History width))) := source M X i.down

private def imageRoute (i : ULift.{u} (Option (History width))) :
    Transformation (imageSource M X i) (stage M X (width+1)) :=
  route M X routes i.down

/-- Every successor point is a literal chart image. -/
private def covered : Transformation (stage M X (width+1)) (image (imageRoute M X routes)) where
  component _ := ⟨fun x => ⟨x, by
    obtain ⟨i, a, same⟩ := cover M X routes x
    exact ⟨⟨i⟩, a, same⟩⟩, fun _ _ => rfl⟩
  natural _ := rfl

/-- Strict transformations from the successor are determined by
    their restrictions to the old width and all new charts. -/
theorem ext {F : Diagram.{u,u} C} {f g : Transformation (stage M X (width+1)) F}
    (same : ∀ i, compose (route M X routes i) f = compose (route M X routes i) g) :
    f = g := by
  apply transformation_ext
  intro Y
  apply Simplicial.Map.ext
  intro n x
  obtain ⟨i, a, rfl⟩ := cover M X routes x
  exact congrArg (fun t => (t.component Y).apply a) (same i)

variable {F : Diagram.{u,u} C} (lower : Transformation (stage M X width) F)
  (lifted : ∀ h : History width, Transformation (chart M X h) F)

/-- New chart values above old names must agree with their old
    assignments, with the entire represented right arrow fixed. -/
abbrev BoundaryAgreement :=
  ∀ (h : History width) (Y : C.Obj) {n : Nat} (x : ChartName M X h Y n)
    (old : (PrefixFiltration.shapes M X width).holds (((routes.newChart h).component Y).apply x).val.1),
    ((lifted h).component Y).apply x =
      (lower.component Y).apply ⟨(((routes.newChart h).component Y).apply x).val, old⟩

def choice : (i : Option (History width)) → Transformation (source M X i) F
  | none => lower
  | some h => lifted h

private def imageChoice (i : ULift.{u} (Option (History width))) :
    Transformation (imageSource M X i) F := choice M X lower lifted i.down

variable (boundary : BoundaryAgreement M X routes lower lifted)

include boundary in
private theorem overlap (Y : C.Obj) {n : Nat} (i j : Option (History width))
    (a : ((source M X i).obj Y).grade n) (b : ((source M X j).obj Y).grade n)
    (same : ((route M X routes i).component Y).apply a = ((route M X routes j).component Y).apply b) :
    ((choice M X lower lifted i).component Y).apply a = ((choice M X lower lifted j).component Y).apply b := by
  have underlying := congrArg (fun z : ((stage M X (width+1)).obj Y).grade n => z.val) same
  cases i with
  | none =>
    cases j with
    | none =>
      exact congrArg (lower.component Y).apply (Subtype.ext underlying)
    | some h =>
      have old : (PrefixFiltration.shapes M X width).holds (((routes.newChart h).component Y).apply b).val.1 :=
        congrArg (fun z => z.val.1) same ▸ a.property
      exact (congrArg (lower.component Y).apply (Subtype.ext underlying)).trans
        (boundary h Y b old).symm
  | some h =>
    cases j with
    | none =>
      have old : (PrefixFiltration.shapes M X width).holds (((routes.newChart h).component Y).apply a).val.1 :=
        (congrArg (fun z => z.val.1) same).symm ▸ b.property
      exact (boundary h Y a old).trans
        (congrArg (lower.component Y).apply (Subtype.ext underlying))
    | some j =>
      by_cases old : (PrefixFiltration.shapes M X width).holds (((routes.newChart h).component Y).apply a).val.1
      · have old' : (PrefixFiltration.shapes M X width).holds (((routes.newChart j).component Y).apply b).val.1 :=
          congrArg (fun z => z.val.1) same ▸ old
        exact (boundary h Y a old).trans
          ((congrArg (lower.component Y).apply (Subtype.ext underlying)).trans
            (boundary j Y b old').symm)
      · exact congrArg (fun z : Σ h : History width, ChartName M X h Y n =>
          ((lifted z.1).component Y).apply z.2) (new_overlap M X routes h j a b same old)

include boundary in
private theorem imageAgree :
    SignatureSimplicialDiagramChartImages.Agree (imageRoute M X routes) (imageChoice M X lower lifted) :=
  fun Y {_} i j a b => overlap M X routes lower lifted boundary Y i.down j.down a b

/-- Assemble strictly compatible old and new charts on the whole
    next stage of the actual original weight. -/
def glue : Transformation (stage M X (width+1)) F :=
  compose (covered M X routes) (SignatureSimplicialDiagramChartImages.glue (imageRoute M X routes)
    (imageChoice M X lower lifted) (imageAgree M X routes lower lifted boundary))

theorem glue_reads (i : Option (History width)) :
    compose (route M X routes i) (glue M X routes lower lifted boundary) = choice M X lower lifted i :=
  SignatureSimplicialDiagramChartImages.glue_reads (imageRoute M X routes)
    (imageChoice M X lower lifted) (imageAgree M X routes lower lifted boundary) ⟨i⟩

theorem glue_prior : compose (prior M X width) (glue M X routes lower lifted boundary) = lower :=
  glue_reads M X routes lower lifted boundary none

theorem glue_new (h : History width) :
    compose (routes.newChart h) (glue M X routes lower lifted boundary) = lifted h :=
  glue_reads M X routes lower lifted boundary (some h)

/-- If each local map has the required target projection then the
    glued map has exactly that projection on the ambient successor. -/
theorem glue_over {G : Diagram.{u,u} C} (project : Transformation F G)
    (target : Transformation (stage M X (width+1)) G)
    (priorOver : compose lower project = compose (prior M X width) target)
    (newOver : ∀ h, compose (lifted h) project = compose (routes.newChart h) target) :
    compose (glue M X routes lower lifted boundary) project = target := by
  apply ext M X routes
  intro i
  change compose (compose (route M X routes i) (glue M X routes lower lifted boundary)) project = _
  rw [glue_reads M X routes lower lifted boundary i]
  cases i with
  | none => exact priorOver
  | some h => exact newOver h

end
end SyntacticCwF.Hammock.PrefixSuccessorCharts
