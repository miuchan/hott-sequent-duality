import CubicalSignatureMarkedRowFibreReduction
import CubicalSignatureRelativeQuillenOverRealization

namespace NatCubical.Glue.Sections.SignatureTerminalMarkedRow

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation Inverse)
open GuardedCarrierReflection RoofNerves
open SignatureMarkedRowCartesianLifts
  (Lift baseArrow baseArrow_comp objectRead marked_of_reads pullbackMarking rowProjection rowLift transformation_ext)
open SignatureMarkedRowFibreReduction (fibre)
open SignatureMarkedDiagramRows (Move)
open SignatureSimplicialRealization (Simplicial Realization)
open SignatureCocycleNerveInitiality (Contraction constant)
open SyntacticCwF.Hammock (Marking)
open SyntacticCwF.QuillenB (FibreObject FibreMove)

universe u v w
noncomputable section

variable {J C B : SortCategory.{u,u}} (p : Functor C B) (M : Marking B) (b : Functor J B) (last : J.Obj)

private abbrev Old := SignatureMarkedDiagramRows.category J M
private abbrev New := SignatureMarkedDiagramRows.category J (pullbackMarking p M)
private abbrev Q := rowProjection p M J
abbrev Rows := fibre (Q p M) b
abbrev Last := fibre p (b.obj last)

private theorem rowExt {X Y : Functor J C} {f g : Move J (pullbackMarking p M) X Y}
    (same : ∀ i, f.component i = g.component i) : f = g := by
  cases f with
  | mk f fm =>
    cases g with
    | mk g gm =>
      cases transformation_ext same
      rfl

private theorem oldExt {X Y : Functor J B} {f g : Move J M X Y}
    (same : ∀ i, f.component i = g.component i) : f = g := by
  cases f with
  | mk f fm =>
    cases g with
    | mk g gm =>
      have reads : f = g := by
        cases f with
        | mk f fprop =>
          cases g with
          | mk g gprop =>
            have eq : f = g := funext same
            cases eq
            rfl
      cases reads
      rfl

private theorem rowComponents {X Y : Functor J C} {U V : Functor J B} (left : X.comp p = U) (right : Y.comp p = V)
    (f : Move J (pullbackMarking p M) X Y) (g : Move J M U V) :
    baseArrow (Q p M) left right f = g ↔
      ∀ i, baseArrow p (objectRead p left i) (objectRead p right i) (f.component i) = g.component i := by
  cases left
  cases right
  exact ⟨fun eq i => congrArg (fun m => m.component i) eq, fun read => oldExt M read⟩

/-- Evaluation of a strict marked-row fibre at its literal last
    vertex. Both object names and the vertical identity base arrow
    are read from the actual row fibre. -/
def evaluation : Functor (Rows p M b) (Last p b last) where
  obj X := ⟨X.val.obj last, objectRead p X.property last⟩
  map {X Y} f := ⟨f.val.component last, ((rowComponents p M X.property Y.property f.val ((Old (M := M)).id b)).mp f.property) last⟩
  map_id _ := rfl
  map_comp _ _ := rfl

variable (toLast : ∀ i : J.Obj, J.Hom i last)
  (unique : ∀ {i : J.Obj} (f g : J.Hom i last), f = g)
  (marks : ∀ i : J.Obj, M.weak (b.map (toLast i)))

include unique in
private theorem terminalRelation {i j : J.Obj} (f : J.Hom i j) :
    B.thenDo (b.map f) (b.map (toLast j)) = b.map (toLast i) :=
  (b.map_comp f (toLast j)).symm.trans (congrArg b.map (unique _ _))

private abbrev atConst (x : (Last p b last).Obj) := constant J C x.val

private def retag {a c d : B.Obj} (read : c = d) (f : B.Hom a c) : B.Hom a d := read ▸ f

private theorem retagInverse {a c d : B.Obj} (eq : c = d) (f : B.Hom a d) :
    retag eq (retag eq.symm f) = f := by
  cases eq
  rfl

private theorem retagThen {a i c d : B.Obj} (eq : c = d) (f : B.Hom a i) (g : B.Hom i c) :
    retag eq (B.thenDo f g) = B.thenDo f (retag eq g) := by
  cases eq
  rfl

private theorem retagMarked {a c d : B.Obj} (eq : c = d) (f : B.Hom a c) (marked : M.weak f) :
    M.weak (retag eq f) := by
  cases eq
  exact marked

private theorem baseRetag {X Y : C.Obj} {a c d : B.Obj} (left : p.obj X = a) (right : p.obj Y = c)
    (eq : c = d) (f : C.Hom X Y) :
    baseArrow p left (right.trans eq) f = retag eq (baseArrow p left right f) := by
  cases eq
  rfl

/-- Each selected lift is needed over this actual arrow into the
    last vertex, named at the projection of its actual last object. -/
def terminalComponent (x : (Last p b last).Obj) (i : J.Obj) : B.Hom (b.obj i) (p.obj x.val) :=
  retag x.property.symm (b.map (toLast i))

/-- The marked projection from the original horizontal diagram to
    the constant diagram at the last object, using only its known
    marked terminal routes. -/
def terminalChange (x : (Last p b last).Obj) : Move J M b ((atConst p b last x).comp p) where
  toTransformation := ⟨terminalComponent p b last toLast x, fun {i j} f => by
    have base : B.thenDo (b.map f) (terminalComponent p b last toLast x j) =
        terminalComponent p b last toLast x i :=
      (retagThen x.property.symm (b.map f) (b.map (toLast j))).symm.trans
        (congrArg (retag x.property.symm) (terminalRelation b last toLast unique f))
    exact base.trans ((B.then_id _).symm.trans
      (congrArg (B.thenDo (terminalComponent p b last toLast x i)) (p.map_id x.val).symm))⟩
  marked i := retagMarked M x.property.symm (b.map (toLast i)) (marks i)

variable (chosen : ∀ x : (Last p b last).Obj, ∀ i, Lift p x.val rfl (terminalComponent p b last toLast x i))

private def liftedRow (x : (Last p b last).Obj) :=
  rowLift p M (atConst p b last x) b (terminalChange p M b last toLast unique marks x) (chosen x)

/-- The entire pulled constant row is an object of the actual strict
    fibre of the original earlier diagram. -/
def pulled (x : (Last p b last).Obj) : (Rows p M b).Obj :=
  ⟨(liftedRow p M b last toLast unique marks chosen x).source, (liftedRow p M b last toLast unique marks chosen x).read⟩

include unique in
private theorem last_id : b.map (toLast last) = B.id (b.obj last) :=
  (congrArg b.map (unique (toLast last) (J.id last))).trans (b.map_id last)

/-- The evaluation of the chosen row projection at the last vertex
    is vertical over the original last base. -/
def terminalProjection (x : (Last p b last).Obj) :
    (Last p b last).Hom ((evaluation p M b last).obj (pulled p M b last toLast unique marks chosen x)) x := by
  let row := liftedRow p M b last toLast unique marks chosen x
  refine ⟨row.project.component last, ?_⟩
  have actual := (rowComponents p M row.read rfl row.project (terminalChange p M b last toLast unique marks x)).mp row.projects last
  change baseArrow p (objectRead p row.read last) x.property (row.project.component last) = B.id (b.obj last)
  have switched := baseRetag p (objectRead p row.read last) rfl x.property (row.project.component last)
  exact switched.trans ((congrArg (retag x.property) actual).trans (by
    change retag x.property (retag x.property.symm (b.map (toLast last))) = B.id (b.obj last)
    exact (retagInverse x.property (b.map (toLast last))).trans (last_id b last toLast unique)))

private theorem diagramReads {Y : Functor J C} (reads : Y.comp p = b) {i j : J.Obj} (f : J.Hom i j) :
    baseArrow p (objectRead p reads i) (objectRead p reads j) (Y.map f) = b.map f := by
  cases reads
  rfl

private theorem coneAt {Y : (Rows p M b).Obj} {x : (Last p b last).Obj}
    (f : (Last p b last).Hom ((evaluation p M b last).obj Y) x) (i : J.Obj) :
    baseArrow p (objectRead p Y.property i) rfl (C.thenDo (Y.val.map (toLast i)) f.val) =
      terminalComponent p b last toLast x i := by
  let leading := C.thenDo (Y.val.map (toLast i)) f.val
  have read : baseArrow p (objectRead p Y.property i) x.property leading = b.map (toLast i) :=
    (baseArrow_comp p (objectRead p Y.property i) (objectRead p Y.property last) x.property _ _).trans
      ((congrArg (fun m => B.thenDo m (baseArrow p (objectRead p Y.property last) x.property f.val))
        (diagramReads p b Y.property (toLast i))).trans
          ((congrArg (B.thenDo (b.map (toLast i))) f.property).trans (B.then_id _)))
  exact (baseRetag p (objectRead p Y.property i) x.property x.property.symm leading).trans
    (congrArg (retag x.property.symm) read)

private def cone {Y : (Rows p M b).Obj} {x : (Last p b last).Obj}
    (f : (Last p b last).Hom ((evaluation p M b last).obj Y) x) :
    Move J (pullbackMarking p M) Y.val (atConst p b last x) where
  toTransformation := ⟨fun i => C.thenDo (Y.val.map (toLast i)) f.val, fun {_i j} g =>
    (C.assoc _ _ _).symm.trans
      ((congrArg (· |> fun m => C.thenDo m f.val)
        ((Y.val.map_comp g (toLast j)).symm.trans (congrArg Y.val.map (unique _ _)))).trans (C.then_id _).symm)⟩
  marked i := marked_of_reads p M (objectRead p Y.property i) rfl
    ((coneAt p M b last toLast f i).symm ▸ (terminalChange p M b last toLast unique marks x).marked i)

private theorem coneFits {Y : (Rows p M b).Obj} {x : (Last p b last).Obj}
    (f : (Last p b last).Hom ((evaluation p M b last).obj Y) x) :
    baseArrow (Q p M) Y.property rfl (cone p M b last toLast unique marks f) =
      (Old (M := M)).thenDo ((Old (M := M)).id b) (terminalChange p M b last toLast unique marks x) :=
  ((rowComponents p M Y.property rfl _ _).mpr (coneAt p M b last toLast f)).trans ((Old (M := M)).id_then _).symm

private def factor {Y : (Rows p M b).Obj} {x : (Last p b last).Obj}
    (f : (Last p b last).Hom ((evaluation p M b last).obj Y) x) :
    (Rows p M b).Hom Y (pulled p M b last toLast unique marks chosen x) :=
  let row := liftedRow p M b last toLast unique marks chosen x
  ⟨row.factor Y.property ((Old (M := M)).id b) (cone p M b last toLast unique marks f) (coneFits p M b last toLast unique marks f),
    row.factor_base _ _ _ _⟩

private theorem factor_projects {Y : (Rows p M b).Obj} {x : (Last p b last).Obj}
    (f : (Last p b last).Hom ((evaluation p M b last).obj Y) x) :
    (New p M).thenDo (factor p M b last toLast unique marks chosen f).val
      (liftedRow p M b last toLast unique marks chosen x).project = cone p M b last toLast unique marks f :=
  (liftedRow p M b last toLast unique marks chosen x).factor_project _ _ _ (coneFits p M b last toLast unique marks f)

private theorem factor_evaluates {Y : (Rows p M b).Obj} {x : (Last p b last).Obj}
    (f : (Last p b last).Hom ((evaluation p M b last).obj Y) x) :
    (Last p b last).thenDo ((evaluation p M b last).map (factor p M b last toLast unique marks chosen f))
      (terminalProjection p M b last toLast unique marks chosen x) = f := by
  apply Subtype.ext
  have first := congrArg (fun m => m.component last) (factor_projects p M b last toLast unique marks chosen f)
  have next : (cone p M b last toLast unique marks f).component last = f.val :=
    (congrArg (· |> fun t => C.thenDo t f.val)
      ((congrArg Y.val.map (unique (toLast last) (J.id last))).trans (Y.val.map_id last))).trans (C.id_then f.val)
  exact first.trans next

private theorem factor_unique {Y : (Rows p M b).Obj} {x : (Last p b last).Obj}
    (f : (Last p b last).Hom ((evaluation p M b last).obj Y) x)
    (g : (Rows p M b).Hom Y (pulled p M b last toLast unique marks chosen x))
    (reads : (Last p b last).thenDo ((evaluation p M b last).map g)
      (terminalProjection p M b last toLast unique marks chosen x) = f) :
    g = factor p M b last toLast unique marks chosen f := by
  apply Subtype.ext
  let row := liftedRow p M b last toLast unique marks chosen x
  apply row.factor_unique _ _ _ (coneFits p M b last toLast unique marks f) _ g.property
  let m := (New p M).thenDo g.val row.project
  have atLast : m.component last = f.val := congrArg Subtype.val reads
  apply rowExt p M
  intro i
  exact (C.then_id (m.component i)).symm.trans
    (((m.natural (toLast i)).symm).trans (congrArg (C.thenDo (Y.val.map (toLast i))) atLast))

private abbrev EvalComma (x : (Last p b last).Obj) := SyntacticCwF.QuillenB.fibre (evaluation p M b last) x

/-- The actual comma over any terminal-fibre object has the pulled
    constant diagram as its terminal object. -/
def terminalObject (x : (Last p b last).Obj) : (EvalComma p M b last x).Obj :=
  ⟨pulled p M b last toLast unique marks chosen x, terminalProjection p M b last toLast unique marks chosen x⟩

def terminalArrow (x : (Last p b last).Obj) (z : (EvalComma p M b last x).Obj) :
    (EvalComma p M b last x).Hom z (terminalObject p M b last toLast unique marks chosen x) :=
  ⟨factor p M b last toLast unique marks chosen z.route, factor_evaluates p M b last toLast unique marks chosen z.route⟩

theorem terminal_unique (x : (Last p b last).Obj) (z : (EvalComma p M b last x).Obj)
    (f : (EvalComma p M b last x).Hom z (terminalObject p M b last toLast unique marks chosen x)) :
    f = terminalArrow p M b last toLast unique marks chosen x z :=
  FibreMove.ext (factor_unique p M b last toLast unique marks chosen z.route f.source f.square)

def contraction (x : (Last p b last).Obj) : Contraction (EvalComma p M b last x) :=
  ⟨terminalObject p M b last toLast unique marks chosen x,
    .step (Nerve.transformationHomotopy {
      component := terminalArrow p M b last toLast unique marks chosen x
      natural {i _j} _f := (terminal_unique p M b last toLast unique marks chosen x i _).trans
        (((EvalComma p M b last x).then_id _).symm) })⟩

private def identityCommaContraction {D : SortCategory.{u,u}} (x : D.Obj) :
    Contraction (SyntacticCwF.QuillenB.fibre (Nerve.identity D) x) :=
  ⟨⟨x, D.id x⟩, .step (Nerve.transformationHomotopy {
    component f := ⟨f.route, D.then_id _⟩
    natural g := FibreMove.ext (g.square.trans (D.then_id _).symm) })⟩

variable {T : SortCategory.{v,w}} (eval : Realization.{u,v,w} T)

/-- The original strict marked-row fibre realizes as the actual
    terminal-vertex fibre. The only selected lifts are the marked
    arrows from each original vertex to the terminal vertex. -/
def realizedEvaluation :
    Inverse (eval.nerveFunctor.map (evaluation p M b last)) := by
  let e := evaluation p M b last
  let D := Last p b last
  let change : Transformation (e.comp (Nerve.identity D)) e :=
    ⟨fun X => D.id (e.obj X), fun _ => (D.then_id _).trans (D.id_then _).symm⟩
  apply SignatureRelativeQuillenOverRealization.realizedInverse e (Nerve.identity D) e change eval
  intro x
  let comparison := SignatureRelativeQuillenOverRealization.onFibre e (Nerve.identity D) e change x
  let left := eval.nervePoint (contraction p M b last toLast unique marks chosen x)
  let right := eval.nervePoint (identityCommaContraction x)
  have reads := (eval.pointNaturality comparison).trans (T.then_id _).symm
  exact InvertibleSquare.top reads left right ⟨_, T.id_then _, T.id_then _⟩

section Compare

variable {D : SortCategory.{u,u}} (q : Functor D B) (K : Functor C D)

private abbrev rowMap :=
  SignatureMarkedDiagramRows.map J (pullbackMarking (K.comp q) M) (pullbackMarking q M) K (fun _ marked => marked)

/-- The strict fibre map for a comparison over the same earlier
    terminal chain. -/
def compareRows : Functor (Rows (K.comp q) M b) (Rows q M b) :=
  SignatureMarkedRowFibreReduction.onStrictFibre (rowProjection q M J) (rowMap M q K) b

theorem compareRows_evaluation :
    (compareRows M b q K).comp (evaluation q M b last) =
      (evaluation (K.comp q) M b last).comp
        (SignatureMarkedRowFibreReduction.onStrictFibre q K (b.obj last)) := rfl

/-- A comparison of entire strict terminal-chain row fibres realizes
    as an equivalence if its map on the strict last-vertex fibres
    does. The two independent sets of terminal lifts need not be
    preserved by the comparison. -/
def realizedComparisonOfLast
    (left : ∀ x : (Last (K.comp q) b last).Obj, ∀ i,
      Lift (K.comp q) x.val rfl (terminalComponent (K.comp q) b last toLast x i))
    (right : ∀ x : (Last q b last).Obj, ∀ i,
      Lift q x.val rfl (terminalComponent q b last toLast x i))
    (inverted : Inverse (eval.nerveFunctor.map (SignatureMarkedRowFibreReduction.onStrictFibre q K (b.obj last)))) :
    Inverse (eval.nerveFunctor.map (compareRows M b q K)) := by
  let r := eval.nerveFunctor
  let before := compareRows M b q K
  let after := SignatureMarkedRowFibreReduction.onStrictFibre q K (b.obj last)
  let src := evaluation (K.comp q) M b last
  let dst := evaluation q M b last
  have square := (r.map_comp before dst).symm.trans
    ((congrArg r.map (compareRows_evaluation M b last q K)).trans (r.map_comp src after))
  exact InvertibleSquare.top square
    (realizedEvaluation (K.comp q) M b last toLast unique marks left eval)
    (realizedEvaluation q M b last toLast unique marks right eval) inverted

end Compare

end
end NatCubical.Glue.Sections.SignatureTerminalMarkedRow
