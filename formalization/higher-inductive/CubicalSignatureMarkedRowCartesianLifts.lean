import CubicalSignatureMarkedDiagramRows

namespace NatCubical.Glue.Sections.SignatureMarkedRowCartesianLifts

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation)
open GuardedCarrierReflection.LocalizedEquivalence (compose)
open SyntacticCwF.Hammock (Marking)
open SignatureMarkedDiagramRows (Move)

universe j u v ua ub uc

private theorem congrBoth {A : Sort ua} {B : Sort ub} {C : Sort uc} (f : A → B → C) {a a' : A} {b b' : B}
    (first : a = a') (next : b = b') : f a b = f a' b' := by
  cases first
  cases next
  rfl

variable {C : SortCategory.{u,u}} {B : SortCategory.{v,v}} (p : Functor C B)

/-- Read an actual map at the prescribed base objects of its endpoints. -/
def baseArrow {X Y : C.Obj} {a b : B.Obj} (source : p.obj X = a) (target : p.obj Y = b)
    (f : C.Hom X Y) : B.Hom a b :=
  source ▸ target ▸ p.map f

@[simp] theorem baseArrow_id {X : C.Obj} {a : B.Obj} (read : p.obj X = a) :
    baseArrow p read read (C.id X) = B.id a := by
  cases read
  exact p.map_id X

@[simp] theorem baseArrow_comp {X Y Z : C.Obj} {a b c : B.Obj}
    (readX : p.obj X = a) (readY : p.obj Y = b) (readZ : p.obj Z = c)
    (f : C.Hom X Y) (g : C.Hom Y Z) :
    baseArrow p readX readZ (C.thenDo f g) =
      B.thenDo (baseArrow p readX readY f) (baseArrow p readY readZ g) := by
  cases readX
  cases readY
  cases readZ
  exact p.map_comp f g

theorem baseArrow_heq {X Y : C.Obj} {a b : B.Obj} (source : p.obj X = a) (target : p.obj Y = b)
    (f : C.Hom X Y) : HEq (p.map f) (baseArrow p source target f) := by
  cases source
  cases target
  rfl

/-- Cartesian lifting is required only at the given earlier arrow.
    Its universal property allows an arbitrary leading arrow. -/
structure Lift (Y : C.Obj) {a b : B.Obj} (target : p.obj Y = b) (along : B.Hom a b) where
  source : C.Obj
  read : p.obj source = a
  project : C.Hom source Y
  projects : baseArrow p read target project = along
  factor {Z : C.Obj} {z : B.Obj} (sourceRead : p.obj Z = z) (leading : B.Hom z a) (g : C.Hom Z Y) :
    baseArrow p sourceRead target g = B.thenDo leading along → C.Hom Z source
  factor_base {Z : C.Obj} {z : B.Obj} (sourceRead : p.obj Z = z) (leading : B.Hom z a)
    (g : C.Hom Z Y) (fit : baseArrow p sourceRead target g = B.thenDo leading along) :
    baseArrow p sourceRead read (factor sourceRead leading g fit) = leading
  factor_project {Z : C.Obj} {z : B.Obj} (sourceRead : p.obj Z = z) (leading : B.Hom z a)
    (g : C.Hom Z Y) (fit : baseArrow p sourceRead target g = B.thenDo leading along) :
    C.thenDo (factor sourceRead leading g fit) project = g
  factor_unique {Z : C.Obj} {z : B.Obj} (sourceRead : p.obj Z = z) (leading : B.Hom z a)
    (g : C.Hom Z Y) (fit : baseArrow p sourceRead target g = B.thenDo leading along)
    (f : C.Hom Z source) :
    baseArrow p sourceRead read f = leading → C.thenDo f project = g → f = factor sourceRead leading g fit

variable {J : SortCategory.{j,j}} (Y : Functor J C) (X : Functor J B)
  (change : Transformation X (Y.comp p))

variable (chosen : ∀ i, Lift p (Y.obj i) rfl (change.component i))

private theorem arrow_fit {i k : J.Obj} (f : J.Hom i k) :
    baseArrow p (chosen i).read rfl (C.thenDo (chosen i).project (Y.map f)) =
      B.thenDo (X.map f) (change.component k) :=
  (baseArrow_comp p (chosen i).read rfl rfl _ _).trans
    ((congrArg (fun a => B.thenDo a (p.map (Y.map f))) (chosen i).projects).trans (change.natural f).symm)

/-- Each horizontal arrow is factored through the chosen lift at its
    target, using the given horizontal base arrow as leading map. -/
def arrow {i k : J.Obj} (f : J.Hom i k) : C.Hom (chosen i).source (chosen k).source :=
  (chosen k).factor (chosen i).read (X.map f) (C.thenDo (chosen i).project (Y.map f))
    (arrow_fit p Y X change chosen f)

theorem arrow_base {i k : J.Obj} (f : J.Hom i k) :
    baseArrow p (chosen i).read (chosen k).read (arrow p Y X change chosen f) = X.map f :=
  (chosen k).factor_base _ _ _ _

theorem arrow_project {i k : J.Obj} (f : J.Hom i k) :
    C.thenDo (arrow p Y X change chosen f) (chosen k).project =
      C.thenDo (chosen i).project (Y.map f) :=
  (chosen k).factor_project _ _ _ _

/-- The individual lifts assemble to a diagram with the original
    horizontal base maps, which may be arbitrary. -/
def diagram : Functor J C where
  obj i := (chosen i).source
  map := arrow p Y X change chosen
  map_id i := ((chosen i).factor_unique _ _ _ _ (C.id _)
    ((baseArrow_id p (chosen i).read).trans (X.map_id i).symm)
    ((C.id_then _).trans ((C.then_id _).symm.trans
      (congrArg (C.thenDo (chosen i).project) (Y.map_id i).symm)))).symm
  map_comp {i k l} f g := ((chosen l).factor_unique _ _ _ _
    (C.thenDo (arrow p Y X change chosen f) (arrow p Y X change chosen g))
    ((baseArrow_comp p (chosen i).read (chosen k).read (chosen l).read _ _).trans
      ((congrBoth B.thenDo (arrow_base p Y X change chosen f) (arrow_base p Y X change chosen g)).trans
        (X.map_comp f g).symm))
    ((C.assoc _ _ _).trans
      ((congrArg (C.thenDo (arrow p Y X change chosen f)) (arrow_project p Y X change chosen g)).trans
        ((C.assoc _ _ _).symm.trans
          ((congrArg (fun h => C.thenDo h (Y.map g)) (arrow_project p Y X change chosen f)).trans
            ((C.assoc _ _ _).trans (congrArg (C.thenDo (chosen i).project) (Y.map_comp f g).symm))))))).symm

theorem diagram_base : (diagram p Y X change chosen).comp p = X :=
  Functor.ext_pointwise (fun i => (chosen i).read) fun f =>
    (baseArrow_heq p _ _ _).trans (heq_of_eq (arrow_base p Y X change chosen f))

def project : Transformation (diagram p Y X change chosen) Y where
  component i := (chosen i).project
  natural f := arrow_project p Y X change chosen f

/-- The projection is a move of the actual marked classification row
    as soon as the chosen pointwise projections have their original marks. -/
def markedProject (M : Marking C) (marked : ∀ i, M.weak (chosen i).project) :
    Move J M (diagram p Y X change chosen) Y :=
  ⟨project p Y X change chosen, marked⟩

theorem transformation_ext {F G : Functor J C} {first next : Transformation F G}
    (same : ∀ i, first.component i = next.component i) : first = next := by
  cases first with
  | mk first proofFirst =>
    cases next with
    | mk next proofNext =>
      have components : first = next := funext same
      cases components
      rfl

section Factor

variable {V : Functor J C} {W : Functor J B} (reads : V.comp p = W)
  (leading : Transformation W X) (g : Transformation V Y)

theorem objectRead (reads : V.comp p = W) (i : J.Obj) : p.obj (V.obj i) = W.obj i :=
  congrArg (fun D : Functor J B => D.obj i) reads

private theorem mapRead {i k : J.Obj} (f : J.Hom i k) :
    baseArrow p (objectRead p reads i) (objectRead p reads k) (V.map f) = W.map f := by
  cases reads
  rfl

variable (fit : ∀ i, baseArrow p (objectRead p reads i) rfl (g.component i) =
  B.thenDo (leading.component i) (change.component i))

private def factorAt (i : J.Obj) : C.Hom (V.obj i) (chosen i).source :=
  (chosen i).factor (objectRead p reads i) (leading.component i) (g.component i) (fit i)

theorem factor_base (i : J.Obj) :
    baseArrow p (objectRead p reads i) (chosen i).read (factorAt p Y X change chosen reads leading g fit i) =
      leading.component i :=
  (chosen i).factor_base _ _ _ _

theorem factor_project (i : J.Obj) :
    C.thenDo (factorAt p Y X change chosen reads leading g fit i) (chosen i).project = g.component i :=
  (chosen i).factor_project _ _ _ _

/-- An arbitrary earlier-leading natural transformation also lifts.
    Uniqueness of its components enforces horizontal naturality. -/
def factor : Transformation V (diagram p Y X change chosen) := by
  refine ⟨factorAt p Y X change chosen reads leading g fit, ?_⟩
  intro i k f
  let first := C.thenDo (V.map f) (factorAt p Y X change chosen reads leading g fit k)
  let next := C.thenDo (factorAt p Y X change chosen reads leading g fit i) (arrow p Y X change chosen f)
  let q := (chosen k).project
  let value := C.thenDo (g.component i) (Y.map f)
  let old := B.thenDo (leading.component i) (X.map f)
  have firstBase : baseArrow p (objectRead p reads i) (chosen k).read first = old :=
    (baseArrow_comp p _ (objectRead p reads k) _ _ _).trans
      ((congrBoth B.thenDo (mapRead p reads f) (factor_base p Y X change chosen reads leading g fit k)).trans
        (leading.natural f))
  have nextBase : baseArrow p (objectRead p reads i) (chosen k).read next = old :=
    (baseArrow_comp p _ (chosen i).read _ _ _).trans
      (congrBoth B.thenDo (factor_base p Y X change chosen reads leading g fit i)
        (arrow_base p Y X change chosen f))
  have firstValue : C.thenDo first q = value :=
    (C.assoc _ _ _).trans ((congrArg (C.thenDo (V.map f))
      (factor_project p Y X change chosen reads leading g fit k)).trans (g.natural f))
  have nextValue : C.thenDo next q = value :=
    (C.assoc _ _ _).trans ((congrArg (C.thenDo (factorAt p Y X change chosen reads leading g fit i))
      (arrow_project p Y X change chosen f)).trans
      ((C.assoc _ _ _).symm.trans (congrArg (fun h => C.thenDo h (Y.map f))
        (factor_project p Y X change chosen reads leading g fit i))))
  have agrees : baseArrow p (objectRead p reads i) rfl value =
      B.thenDo old (change.component k) :=
    (congrArg (baseArrow p (objectRead p reads i) rfl) nextValue).symm.trans
      ((baseArrow_comp p _ (chosen k).read rfl _ _).trans
        (congrBoth B.thenDo nextBase (chosen k).projects))
  exact ((chosen k).factor_unique _ _ _ agrees first firstBase firstValue).trans
    ((chosen k).factor_unique _ _ _ agrees next nextBase nextValue).symm

theorem factor_reads :
    compose (factor p Y X change chosen reads leading g fit) (project p Y X change chosen) = g := by
  apply transformation_ext
  exact factor_project p Y X change chosen reads leading g fit

theorem factor_unique (candidate : Transformation V (diagram p Y X change chosen))
    (candidate_base : ∀ i, baseArrow p (objectRead p reads i) (chosen i).read (candidate.component i) =
      leading.component i)
    (candidate_value : compose candidate (project p Y X change chosen) = g) :
    candidate = factor p Y X change chosen reads leading g fit := by
  apply transformation_ext
  intro i
  have comp := congrArg (fun t : Transformation V Y => t.component i) candidate_value
  exact (chosen i).factor_unique _ _ _ (fit i) (candidate.component i) (candidate_base i) comp

end Factor

section PullbackMarking

variable (M : Marking B)

/-- The saturated choice in this construction is stated explicitly:
    a move is marked precisely when its base image is marked. -/
def pullbackMarking : Marking C where
  weak f := M.weak (p.map f)
  identity X := (p.map_id X).symm ▸ M.identity _
  compose first next := (p.map_comp _ _).symm ▸ M.compose first next

theorem marked_of_reads {X Y : C.Obj} {a b : B.Obj}
    (source : p.obj X = a) (target : p.obj Y = b) {f : C.Hom X Y}
    (mark : M.weak (baseArrow p source target f)) : (pullbackMarking p M).weak f := by
  cases source
  cases target
  exact mark

abbrev rowProjection (J : SortCategory.{j,j}) :=
  SignatureMarkedDiagramRows.map J (pullbackMarking p M) M p (fun _ mark => mark)

private theorem moveExt {J : SortCategory.{j,j}} {M : Marking C}
    {F G : Functor J C} {f g : Move J M F G}
    (read : ∀ i, f.component i = g.component i) : f = g := by
  cases f with
  | mk f fm =>
    cases g with
    | mk g gm =>
      have same : f = g := transformation_ext read
      cases same
      rfl

variable (Y : Functor J C) (X : Functor J B)
  (change : Move J M X (Y.comp p))
  (chosen : ∀ i, Lift p (Y.obj i) rfl (change.component i))

private theorem move_read {V W : Functor J C} {V' W' : Functor J B}
    (sources : V.comp p = V') (targets : W.comp p = W')
    (g : Move J (pullbackMarking p M) V W) (old : Move J M V' W') :
    baseArrow (rowProjection p M J) sources targets g = old ↔
      ∀ i, baseArrow p (objectRead p sources i) (objectRead p targets i) (g.component i) = old.component i := by
  cases sources
  cases targets
  constructor
  · intro same i
    exact congrArg (fun t : Move J M (V.comp p) (W.comp p) => t.component i) same
  · intro same
    change (rowProjection p M J).map g = old
    exact moveExt fun i => same i

/-- Pointwise lifts give a Cartesian arrow of the actual marked row
    over its earlier row. The universal factor belongs to this row
    because the row uses the inverse image of the earlier marking. -/
def rowLift : Lift (rowProjection p M J) Y rfl change where
  source := diagram p Y X change.toTransformation chosen
  read := diagram_base p Y X change.toTransformation chosen
  project := markedProject p Y X change.toTransformation chosen (pullbackMarking p M)
    fun i => marked_of_reads p M (chosen i).read rfl ((chosen i).projects.symm ▸ change.marked i)
  projects := (move_read p M _ rfl _ _).mpr (fun i => (chosen i).projects)
  factor reads leading g fit := by
    have exactFit := (move_read p M reads rfl g _).mp fit
    let arrow := factor p Y X change.toTransformation chosen reads leading.toTransformation g.toTransformation exactFit
    exact ⟨arrow, fun i => marked_of_reads p M (objectRead p reads i) (chosen i).read
      ((factor_base p Y X change.toTransformation chosen reads leading.toTransformation
        g.toTransformation exactFit i).symm ▸ leading.marked i)⟩
  factor_base reads leading g fit := (move_read p M reads _ _ leading).mpr
    (factor_base p Y X change.toTransformation chosen reads leading.toTransformation g.toTransformation
      ((move_read p M reads rfl g _).mp fit))
  factor_project reads leading g fit := by
    apply moveExt
    intro i
    change C.thenDo (factorAt p Y X change.toTransformation chosen reads leading.toTransformation
      g.toTransformation ((move_read p M reads rfl g _).mp fit) i) (chosen i).project = g.component i
    exact factor_project p Y X change.toTransformation chosen reads leading.toTransformation
      g.toTransformation ((move_read p M reads rfl g _).mp fit) i
  factor_unique reads leading g fit candidate over agrees := by
    apply moveExt
    intro i
    have law := factor_unique p Y X change.toTransformation chosen reads leading.toTransformation g.toTransformation
      ((move_read p M reads rfl g _).mp fit) candidate.toTransformation
      ((move_read p M reads _ candidate leading).mp over)
      (congrArg Move.toTransformation agrees)
    exact congrArg (fun f => f.component i) law

end PullbackMarking
end NatCubical.Glue.Sections.SignatureMarkedRowCartesianLifts
