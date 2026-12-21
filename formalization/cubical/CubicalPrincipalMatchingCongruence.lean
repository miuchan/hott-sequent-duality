import CubicalPrincipalMatching

namespace NatCubical.Glue.Sections.PrincipalMatching

open BoundSides (CubeSub)

universe u v w x o s r

variable {J : SortCategory.{u,v}}

/-- Each recorded equation is between values of one sort at one cube. -/
abbrev Equations (X : Diagram.{u,v,w} J) :=
  ∀ i d, (X.carrier i).At d → (X.carrier i).At d → Prop

/-- Each operation has a fixed profile. Rows give actual input values in that
    profile and an assigned output. Rows with different witnesses may have the
    same retained inputs. -/
structure ApplicationRows (X : Diagram.{u,v,w} J) where
  Operation : Type o
  Slot : Operation → Type s
  Row : Operation → Type r
  inputSort : (op : Operation) → Slot op → J.Obj
  inputCube : (op : Operation) → Slot op → Nat
  outputSort : Operation → J.Obj
  outputCube : Operation → Nat
  input : ∀ {op} (_row : Row op) (slot : Slot op), (X.carrier (inputSort op slot)).At (inputCube op slot)
  output : ∀ {op}, Row op → (X.carrier (outputSort op)).At (outputCube op)

namespace ApplicationRows

variable {X : Diagram.{u,v,w} J}

def none : ApplicationRows.{u,v,w,0,0,0} X where
  Operation := Empty
  Slot op := nomatch op
  Row op := nomatch op
  inputSort op := nomatch op
  inputCube op := nomatch op
  outputSort op := nomatch op
  outputCube op := nomatch op
  input {op} := nomatch op
  output {op} := nomatch op

/-- Row congruence compares every retained input coordinate before comparing outputs. -/
def Functional (rows : ApplicationRows.{u,v,w,o,s,r} X) (equivalent : Equations X) : Prop :=
  ∀ {op} (left right : rows.Row op),
    (∀ slot, equivalent (rows.inputSort op slot) (rows.inputCube op slot)
      (rows.input left slot) (rows.input right slot)) →
    equivalent (rows.outputSort op) (rows.outputCube op) (rows.output left) (rows.output right)

theorem none_functional (equivalent : Equations X) : (none (X := X)).Functional equivalent := by
  intro op
  cases op

end ApplicationRows

variable {X : Diagram.{u,v,w} J}

/-- The least cubical and projection-compatible relation containing the given
    equations and closed under functionality of the recorded applications. -/
inductive Generated (equations : Equations X) (rows : ApplicationRows.{u,v,w,o,s,r} X) :
    Equations X where
  | given {i d left right} : equations i d left right → Generated equations rows i d left right
  | refl {i d} (value : (X.carrier i).At d) : Generated equations rows i d value value
  | symm {i d left right} :
      Generated equations rows i d left right → Generated equations rows i d right left
  | trans {i d left middle right} :
      Generated equations rows i d left middle → Generated equations rows i d middle right →
      Generated equations rows i d left right
  | restrict {i d e left right} (sub : CubeSub d e) :
      Generated equations rows i d left right →
      Generated equations rows i e ((X.carrier i).restrict left sub) ((X.carrier i).restrict right sub)
  | project {i k d left right} (f : J.Hom i k) :
      Generated equations rows i d left right →
      Generated equations rows k d ((X.arrow f).apply left) ((X.arrow f).apply right)
  | functional {op} (left right : rows.Row op) :
      (∀ slot, Generated equations rows (rows.inputSort op slot) (rows.inputCube op slot)
        (rows.input left slot) (rows.input right slot)) →
      Generated equations rows (rows.outputSort op) (rows.outputCube op) (rows.output left) (rows.output right)

namespace Congruence

variable {Y : Diagram.{u,v,x} J}

abbrev relation (C : Congruence X) : Equations X := fun i d => (C.classes i d).r

/-- A diagram map whose component maps respect the relations descends to the quotient. -/
def liftMap (C : Congruence X) (f : DiagramMap X Y)
    (respects : ∀ {i d} {left right : (X.carrier i).At d}, C.relation i d left right →
      (f.component i).apply left = (f.component i).apply right) : DiagramMap C.quotient Y where
  component i :=
    ⟨fun value => Quotient.lift (f.component i).apply (fun _ _ same => respects same) value,
      fun value sub => Quotient.inductionOn value fun original => (f.component i).natural original sub⟩
  commutes arrow value := Quotient.inductionOn value fun original => f.commutes arrow original

theorem liftMap_project (C : Congruence X) (f : DiagramMap X Y) (respects)
    {i d} (value : (X.carrier i).At d) :
    ((C.liftMap f respects).component i).apply ((C.project.component i).apply value) =
      (f.component i).apply value := rfl

theorem liftMap_unique (C : Congruence X) {f g : DiagramMap C.quotient Y}
    (agree : ∀ i d (value : (X.carrier i).At d),
      (f.component i).apply ((C.project.component i).apply value) =
        (g.component i).apply ((C.project.component i).apply value)) : f = g := by
  apply DiagramMap.ext_components
  intro i d value
  exact Quotient.inductionOn value (agree i d)

/-- The componentwise kernel of a diagram map is a cubical and projection congruence. -/
def kernel (f : DiagramMap X Y) : Congruence X where
  classes i d := ⟨fun left right => (f.component i).apply left = (f.component i).apply right,
    ⟨fun _ => rfl, fun eq => eq.symm, fun l r => l.trans r⟩⟩
  restrict {i d e} sub {left right} eq := by
    change (f.component i).apply left = (f.component i).apply right at eq
    change (f.component i).apply ((X.carrier i).restrict left sub) =
      (f.component i).apply ((X.carrier i).restrict right sub)
    rw [← (f.component i).natural, ← (f.component i).natural, eq]
  arrow {i k d} map {left right} eq := by
    change (f.component i).apply left = (f.component i).apply right at eq
    change (f.component k).apply ((X.arrow map).apply left) =
      (f.component k).apply ((X.arrow map).apply right)
    rw [← f.commutes, ← f.commutes, eq]

end Congruence

namespace Generated

variable {equations : Equations X} {rows : ApplicationRows.{u,v,w,o,s,r} X}

def congruence (equations : Equations X) (rows : ApplicationRows.{u,v,w,o,s,r} X) : Congruence X where
  classes i d := ⟨Generated equations rows i d, ⟨refl, symm, trans⟩⟩
  restrict {_ _ _} sub {_ _} same := .restrict sub same
  arrow {_ _ _} map {_ _} same := .project map same

theorem least (C : Congruence X)
    (contains : ∀ {i d left right}, equations i d left right → C.relation i d left right)
    (functional : rows.Functional C.relation)
    {i d left right} (derived : Generated equations rows i d left right) :
    C.relation i d left right := by
  induction derived with
  | given premise => exact contains premise
  | refl value => exact (C.classes _ _).iseqv.refl value
  | symm _ ih => exact (C.classes _ _).iseqv.symm ih
  | trans _ _ first last => exact (C.classes _ _).iseqv.trans first last
  | restrict sub _ ih => exact C.restrict sub ih
  | project arrow _ ih => exact C.arrow arrow ih
  | functional left right _ ih => exact functional left right ih

theorem quotient_equal_iff {i d left right} :
    ((congruence equations rows).project.component i).apply left =
      ((congruence equations rows).project.component i).apply right ↔ Generated equations rows i d left right :=
  (congruence equations rows).project_equal_iff (left := left) (right := right)

theorem quotient_equation {i d left right} (given : equations i d left right) :
    ((congruence equations rows).project.component i).apply left =
      ((congruence equations rows).project.component i).apply right :=
  quotient_equal_iff.mpr (.given given)

theorem quotient_functional :
    rows.Functional (Congruence.kernel (congruence equations rows).project).relation := by
  intro op left right same
  exact quotient_equal_iff.mpr (.functional left right fun slot => quotient_equal_iff.mp (same slot))

/-- The raw application rows have the same profiles after taking the quotient. -/
def quotientRows (equations : Equations X) (rows : ApplicationRows.{u,v,w,o,s,r} X) :
    ApplicationRows.{u,v,w,o,s,r} (congruence equations rows).quotient where
  Operation := rows.Operation
  Slot := rows.Slot
  Row := rows.Row
  inputSort := rows.inputSort
  inputCube := rows.inputCube
  outputSort := rows.outputSort
  outputCube := rows.outputCube
  input {op} row slot :=
    ((congruence equations rows).project.component (rows.inputSort op slot)).apply (rows.input row slot)
  output {op} row :=
    ((congruence equations rows).project.component (rows.outputSort op)).apply (rows.output row)

theorem quotientRows_functional :
    (quotientRows equations rows).Functional (fun _ _ left right => left = right) := by
  intro op left right same
  refine (quotient_equal_iff (equations := equations) (rows := rows)).mpr
    (Generated.functional (equations := equations) (rows := rows) (op := op) left right ?_)
  intro slot
  exact (quotient_equal_iff (equations := equations) (rows := rows)).mp (same slot)

variable {Y : Diagram.{u,v,x} J}

theorem respected (f : DiagramMap X Y)
    (equationsHold : ∀ {i d left right}, equations i d left right → (Congruence.kernel f).relation i d left right)
    (rowsHold : rows.Functional (Congruence.kernel f).relation)
    {i d left right} (derived : Generated equations rows i d left right) :
    (f.component i).apply left = (f.component i).apply right :=
  least (Congruence.kernel f) equationsHold rowsHold derived

def factor (f : DiagramMap X Y)
    (equationsHold : ∀ {i d left right}, equations i d left right → (Congruence.kernel f).relation i d left right)
    (rowsHold : rows.Functional (Congruence.kernel f).relation) :
    DiagramMap (congruence equations rows).quotient Y :=
  (congruence equations rows).liftMap f (fun derived => respected f equationsHold rowsHold derived)

theorem factor_project (f : DiagramMap X Y) (equationsHold) (rowsHold)
    {i d} (value : (X.carrier i).At d) :
    ((factor (equations := equations) (rows := rows) f equationsHold rowsHold).component i).apply
      (((congruence equations rows).project.component i).apply value) = (f.component i).apply value :=
  rfl

theorem factor_unique (f : DiagramMap X Y) (equationsHold) (rowsHold)
    (g : DiagramMap (congruence equations rows).quotient Y)
    (commutes : ∀ i d (value : (X.carrier i).At d),
      (g.component i).apply (((congruence equations rows).project.component i).apply value) =
        (f.component i).apply value) :
    g = factor (equations := equations) (rows := rows) f equationsHold rowsHold :=
  (congruence equations rows).liftMap_unique
    (fun i d value => (commutes i d value).trans (factor_project f equationsHold rowsHold value).symm)

theorem exists_unique_factor (f : DiagramMap X Y)
    (equationsHold : ∀ {i d left right}, equations i d left right → (Congruence.kernel f).relation i d left right)
    (rowsHold : rows.Functional (Congruence.kernel f).relation) :
    ∃ g : DiagramMap (congruence equations rows).quotient Y,
      (∀ i d (value : (X.carrier i).At d),
        (g.component i).apply (((congruence equations rows).project.component i).apply value) =
          (f.component i).apply value) ∧
      ∀ h : DiagramMap (congruence equations rows).quotient Y,
        (∀ i d (value : (X.carrier i).At d),
          (h.component i).apply (((congruence equations rows).project.component i).apply value) =
            (f.component i).apply value) → h = g :=
  ⟨factor f equationsHold rowsHold, fun _ _ value => factor_project f equationsHold rowsHold value,
    factor_unique f equationsHold rowsHold⟩

theorem factor_respects_quotient_rows (f : DiagramMap X Y)
    (equationsHold : ∀ {i d left right}, equations i d left right → (Congruence.kernel f).relation i d left right)
    (rowsHold : rows.Functional (Congruence.kernel f).relation) :
    (quotientRows equations rows).Functional (Congruence.kernel (factor f equationsHold rowsHold)).relation :=
  rowsHold

/-- With no application rows, a map factors precisely when it respects the given equations. -/
theorem equations_only_factor_iff (f : DiagramMap X Y) :
    (∀ {i d left right}, equations i d left right →
      (f.component i).apply left = (f.component i).apply right) ↔
    ∃ g : DiagramMap (congruence equations (ApplicationRows.none (X := X))).quotient Y,
      ∀ i d (value : (X.carrier i).At d),
        (g.component i).apply
            (((congruence equations (ApplicationRows.none (X := X))).project.component i).apply value) =
          (f.component i).apply value := by
  constructor
  · intro respects
    obtain ⟨g, factors, _⟩ := exists_unique_factor (equations := equations) (rows := ApplicationRows.none)
      f respects (ApplicationRows.none_functional (Congruence.kernel f).relation)
    exact ⟨g, factors⟩
  · rintro ⟨g, factors⟩ i d left right premise
    have same := quotient_equation (rows := ApplicationRows.none) premise
    exact (factors i d left).symm.trans ((congrArg (g.component i).apply same).trans (factors i d right))

end Generated
end NatCubical.Glue.Sections.PrincipalMatching
