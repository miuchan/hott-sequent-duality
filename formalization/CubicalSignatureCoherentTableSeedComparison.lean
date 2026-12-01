import CubicalSignatureDerivedSeedObstruction
import CubicalSignatureAdaptiveRoofRowImage

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CoherentTableSeedComparison

open BoundSides (CubeSub Dimension)
open VertexLabelKernel (Vertex vertexSub pre evaluate_subst evaluate_closed pre_congruent vertex_square)
open DependentVectors.RecursiveCircle (booleanVertexSub)
open RoofLocalization (Functor Transformation Inverse)
open RoofNerves

universe m

/-- Each component carries an inhabited table of vertex labels,
    with its full signed cubical substitution action. -/
structure Table where
  Component : Type m
  Label : Type m
  present : Nonempty Label

abbrev space (model : Table.{m}) : Presheaf.{m} where
  At d := model.Component × (Vertex d → model.Label)
  restrict value sub := (value.1, fun v => value.2 (pre sub v))
  identity _ := rfl
  compose value first next := Prod.ext rfl (funext fun v => congrArg value.2
    (funext fun name => (evaluate_subst (first name) next v).symm))
  congruent := by
    intro _ _ value _ _ same
    exact Prod.ext rfl (funext fun v => congrArg value.2 (pre_congruent same v))

structure TableMap (source target : Table.{m}) where
  component : source.Component → target.Component
  label : source.Component → source.Label → target.Label

namespace TableMap

def identity (model : Table.{m}) : TableMap model model :=
  ⟨id, fun _ => id⟩

def comp {A B D : Table.{m}} (first : TableMap A B) (next : TableMap B D) : TableMap A D :=
  ⟨next.component ∘ first.component, fun c value => next.label (first.component c) (first.label c value)⟩

def cubical {A B : Table.{m}} (map : TableMap A B) : Map (space A) (space B) :=
  ⟨fun value => (map.component value.1, fun v => map.label value.1 (value.2 v)), fun _ _ => rfl⟩

theorem cubical_comp {A B D : Table.{m}} (first : TableMap A B) (next : TableMap B D) :
    (first.comp next).cubical = first.cubical.thenMap next.cubical := rfl

end TableMap

def tables : SortCategory.{m+1,m} where
  Obj := Table
  Hom := TableMap
  id := TableMap.identity
  thenDo := TableMap.comp
  id_then _ := rfl
  then_id _ := rfl
  assoc _ _ _ := rfl

def discrete (C : Type m) : Table.{m} :=
  ⟨C, PUnit, ⟨PUnit.unit⟩⟩

def project (A : Table.{m}) : TableMap A (discrete A.Component) :=
  ⟨id, fun _ _ => PUnit.unit⟩

private def constantCube (A : Table.{m}) {d : Nat} (comp : A.Component) (label : A.Label) :
    (space A).At d :=
  (comp, fun _ => label)

private theorem vertex_named (v : Vertex d) : pre (vertexSub v) Fin.elim0 = v := by
  funext name
  unfold pre
  cases h : v name <;> simp [booleanVertexSub, vertexSub, CubeSub.fromBasic, VertexLabelKernel.evaluate, h]


namespace TableMap

variable {A B : Table.{m}}

private def pathBetween (comp : A.Component) (x y : A.Label) : (space A).At 1 :=
  (comp, fun v => if v 0 then y else x)

private theorem path_endpoint (comp : A.Component) (x y : A.Label) (side : Bool) :
    (space A).restrict (pathBetween comp x y) (CubeSub.close side) =
      constantCube A comp (if side then y else x) := by
  cases side <;> rfl

theorem constant_component (map : Map (space A) (space B)) (comp : A.Component) (x y : A.Label) :
    (map.apply (constantCube A (d := 0) comp x)).1 = (map.apply (constantCube A (d := 0) comp y)).1 := by
  let line := pathBetween comp x y
  have bound (side : Bool) :
      (map.apply line).1 = (map.apply (constantCube A (d := 0) comp (if side then y else x))).1 :=
    (congrArg Prod.fst (map.natural line (CubeSub.close side))).trans
      (congrArg (fun point => (map.apply point).1) (path_endpoint comp x y side))
  exact (bound false).symm.trans (bound true)

private theorem read_vertex {d : Nat} (point : (space A).At d) (v : Vertex d) :
    (space A).restrict point (vertexSub v) = constantCube A point.1 (point.2 v) := by
  apply Prod.ext
  · rfl
  · funext w
    have same : w = Fin.elim0 := funext fun name => name.elim0
    rw [same]
    exact congrArg point.2 (vertex_named v)

/-- Every natural map of the specified cubical carriers reads back
    literally as a component map and a map of vertex labels. -/
noncomputable def decode (map : Map (space A) (space B)) : TableMap A B :=
  ⟨fun comp => (map.apply (constantCube A (d := 0) comp (Classical.choice A.present))).1,
    fun comp value => (map.apply (constantCube A (d := 0) comp value)).2 Fin.elim0⟩

theorem decode_cubical (map : TableMap A B) : decode map.cubical = map := rfl

theorem cubical_decode (map : Map (space A) (space B)) : (decode map).cubical = map := by
  apply Map.equal_of_apply_eq
  intro d point
  have observe (v : Vertex d) :
      (space B).restrict (map.apply point) (vertexSub v) = map.apply (constantCube A point.1 (point.2 v)) :=
    (map.natural point (vertexSub v)).trans (congrArg map.apply (read_vertex point v))
  apply Prod.ext
  · exact (constant_component map point.1 (Classical.choice A.present) (point.2 (fun _ => false))).trans
      (congrArg Prod.fst (observe (fun _ => false))).symm
  · funext v
    have view := congrArg (fun cube : (space B).At 0 => cube.2 Fin.elim0) (observe v)
    change (map.apply point).2 (pre (vertexSub v) Fin.elim0) =
      (map.apply (constantCube A (d := 0) point.1 (point.2 v))).2 Fin.elim0 at view
    rw [vertex_named] at view
    exact view.symm

theorem eq_at_vertices {first next : TableMap A B}
    (same : ∀ vertex : (space A).At 0, first.cubical.apply vertex = next.cubical.apply vertex) :
    first = next := by
  have compEq : first.component = next.component := funext fun c =>
    congrArg Prod.fst (same (constantCube A c (Classical.choice A.present)))
  have labelEq : first.label = next.label := funext fun c => funext fun x =>
    congrArg (fun vertex => vertex.2 Fin.elim0) (same (constantCube A c x))
  cases first
  cases next
  cases compEq
  cases labelEq
  rfl

end TableMap

/-- The projection onto the discrete component table fills every
    permitted partial table by extending vertex labels. -/
noncomputable def project_lifts (cof : Cofibrations) (A : Table.{m}) :
    CubeLifting.HasFillers (project A).cubical cof := by
  classical
  intro d extent allowed parameter boundary onCube
  let labels : Vertex d → A.Label := fun vertex =>
    if present : extent.holds (vertexSub vertex) then (boundary.value (vertexSub vertex) present).2 Fin.elim0
    else Classical.choice A.present
  refine ⟨(parameter.1, labels), Prod.ext rfl (funext fun _ => Subsingleton.elim (α := PUnit) _ _), ?_⟩
  intro e sub visible
  apply Prod.ext
  · exact (congrArg Prod.fst (onCube sub visible)).symm
  · funext v
    let q := vertexSub v
    let r := vertexSub (pre sub v)
    have along := extent.stable visible q
    have same : CubeEquivalent (sub.thenDo q) r := vertex_square sub v
    have active : extent.holds r := (extent.congruent same).mp along
    change (if h : extent.holds r then (boundary.value r h).2 Fin.elim0 else Classical.choice A.present) =
      (boundary.value sub visible).2 v
    rw [dite_eq_left active]
    have read := congrArg (fun value : (space A).At 0 => value.2 Fin.elim0)
      (boundary.natural sub q visible along)
    have exactRead : (boundary.value sub visible).2 v = (boundary.value (sub.thenDo q) along).2 Fin.elim0 :=
      (congrArg (boundary.value sub visible).2 (vertex_named v)).symm.trans read
    exact ((congrArg (fun value : (space A).At 0 => value.2 Fin.elim0)
      (boundary.congruent same along active)).symm.trans exactRead.symm)

private theorem empty_absent {d : Nat} (sub : CubeSub 0 d) :
    ¬ (Extent.formula (.bottom : Dimension 0)).holds sub := by
  intro holds
  have impossible := (Extent.formula_holds (.bottom : Dimension 0) sub).mp holds
  cases impossible

private def emptyBoundary (A : Presheaf.{m}) : Partial A (Extent.formula (.bottom : Dimension 0)) :=
  ⟨fun sub active => (empty_absent sub active).elim, fun sub _ active _ => (empty_absent sub active).elim,
    fun {_} {sub} {_} _ active _ => (empty_absent sub active).elim⟩

theorem lifts_onto_components {A B : Table.{m}} (map : TableMap A B)
    (lifts : CubeLifting.HasFillers map.cubical Cofibrations.original) :
    ∀ component, ∃ source, map.component source = component := by
  intro component
  let parameter := constantCube B (d := 0) component (Classical.choice B.present)
  let answer := lifts _ ⟨.bottom,rfl⟩ parameter (emptyBoundary (space A))
    (fun sub active => (empty_absent sub active).elim)
  exact ⟨answer.value.1, congrArg Prod.fst answer.over⟩

private abbrev facePair : Extent 1 := (Extent.newest 0 false).union (Extent.newest 0 true)

local instance faceDecision (side : Bool) {d : Nat} (sub : CubeSub 1 d) :
    Decidable ((Extent.newest 0 side).holds sub) := Extent.newestDecidable side sub

private def vertexBoundary (A : Table.{m}) (first next : A.Component) (x y : A.Label) :
    Partial (space A) facePair where
  value {e} sub _ := if (Extent.newest 0 false).holds sub then constantCube A (d := e) first x
    else constantCube A (d := e) next y
  natural sub further here _ := by
    rcases here with zero | one
    · simp only [ite_eq_left zero, ite_eq_left ((Extent.newest 0 false).stable zero further)]
      rfl
    · have later := (Extent.newest 0 true).stable one further
      simp only [ite_eq_right (fun zero => Extent.newest_disjoint sub zero one),
        ite_eq_right (fun zero => Extent.newest_disjoint (sub.thenDo further) zero later)]
      rfl
  congruent {_} {sub} {next} same _ _ := by
    by_cases before : (Extent.newest 0 false).holds sub
    · rw [ite_eq_left before, ite_eq_left (((Extent.newest 0 false).congruent same).mp before)]
    · rw [ite_eq_right before, ite_eq_right (fun later => before (((Extent.newest 0 false).congruent same).mpr later))]

private theorem evaluation_face {d : Nat} (side : Bool) (sub : CubeSub 1 d) (v : Vertex d)
    (present : (Extent.newest 0 side).holds sub) :
    VertexLabelKernel.evaluate v (sub 0) = side := by
  have visible := (Extent.newest 0 side).stable present (vertexSub v)
  exact (evaluate_closed (sub 0) v _).symm.trans
    (Extent.newest_evaluates side (sub.thenDo (vertexSub v)) visible (fun _ => false))

/-- The two-endpoint cubical lifting condition prevents a certified
    arrow from identifying different component labels. -/
theorem lifts_inj_components {A B : Table.{m}} (map : TableMap A B)
    (lifts : CubeLifting.HasFillers map.cubical Cofibrations.original) :
    ∀ {first next}, map.component first = map.component next → first = next := by
  intro first next agrees
  let x := Classical.choice A.present
  let y := Classical.choice A.present
  let parameter : (space B).At 1 :=
    (map.component first, fun vertex => if vertex 0 then map.label next y else map.label first x)
  let boundary := vertexBoundary A first next x y
  have over : CubeLifting.OnCube map.cubical parameter boundary := by
    intro e sub visible
    rcases visible with zero | one
    · change (map.cubical).apply (if (Extent.newest 0 false).holds sub then constantCube A first x
        else constantCube A next y) = _
      rw [ite_eq_left zero]
      exact Prod.ext rfl (funext fun v => ite_eq_right (fun positive => Bool.noConfusion ((evaluation_face false sub v zero).symm.trans positive)) |>.symm)
    · change (map.cubical).apply (if (Extent.newest 0 false).holds sub then constantCube A first x
        else constantCube A next y) = _
      rw [ite_eq_right (fun zero => Extent.newest_disjoint sub zero one)]
      exact Prod.ext agrees.symm (funext fun v => (ite_eq_left (evaluation_face true sub v one)).symm)
  let allowed := Cofibrations.original.union (Extent.newest_allowed 0 false) (Extent.newest_allowed 0 true)
  let line := lifts facePair allowed parameter boundary over
  have atFalse : (Extent.newest 0 false).holds (CubeSub.close (d := 0) false) := by decide
  have atTrue : (Extent.newest 0 true).holds (CubeSub.close (d := 0) true) := by decide
  have fromFalse := congrArg Prod.fst (line.agrees (CubeSub.close false) (.inl atFalse))
  have fromTrue := congrArg Prod.fst (line.agrees (CubeSub.close true) (.inr atTrue))
  change line.value.1 = (if (Extent.newest 0 false).holds (CubeSub.close (d := 0) false) then
    constantCube A (d := 0) first x else constantCube A next y).1 at fromFalse
  change line.value.1 = (if (Extent.newest 0 false).holds (CubeSub.close (d := 0) true) then
    constantCube A (d := 0) first x else constantCube A next y).1 at fromTrue
  rw [ite_eq_left atFalse] at fromFalse
  rw [ite_eq_right (fun apart => Extent.newest_disjoint _ apart atTrue)] at fromTrue
  exact fromFalse.symm.trans fromTrue

def sets : SortCategory.{m+1,m} where
  Obj := Type m
  Hom a b := a → b
  id _ := id
  thenDo first next := next ∘ first
  id_then _ := rfl
  then_id _ := rfl
  assoc _ _ _ := rfl

def componentFunctor : Functor (tables.{m}) (sets.{m}) where
  obj model := model.Component
  map arrow := arrow.component
  map_id _ := rfl
  map_comp _ _ := rfl

def pointFunctor : Functor (sets.{m}) (tables.{m}) where
  obj := discrete
  map arrow := ⟨arrow, fun _ _ => PUnit.unit⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def componentProjection : Transformation (Nerve.identity (tables.{m})) (componentFunctor.comp pointFunctor) where
  component := project
  natural _ := rfl

theorem point_component : pointFunctor.comp componentFunctor = Nerve.identity (sets.{m}) := rfl

/-- The component functor inverts every actual certified cubical
    arrow, using empty-face and two-endpoint fills. -/
noncomputable def componentInverse {A B : Table.{m}} (map : TableMap A B)
    (lifts : CubeLifting.HasFillers map.cubical Cofibrations.original) :
    Inverse (componentFunctor.map map) where
  inv label := Classical.choose (lifts_onto_components map lifts label)
  forward_inv := funext fun comp => lifts_inj_components map lifts
    (Classical.choose_spec (lifts_onto_components map lifts (map.component comp)))
  inv_forward := funext fun comp => Classical.choose_spec (lifts_onto_components map lifts comp)

section Endomorphisms

universe u v w x

/-- The unary operation is an actual arrow of the carrier category.
    In a table model this demands naturality in every cube degree. -/
structure Unary (D : SortCategory.{u,v}) where
  base : D.Obj
  operation : D.Hom base base

structure UnaryMap {D : SortCategory.{u,v}} (a b : Unary D) where
  base : D.Hom a.base b.base
  preserves : D.thenDo a.operation base = D.thenDo base b.operation

theorem UnaryMap.ext {D : SortCategory.{u,v}} {a b : Unary D} {first next : UnaryMap a b}
    (same : first.base = next.base) : first = next := by
  cases first
  cases next
  cases same
  rfl

def unaryCategory (D : SortCategory.{u,v}) : SortCategory.{max u v,v} where
  Obj := Unary D
  Hom := UnaryMap
  id a := ⟨D.id a.base, (D.then_id _).trans (D.id_then _).symm⟩
  thenDo {a b c} f g :=
    ⟨D.thenDo f.base g.base, (D.assoc _ _ _).symm.trans
      ((congrArg (fun arrow => D.thenDo arrow g.base) f.preserves).trans
        ((D.assoc _ _ _).trans ((congrArg (D.thenDo f.base) g.preserves).trans (D.assoc _ _ _).symm)))⟩
  id_then f := by
    obtain ⟨arrow, _⟩ := f
    change UnaryMap.mk _ _ = UnaryMap.mk arrow _
    exact UnaryMap.ext (D.id_then arrow)
  then_id f := by
    obtain ⟨arrow, _⟩ := f
    change UnaryMap.mk _ _ = UnaryMap.mk arrow _
    exact UnaryMap.ext (D.then_id arrow)
  assoc f g h := UnaryMap.ext (D.assoc f.base g.base h.base)

variable {D : SortCategory.{u,v}} {E : SortCategory.{w,x}}

def unaryFunctor (F : Functor D E) : Functor (unaryCategory D) (unaryCategory E) where
  obj a := ⟨F.obj a.base, F.map a.operation⟩
  map {_ _} arrow := ⟨F.map arrow.base, (F.map_comp _ _).symm.trans
    ((congrArg F.map arrow.preserves).trans (F.map_comp _ _))⟩
  map_id _ := UnaryMap.ext (F.map_id _)
  map_comp first next := UnaryMap.ext (F.map_comp first.base next.base)

def unaryProjection : Transformation (Nerve.identity (unaryCategory tables))
    ((unaryFunctor componentFunctor).comp (unaryFunctor pointFunctor)) where
  component model := ⟨project model.base, rfl⟩
  natural arrow := UnaryMap.ext (componentProjection.natural arrow.base)

def unaryInverse {a b : Unary D} (arrow : UnaryMap a b) (inverse : Inverse arrow.base) :
    Inverse (E := unaryCategory D) arrow where
  inv := ⟨inverse.inv, by
    apply Inverse.cancel_right inverse
    calc
      D.thenDo (D.thenDo b.operation inverse.inv) arrow.base = b.operation :=
        (D.assoc _ _ _).trans ((congrArg (D.thenDo b.operation) inverse.inv_forward).trans (D.then_id _))
      _ = D.thenDo (D.id _) b.operation := (D.id_then _).symm
      _ = D.thenDo (D.thenDo inverse.inv arrow.base) b.operation :=
        congrArg (fun early => D.thenDo early b.operation) inverse.inv_forward.symm
      _ = D.thenDo inverse.inv (D.thenDo arrow.base b.operation) := D.assoc _ _ _
      _ = D.thenDo inverse.inv (D.thenDo a.operation arrow.base) := congrArg (D.thenDo inverse.inv) arrow.preserves.symm
      _ = D.thenDo (D.thenDo inverse.inv a.operation) arrow.base := (D.assoc _ _ _).symm⟩
  forward_inv := UnaryMap.ext inverse.forward_inv
  inv_forward := UnaryMap.ext inverse.inv_forward

noncomputable def unaryComponentInverse {a b : Unary tables} (arrow : UnaryMap a b)
    (lifts : CubeLifting.HasFillers arrow.base.cubical Cofibrations.original) :
    Inverse ((unaryFunctor componentFunctor).map arrow) :=
  unaryInverse _ (componentInverse arrow.base lifts)

def coherentUnary (model : Unary (tables.{m})) : Map (space model.base) (space model.base) := model.operation.cubical

theorem coherentUnary_natural (model : Unary (tables.{m})) {d e : Nat} (value : (space model.base).At d)
    (sub : CubeSub d e) :
    (space model.base).restrict ((coherentUnary model).apply value) sub =
      (coherentUnary model).apply ((space model.base).restrict value sub) :=
  (coherentUnary model).natural value sub

end Endomorphisms

section Seed

universe u v

structure Seeded (D : SortCategory.{u,v}) (original : D.Obj) where
  model : Unary D
  chosen : D.Hom original model.base

abbrev SeededMap {D : SortCategory.{u,v}} {original : D.Obj} (a b : Seeded D original) :=
  {arrow : UnaryMap a.model b.model // D.thenDo a.chosen arrow.base = b.chosen}

def seededCategory (D : SortCategory.{u,v}) (original : D.Obj) : SortCategory.{max u v,v} where
  Obj := Seeded D original
  Hom := SeededMap
  id a := ⟨(unaryCategory D).id a.model, D.then_id _⟩
  thenDo first next :=
    ⟨(unaryCategory D).thenDo first.val next.val,
      (D.assoc _ _ _).symm.trans ((congrArg (fun arrow => D.thenDo arrow next.val.base) first.property).trans next.property)⟩
  id_then a := Subtype.ext ((unaryCategory D).id_then a.val)
  then_id a := Subtype.ext ((unaryCategory D).then_id a.val)
  assoc a b c := Subtype.ext ((unaryCategory D).assoc a.val b.val c.val)

variable (original : Table.{m})

set_option hygiene false in
local notation "Original" => seededCategory tables original
set_option hygiene false in
local notation "Components" => seededCategory sets original.Component

/-- Reflection retains the component map of the actual strict seed
    arrow, along with the operation induced on components. -/
def reflectSeeded : Functor Original Components where
  obj m := ⟨(unaryFunctor componentFunctor).obj m.model, m.chosen.component⟩
  map move := ⟨(unaryFunctor componentFunctor).map move.val, congrArg TableMap.component move.property⟩
  map_id _ := Subtype.ext rfl
  map_comp _ _ := Subtype.ext rfl

def includeSeeded : Functor Components Original where
  obj m := ⟨(unaryFunctor pointFunctor).obj m.model, ⟨m.chosen, fun _ _ => PUnit.unit⟩⟩
  map {_ b} move := ⟨(unaryFunctor pointFunctor).map move.val, by
    cases move with | mk arrow followed =>
      exact congrArg (fun component : original.Component → b.model.base =>
        (⟨component, fun _ _ => PUnit.unit⟩ : TableMap original (discrete b.model.base))) followed⟩
  map_id _ := Subtype.ext rfl
  map_comp _ _ := Subtype.ext rfl

theorem seeded_reflection_retraction :
    (includeSeeded original).comp (reflectSeeded original) = Nerve.identity (Components) := rfl

/-- The reflector unit is a strict map in the actual seed comma
    category, even though its original seed is kept fixed. -/
def seededProjection :
    Transformation (Nerve.identity (Original)) ((reflectSeeded original).comp (includeSeeded original)) where
  component m := ⟨unaryProjection.component m.model, rfl⟩
  natural move := Subtype.ext (unaryProjection.natural move.val)

noncomputable def seededProjection_certified (cof : Cofibrations) (m : (Original).Obj) :
    CubeLifting.HasFillers (((seededProjection original).component m).val.base.cubical) cof :=
  project_lifts cof m.model.base

private def seededInverse {D : SortCategory.{u,v}} {s : D.Obj} {a b : Seeded D s}
    (move : SeededMap a b) (inverse : Inverse (E := unaryCategory D) move.val) :
    Inverse (E := seededCategory D s) move where
  inv := ⟨inverse.inv, by
    have atFirst : D.thenDo move.val.base inverse.inv.base = D.id a.model.base :=
      congrArg UnaryMap.base inverse.forward_inv
    exact (congrArg (fun map => D.thenDo map inverse.inv.base) move.property.symm).trans
      ((D.assoc _ _ _).trans ((congrArg (D.thenDo a.chosen) atFirst).trans (D.then_id _)))⟩
  forward_inv := Subtype.ext inverse.forward_inv
  inv_forward := Subtype.ext inverse.inv_forward

noncomputable def seededComponentInverse {a b : (Original).Obj} (move : (Original).Hom a b)
    (lifts : CubeLifting.HasFillers move.val.base.cubical Cofibrations.original) :
    Inverse ((reflectSeeded original).map move) :=
  seededInverse _ (unaryComponentInverse move.val lifts)

end Seed

universe u v

def forgetUnary (D : SortCategory.{u,v}) : Functor (unaryCategory D) D where
  obj := Unary.base
  map := UnaryMap.base
  map_id _ := rfl
  map_comp _ _ := rfl

theorem reduct_compatible :
    (forgetUnary (tables.{m})).comp componentFunctor =
      (unaryFunctor componentFunctor).comp (forgetUnary (sets.{m})) :=
  rfl

section ActualRows

open LedgerIteration ConstructorCharts ScheduledTarget
open DerivedSeedObstruction (accepted operation terminalModel)

private def constantDiagram {J : SortCategory.{0,0}} (_example : Diagram.{0,0,0} J)
    (carrier : Presheaf.{0}) : Diagram.{0,0,0} J where
  carrier _ := carrier
  arrow _ := Map.identityMap _
  identity _ := rfl
  compose _ _ _ := rfl

private noncomputable abbrev actualCarrier (model : Table.{0}) :=
  constantDiagram terminalModel.carrier (space model)

private theorem only_operation (op : accepted.signature.Operation) : op = operation := by
  rcases op with ⟨root, instanceName⟩
  cases root
  cases instanceName
  rfl

private def writtenSlot : (accepted.signature.head operation).inputs.scope.Variable := .inr PUnit.unit

/-- The actual accepted unary row head can read the zero-cube value
    of a natural table operation. Its higher coherence is specified
    by the table operation, not by a separate rule of the raw signature. -/
noncomputable def actualRows (model : Unary tables.{0}) : accepted.Rows (actualCarrier model.base) where
  Row _ := (space model.base).At 0
  input {op} row slot := by
    cases only_operation op
    rcases slot with no | yes
    · exact no.elim
    · exact row
  output {op} row := by
    cases only_operation op
    exact (coherentUnary model).apply row

theorem actual_full (model : Unary tables.{0}) : accepted.Full (actualRows model) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro op first next same
    cases only_operation op
    exact congrArg (coherentUnary model).apply (same writtenSlot)
  · intro op env checks
    cases only_operation op
    refine ⟨env writtenSlot, ?_⟩
    rintro (no | yes)
    · exact no.elim
    · cases yes
      rfl
  · intro op row guard
    cases only_operation op
    rcases guard with no | ⟨_, impossible⟩
    · exact no.elim
    · cases impossible
  · intro i d law
    cases law with
    | index name => exact name.elim
    | endpoint name _ => exact name.elim

theorem actual_separated (model : Unary tables.{0}) : RowImage.Separated (actualRows model) := by
  intro op first next same
  cases only_operation op
  exact same writtenSlot

noncomputable def actualStrict {a b : Unary tables.{0}} (move : UnaryMap a b) :
    RowImage.Strict (actualRows a) (actualRows b) where
  fst := ⟨fun _ => move.base.cubical, fun _ _ => rfl⟩
  snd :=
    { row := fun row => move.base.cubical.apply row
      input := by
        intro op row slot
        cases only_operation op
        rcases slot with no | yes
        · exact no.elim
        · rfl
      output := by
        intro op row
        cases only_operation op
        exact (congrArg (fun (f : TableMap a.base b.base) => f.cubical.apply row) move.preserves).symm }

/-- A strict arrow of the actual unary row models determines a
    cubically natural algebra arrow, since table maps are read from
    their vertices. -/
noncomputable def actualDecode {a b : Unary tables.{0}}
    (move : RowImage.Strict (actualRows a) (actualRows b)) : UnaryMap a b where
  base := TableMap.decode (move.1.component ())
  preserves := by
    apply TableMap.eq_at_vertices
    intro row
    change (TableMap.decode (move.1.component ())).cubical.apply (a.operation.cubical.apply row) =
      b.operation.cubical.apply ((TableMap.decode (move.1.component ())).cubical.apply row)
    have read := TableMap.cubical_decode (move.1.component ())
    have input : move.2.row (op := operation) row = (move.1.component ()).apply row :=
      move.2.input (op := operation) row writtenSlot
    exact (congrArg (fun f : Map (space a.base) (space b.base) =>
      f.apply (a.operation.cubical.apply row)) read).trans
      ((move.2.output (op := operation) row).symm.trans
        (congrArg b.operation.cubical.apply
          (input.trans (congrArg (fun f : Map (space a.base) (space b.base) =>
            f.apply row) read).symm)))

theorem actual_decode_strict {a b : Unary tables.{0}} (move : UnaryMap a b) :
    actualDecode (actualStrict move) = move :=
  UnaryMap.ext (TableMap.decode_cubical move.base)

theorem actual_strict_decode {a b : Unary tables.{0}}
    (move : RowImage.Strict (actualRows a) (actualRows b)) : actualStrict (actualDecode move) = move := by
  apply RowImage.Strict.ext (actual_separated b)
  apply DiagramMap.ext_components
  intro label d point
  cases label
  exact congrArg (fun f : Map (space a.base) (space b.base) => f.apply point)
    (TableMap.cubical_decode (move.1.component ()))

end ActualRows

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CoherentTableSeedComparison
