import CubicalSignatureGuardDiagramLimits

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CoherentArityModels.Laws.GuardLifting.AssignmentFamilies.Prescribed.DiagramLimits.Compactness

universe m

/-- A chosen well-order of coordinate addresses. The argument also
    works at limit addresses, with no countability requirement. -/
structure Enumeration (I : Type m) where
  earlier : I → I → Prop
  founded : WellFounded earlier
  trans : ∀ {i j k}, earlier i j → earlier j k → earlier i k
  compare : ∀ i j, i = j ∨ earlier i j ∨ earlier j i

namespace Enumeration

variable {I : Type m} (order : Enumeration I)

private theorem largest (nodes : List I) :
    nodes = [] ∨ ∃ last ∈ nodes, ∀ i ∈ nodes, i = last ∨ order.earlier i last := by
  induction nodes with
  | nil => exact .inl rfl
  | cons first rest ih =>
    apply Or.inr
    rcases ih with isEmpty | ⟨last,member,maximal⟩
    · subst rest
      exact ⟨first,List.mem_cons_self,fun i seen => .inl (List.mem_singleton.mp seen)⟩
    · rcases order.compare first last with same | before | after
      · subst last
        exact ⟨first,List.mem_cons_self,fun i seen => (List.mem_cons.mp seen).elim Or.inl (maximal i)⟩
      · exact ⟨last,List.mem_cons_of_mem _ member,
          fun i seen => (List.mem_cons.mp seen).elim (fun h => .inr (h ▸ before)) (maximal i)⟩
      · refine ⟨first,List.mem_cons_self,?_⟩
        intro i seen
        rcases List.mem_cons.mp seen with same | earlier
        · exact .inl same
        · rcases maximal i earlier with same | lower
          · exact .inr (same ▸ after)
          · exact .inr (order.trans lower after)

end Enumeration

section Problem

variable {I : Type m} (order : Enumeration I) (Value : I → Type m)

/-- Constraints may depend on dependent values of several coordinates.
    The finite support is part of the interface. -/
structure Constraint where
  support : List I
  holds : (∀ i, Value i) → Prop
  transfer : ∀ {source target}, (∀ i ∈ support, source i = target i) → holds source → holds target

def Satisfies (values : ∀ i, Value i) (conditions : List (Constraint Value)) : Prop :=
  ∀ condition ∈ conditions, condition.holds values

def FiniteSatisfiable (collection : Constraint Value → Prop) : Prop :=
  ∀ conditions : List (Constraint Value), (∀ condition ∈ conditions, collection condition) →
    ∃ values : ∀ i, Value i, Satisfies Value values conditions

variable (collection : Constraint Value → Prop)

private structure Request (i : I) where
  conditions : List (Constraint Value)
  active : ∀ condition ∈ conditions, collection condition
  pinned : List I
  earlier : ∀ j ∈ pinned, order.earlier j i

private abbrev Prior (i : I) := ∀ j, order.earlier j i → Value j

private def Matches {i : I} (previous : Prior order Value i)
    (request : Request order Value collection i) (values : ∀ j, Value j) : Prop :=
  Satisfies Value values request.conditions ∧
    ∀ j (member : j ∈ request.pinned), values j = previous j (request.earlier j member)

private def Viable {i : I} (previous : Prior order Value i) (value : Value i) : Prop :=
  ∀ request : Request order Value collection i, ∃ values, Matches order Value collection previous request values ∧
    values i = value

private def fuse {i : I} (requests : List (Request order Value collection i)) :
    Request order Value collection i where
  conditions := requests.flatMap Request.conditions
  active condition present := by
    obtain ⟨individual,_,listed⟩ := List.mem_flatMap.mp present
    exact individual.active condition listed
  pinned := requests.flatMap Request.pinned
  earlier key present := by
    obtain ⟨individual,_,listed⟩ := List.mem_flatMap.mp present
    exact individual.earlier key listed

private theorem matches_component {i : I} {previous : Prior order Value i} {values : ∀ j, Value j}
    {requests : List (Request order Value collection i)} {test : Request order Value collection i}
    (member : test ∈ requests) (solved : Matches order Value collection previous (fuse order Value collection requests) values) :
    Matches order Value collection previous test values :=
  ⟨fun condition listed => solved.1 condition (List.mem_flatMap.mpr ⟨test,member,listed⟩),
    fun key listed => solved.2 key (List.mem_flatMap.mpr ⟨test,member,listed⟩)⟩

/-- A finite catalogue guarantees a viable value once the previous
    choices jointly preserve all finite tests. -/
private theorem viable_choice {i : I} (previous : Prior order Value i)
    (catalogue : List (Value i)) (complete : ∀ value, value ∈ catalogue)
    (possible : ∀ test : Request order Value collection i, ∃ values,
      Matches order Value collection previous test values) :
    ∃ value, Viable order Value collection previous value := by
  classical
  apply Classical.byContradiction
  intro none
  have obstruction (value : Value i) : ∃ test : Request order Value collection i,
      ¬ ∃ values, Matches order Value collection previous test values ∧ values i = value :=
    Classical.not_forall.mp (fun adequate => none ⟨value,adequate⟩)
  let blockers value := Classical.choose (obstruction value)
  obtain ⟨values,holds⟩ := possible (fuse order Value collection (catalogue.map blockers))
  have listed : blockers (values i) ∈ catalogue.map blockers :=
    List.mem_map.mpr ⟨values i,complete (values i),rfl⟩
  exact (Classical.choose_spec (obstruction (values i)))
    ⟨values,matches_component order Value collection listed holds,rfl⟩

variable (available : FiniteSatisfiable Value collection)

private noncomputable def selectValue (i : I) (previous : Prior order Value i) : Value i := by
  classical
  exact if valid : ∃ value, Viable order Value collection previous value then Classical.choose valid
    else Classical.choose (available [] (by simp)) i

/-- The chosen tuple is defined by genuine well-founded recursion. -/
private noncomputable def selected : ∀ i, Value i :=
  order.founded.fix (selectValue order Value collection available)

private theorem selected_eq (i : I) :
    selected order Value collection available i =
      selectValue order Value collection available i (fun j _ => selected order Value collection available j) :=
  WellFounded.fix_eq order.founded _ i

private theorem selected_viable (catalogue : ∀ i, List (Value i))
    (complete : ∀ i value, value ∈ catalogue i) (i : I) :
    Viable order Value collection (fun j _ => selected order Value collection available j)
      (selected order Value collection available i) := by
  classical
  induction i using order.founded.induction with
  | h i earlier =>
    have possible (test : Request order Value collection i) : ∃ values,
        Matches order Value collection (fun j _ => selected order Value collection available j) test values := by
      rcases order.largest test.pinned with empty | ⟨last,member,top⟩
      · obtain ⟨values,holds⟩ := available test.conditions test.active
        exact ⟨values,holds,fun _ present => by rw [empty] at present; cases present⟩
      · let prior : Request order Value collection last := {
          conditions := test.conditions
          active := test.active
          pinned := test.pinned.filter (fun j => decide (order.earlier j last))
          earlier := fun j yes => of_decide_eq_true (List.mem_filter.mp yes).2 }
        obtain ⟨values,holds,onLast⟩ := earlier last (test.earlier last member) prior
        refine ⟨values,holds.1,?_⟩
        intro j present
        rcases top j present with same | before
        · subst j
          exact onLast
        · exact holds.2 j (List.mem_filter.mpr ⟨present,decide_eq_true before⟩)
    have valid := viable_choice order Value collection
      (fun j _ => selected order Value collection available j) (catalogue i) (complete i) possible
    rw [selected_eq order Value collection available i]
    unfold selectValue
    rw [dite_eq_left valid]
    exact Classical.choose_spec valid

include order available in
/-- Finite-domain compactness on an explicitly well-ordered set of
    possibly dependent variables, for arbitrary finitely supported constraints. -/
theorem compact (catalogue : ∀ i, List (Value i)) (complete : ∀ i value, value ∈ catalogue i) :
    ∃ values : ∀ i, Value i, ∀ test, collection test → test.holds values := by
  classical
  let values := selected order Value collection available
  refine ⟨values,?_⟩
  intro test active
  rcases order.largest test.support with empty | ⟨last,member,top⟩
  · obtain ⟨witness,holds⟩ := available [test]
      (fun condition appears => (List.mem_singleton.mp appears).symm ▸ active)
    exact test.transfer (fun i present => by rw [empty] at present; cases present)
      (holds test List.mem_cons_self)
  · let request : Request order Value collection last := {
      conditions := [test]
      active := fun condition appears => (List.mem_singleton.mp appears).symm ▸ active
      pinned := test.support.filter (fun j => decide (order.earlier j last))
      earlier := fun j yes => of_decide_eq_true (List.mem_filter.mp yes).2 }
    obtain ⟨witness,holds,onLast⟩ :=
      selected_viable order Value collection available catalogue complete last request
    apply test.transfer (source := witness) (target := values) _ (holds.1 test List.mem_cons_self)
    intro i appears
    rcases top i appears with same | before
    · subst i
      exact onLast
    · exact holds.2 i (List.mem_filter.mpr ⟨appears,decide_eq_true before⟩)

end Problem

section Diagrams

variable {X : Presheaf.{m}} {I : Type m} (diagram : DiagramLimits.Diagram X I)

abbrev Fibre (point : X.At 0) (i : I) :=
  {cube : (diagram.stage i).At 0 // (diagram.projection i).apply cube = point}

/-- Retain the actual arrow address, including its source and target
    and any distinctions between parallel maps. -/
structure EdgeAddress where
  lower : I
  upper : I
  arrow : diagram.Arrow lower upper

variable {diagram} in
def EdgeAddress.holds (edge : EdgeAddress diagram) {point : X.At 0} (values : ∀ i, Fibre diagram point i) : Prop :=
  (diagram.transition edge.arrow).apply (values edge.upper).val = (values edge.lower).val

variable {diagram} in
def EdgeAddress.constraint (edge : EdgeAddress diagram) (point : X.At 0) : Constraint (Fibre diagram point) where
  support := [edge.lower,edge.upper]
  holds := edge.holds
  transfer {source target} same satisfies := by
    have upper := congrArg Subtype.val (same edge.upper (by simp))
    have lower := congrArg Subtype.val (same edge.lower (by simp))
    exact (congrArg (diagram.transition edge.arrow).apply upper).symm.trans (satisfies.trans lower)

/-- Every finite list of arrow equations has a compatible choice
    of actual zero lifts. The empty list also checks that each
    coordinate has an available zero lift. -/
def FiniteEdgeLifts (point : X.At 0) : Prop :=
  ∀ edges : List (EdgeAddress diagram), ∃ values : ∀ i, Fibre diagram point i,
    ∀ edge ∈ edges, edge.holds values

private theorem edge_finitely_satisfiable (point : X.At 0)
    (available : FiniteEdgeLifts diagram point) :
    FiniteSatisfiable (Fibre diagram point)
      (fun test => ∃ edge : EdgeAddress diagram, edge.constraint point = test) := by
  classical
  intro tests permitted
  let choose (test : {item // item ∈ tests}) := Classical.choose (permitted test.val test.property)
  obtain ⟨values,holds⟩ := available (tests.attach.map choose)
  refine ⟨values,?_⟩
  intro test present
  let named : {item // item ∈ tests} := ⟨test,present⟩
  have printed : (choose named).constraint point = test := Classical.choose_spec (permitted test present)
  have accepted : (choose named).holds values :=
    holds (choose named) (List.mem_map.mpr ⟨named,List.mem_attach tests named,rfl⟩)
  change ((choose named).constraint point).holds values at accepted
  rw [printed] at accepted
  exact accepted

theorem finite_edges_of_coherent (point : X.At 0)
    (existsTuple : Nonempty {values : diagram.Tuple 0 // values.parameter = point}) :
    FiniteEdgeLifts diagram point := by
  intro edges
  obtain ⟨⟨values,over⟩⟩ := existsTuple
  exact ⟨fun i => ⟨values.entries i,(values.over i).trans over⟩,fun edge _ => values.links edge.arrow⟩

/-- Compactness for the actual diagram. One coherent tuple exists
    exactly when every finite system of its original arrow equations
    can be satisfied in the given finite coordinate fibres. -/
theorem coherent_iff_finite_edges (order : Enumeration I) (point : X.At 0)
    (catalogue : ∀ i, List (Fibre diagram point i))
    (complete : ∀ i value, value ∈ catalogue i) :
    Nonempty {values : diagram.Tuple 0 // values.parameter = point} ↔ FiniteEdgeLifts diagram point := by
  constructor
  · exact finite_edges_of_coherent diagram point
  · intro available
    obtain ⟨values,holds⟩ := compact order (Fibre diagram point)
      (fun test => ∃ edge : EdgeAddress diagram, edge.constraint point = test)
      (edge_finitely_satisfiable diagram point available) catalogue complete
    refine ⟨⟨⟨point,fun i => (values i).val,fun i => (values i).property,?_⟩,rfl⟩⟩
    intro i j arrow
    let edge : EdgeAddress diagram := ⟨i,j,arrow⟩
    exact holds (edge.constraint point) ⟨edge,rfl⟩

theorem fillers_iff_finite_edges (order : Enumeration I)
    (presentations : ∀ i, VertexPresentation (diagram.projection i))
    (catalogues : ∀ point : X.At 0, ∀ i, List (Fibre diagram point i))
    (complete : ∀ point i value, value ∈ catalogues point i) :
    Nonempty (CubeLifting.HasFillers diagram.limitProjection Cofibrations.original) ↔
      ∀ point : X.At 0, FiniteEdgeLifts diagram point := by
  rw [diagram.fillers_iff presentations]
  exact ⟨fun full point => finite_edges_of_coherent diagram point (full point),
    fun finite point => (coherent_iff_finite_edges diagram order point
      (catalogues point) (complete point)).mpr (finite point)⟩

/-- The full restriction to any finite list of object addresses
    has a compatible zero tuple, with all its actual arrows retained. -/
def FiniteSubdiagramLifts (point : X.At 0) : Prop :=
  ∀ nodes : List I, Nonempty {values :
    (diagram.reindex (fun node : {i // i ∈ nodes} => node.val)).Tuple 0 // values.parameter = point}

theorem finite_edges_of_finite_subdiagrams (point : X.At 0)
    (available : FiniteSubdiagramLifts diagram point) : FiniteEdgeLifts diagram point := by
  classical
  have each (i : I) : Nonempty (Fibre diagram point i) := by
    obtain ⟨value,over⟩ := available [i]
    let member : {j // j ∈ [i]} := ⟨i,List.mem_cons_self⟩
    exact ⟨⟨value.entries member,(value.over member).trans over⟩⟩
  intro edges
  let nodes := edges.flatMap (fun edge => [edge.lower,edge.upper])
  obtain ⟨tuple,over⟩ := available nodes
  let choice (i : I) : Fibre diagram point i :=
    if inside : i ∈ nodes then
      ⟨tuple.entries ⟨i,inside⟩,(tuple.over ⟨i,inside⟩).trans over⟩
    else Classical.choice (each i)
  refine ⟨choice,?_⟩
  intro edge listed
  have lower : edge.lower ∈ nodes := List.mem_flatMap.mpr ⟨edge,listed,by simp⟩
  have upper : edge.upper ∈ nodes := List.mem_flatMap.mpr ⟨edge,listed,by simp⟩
  have linked := tuple.links (i := ⟨edge.lower,lower⟩) (j := ⟨edge.upper,upper⟩) edge.arrow
  unfold EdgeAddress.holds choice
  rw [dite_eq_left lower,dite_eq_left upper]
  exact linked

theorem finite_subdiagrams_of_coherent (point : X.At 0)
    (full : Nonempty {values : diagram.Tuple 0 // values.parameter = point}) :
    FiniteSubdiagramLifts diagram point := by
  intro nodes
  obtain ⟨values,over⟩ := full
  exact ⟨⟨(diagram.reindexLimit (fun node : {i // i ∈ nodes} => node.val)).apply values,over⟩⟩

theorem coherent_iff_finite_subdiagrams (order : Enumeration I) (point : X.At 0)
    (catalogue : ∀ i, List (Fibre diagram point i))
    (complete : ∀ i value, value ∈ catalogue i) :
    Nonempty {values : diagram.Tuple 0 // values.parameter = point} ↔ FiniteSubdiagramLifts diagram point :=
  ⟨finite_subdiagrams_of_coherent diagram point,fun finite =>
    (coherent_iff_finite_edges diagram order point catalogue complete).mpr
      (finite_edges_of_finite_subdiagrams diagram point finite)⟩

theorem fillers_iff_finite_subdiagrams (order : Enumeration I)
    (presentations : ∀ i, VertexPresentation (diagram.projection i))
    (catalogues : ∀ point : X.At 0, ∀ i, List (Fibre diagram point i))
    (complete : ∀ point i value, value ∈ catalogues point i) :
    Nonempty (CubeLifting.HasFillers diagram.limitProjection Cofibrations.original) ↔
      ∀ point : X.At 0, FiniteSubdiagramLifts diagram point := by
  rw [diagram.fillers_iff presentations]
  exact ⟨fun full point => finite_subdiagrams_of_coherent diagram point (full point),
    fun finite point => (coherent_iff_finite_subdiagrams diagram order point
      (catalogues point) (complete point)).mpr (finite point)⟩

end Diagrams

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CoherentArityModels.Laws.GuardLifting.AssignmentFamilies.Prescribed.DiagramLimits.Compactness
