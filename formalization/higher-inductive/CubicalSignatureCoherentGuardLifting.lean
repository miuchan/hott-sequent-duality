import CubicalSignatureCoherentTableLaws

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CoherentArityModels.Laws.GuardLifting

open BoundSides (CubeSub)
open CoherentTableSeedComparison (TableMap space project sets)
open VertexLabelKernel (Vertex pre evaluate_subst pre_congruent)
open RoofLocalization (Functor Transformation Inverse)
open RoofNerves

universe m

variable {profile : Profile.{m}}
  {Variable : profile.SortName → Type m} {d : Nat}

abbrev LabelEnv (model : Algebra profile) (Variable : profile.SortName → Type m) :=
  ∀ sort, Variable sort → (model.carrier sort).Label

def componentsOf (model : Algebra profile) (env : TableEnv model Variable d) :
    ComponentEnv ((reflect profile).obj model) Variable :=
  fun sort name => (env sort name).1

def labelsAt (model : Algebra profile) (env : TableEnv model Variable d) (vertex : Vertex d) :
    LabelEnv model Variable :=
  fun sort name => (env sort name).2 vertex

def assemble (model : Algebra profile) (component : ComponentEnv ((reflect profile).obj model) Variable)
    (labels : Vertex d → LabelEnv model Variable) : TableEnv model Variable d :=
  fun sort name => (component sort name,fun vertex => labels vertex sort name)

/-- Evaluate the label tree using the actual component value of each
    child to select the operation's label function. -/
def labelValue (model : Algebra profile) (component : ComponentEnv ((reflect profile).obj model) Variable)
    (labels : LabelEnv model Variable) :
    ∀ {sort}, Term profile Variable sort → (model.carrier sort).Label
  | sort, .var name => labels sort name
  | _, .apply op slots => (model.operation op).label
      (fun slot => (slots slot).componentValue ((reflect profile).obj model) component)
      (fun slot => labelValue model component labels (slots slot))

/-- Cubical evaluation at a vertex retains the entire component
    evaluation, including the dependent tuple of operation inputs. -/
theorem reads_label (model : Algebra profile) (env : TableEnv model Variable d)
    (vertex : Vertex d) {sort} (term : Term profile Variable sort) :
    (term.tableValue model env).2 vertex =
      labelValue model (componentsOf model env) (labelsAt model env vertex) term := by
  induction term with
  | var _ => rfl
  | apply op inputs ih =>
    have first := funext (fun slot => Term.reads_component model env (inputs slot))
    exact (congrArg (fun components => (model.operation op).label components
      (fun slot => ((inputs slot).tableValue model env).2 vertex)) first).trans
      (congrArg ((model.operation op).label
        (fun slot => (inputs slot).componentValue ((reflect profile).obj model) (componentsOf model env))) (funext ih))

section Premises

variable (law : Law profile) (model : Algebra profile)
  (component : ComponentEnv ((reflect profile).obj model) law.Variable)

def ComponentPremises : Prop :=
  ∀ p, (law.premise p).left.componentValue ((reflect profile).obj model) component =
    (law.premise p).right.componentValue ((reflect profile).obj model) component

def LabelPremises (labels : LabelEnv model law.Variable) : Prop :=
  ∀ p, labelValue model component labels (law.premise p).left =
    labelValue model component labels (law.premise p).right

def CubePremises (env : TableEnv model law.Variable d) : Prop :=
  ∀ p, (law.premise p).left.tableValue model env = (law.premise p).right.tableValue model env

/-- The simultaneous system splits into equations on components
    and independent systems of simultaneous equations at each vertex. -/
theorem cube_premises_iff (env : TableEnv model law.Variable d) :
    CubePremises law model env ↔
      ComponentPremises law model (componentsOf model env) ∧
        ∀ vertex : Vertex d, LabelPremises law model (componentsOf model env) (labelsAt model env vertex) := by
  constructor
  · intro checked
    constructor
    · intro p
      exact (Term.reads_component model env (law.premise p).left).symm.trans
        ((congrArg Prod.fst (checked p)).trans (Term.reads_component model env (law.premise p).right))
    · intro vertex p
      exact (reads_label model env vertex (law.premise p).left).symm.trans
        ((congrArg (fun output => output.2 vertex) (checked p)).trans
          (reads_label model env vertex (law.premise p).right))
  · rintro ⟨components,labels⟩ p
    exact Prod.ext ((Term.reads_component model env (law.premise p).left).trans
      ((components p).trans (Term.reads_component model env (law.premise p).right).symm))
      (funext fun vertex => (reads_label model env vertex (law.premise p).left).trans
        ((labels vertex p).trans (reads_label model env vertex (law.premise p).right).symm))

abbrev LabelsSolving := {labels : LabelEnv model law.Variable // LabelPremises law model component labels}

def HasCubeLift (d : Nat) : Prop :=
  ∃ env : TableEnv model law.Variable d, componentsOf model env = component ∧ CubePremises law model env

/-- One simultaneous solution, rather than isolated witnesses for
    individual premises, is precisely what a full-cube lift requires.
    It can be copied to all vertices of any cube. -/
theorem cube_lift_iff (d : Nat) :
    HasCubeLift law model component d ↔
      ComponentPremises law model component ∧ Nonempty (LabelsSolving law model component) := by
  constructor
  · rintro ⟨env,exact,checked⟩
    have found := (cube_premises_iff law model env).mp checked
    exact ⟨exact ▸ found.1, ⟨labelsAt model env (fun _ => false), exact ▸ found.2 (fun _ => false)⟩⟩
  · rintro ⟨compatible,⟨found⟩⟩
    let env := assemble (d := d) model component (fun _ => found.val)
    exact ⟨env,rfl,(cube_premises_iff law model env).mpr ⟨compatible,fun _ => found.property⟩⟩

/-- Every component match admits a full-cube match exactly when
    each matched component assignment admits simultaneous labels. -/
def LiftsGuards : Prop :=
  ∀ component : ComponentEnv ((reflect profile).obj model) law.Variable,
    ComponentPremises law model component → Nonempty (LabelsSolving law model component)

theorem lifts_guards_iff : LiftsGuards law model ↔
    ∀ (component : ComponentEnv ((reflect profile).obj model) law.Variable),
      ComponentPremises law model component → ∀ d, HasCubeLift law model component d :=
  ⟨fun lifts comp fixed d => (cube_lift_iff law model comp d).mpr ⟨fixed,lifts comp fixed⟩,
    fun gives comp fixed => ((cube_lift_iff law model comp 0).mp (gives comp fixed 0)).2⟩

end Premises

section SolutionPresheaves

variable (law : Law profile) (model : Algebra profile)
  (component : ComponentEnv ((reflect profile).obj model) law.Variable)

structure CubeSolution (d : Nat) where
  environment : TableEnv model law.Variable d
  assigns : componentsOf model environment = component
  checked : CubePremises law model environment

namespace CubeSolution

variable {law model component}

theorem ext {first next : CubeSolution law model component d} (agrees : first.environment = next.environment) :
    first = next := by
  cases first
  cases next
  cases agrees
  rfl

def restrict {e : Nat} (cube : CubeSolution law model component d) (sub : CubeSub d e) :
    CubeSolution law model component e where
  environment := fun sort name => (space (model.carrier sort)).restrict (cube.environment sort name) sub
  assigns := cube.assigns
  checked p :=
    (Term.value_restrict model cube.environment sub (law.premise p).left).symm.trans
      ((congrArg (fun value => (space (model.carrier (law.premise p).sort)).restrict value sub)
        (cube.checked p)).trans (Term.value_restrict model cube.environment sub (law.premise p).right))

end CubeSolution

def cubeSolutions : Presheaf.{m} where
  At := CubeSolution law model component
  restrict cube sub := cube.restrict sub
  identity cube := CubeSolution.ext rfl
  compose cube first next := CubeSolution.ext (funext fun sort => funext fun name =>
    (space (model.carrier sort)).compose (cube.environment sort name) first next)
  congruent := by
    intro d e cube first next same
    exact CubeSolution.ext (funext fun sort => funext fun name =>
      (space (model.carrier sort)).congruent (cube.environment sort name) same)

def labelSolutions : Presheaf.{m} where
  At d := Vertex d → LabelsSolving law model component
  restrict labels sub vertex := labels (pre sub vertex)
  identity _ := rfl
  compose labels first next := funext fun vertex => congrArg labels
    (funext fun name => (evaluate_subst (first name) next vertex).symm)
  congruent := by
    intro d e labels first next same
    exact funext fun vertex => congrArg labels (pre_congruent same vertex)

private def readCube (cube : CubeSolution law model component d) : Vertex d → LabelsSolving law model component :=
  fun vertex => ⟨labelsAt model cube.environment vertex,
    Eq.mp (congrArg (fun selected => LabelPremises law model selected (labelsAt model cube.environment vertex))
      cube.assigns) (((cube_premises_iff law model cube.environment).mp cube.checked).2 vertex)⟩

private def writeCube (matched : ComponentPremises law model component) (table : Vertex d → LabelsSolving law model component) :
    CubeSolution law model component d :=
  let env := assemble model component (fun vertex => (table vertex).val)
  ⟨env,rfl,(cube_premises_iff law model env).mpr ⟨matched,fun vertex => (table vertex).property⟩⟩

/-- Over a matched component assignment the actual solution
    presheaf is exactly the table of simultaneous label solutions.
    The inverse maps commute with every signed substitution. -/
def solutionsIso (matched : ComponentPremises law model component) :
    ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps.Iso
      (cubeSolutions law model component) (labelSolutions law model component) where
  forward := ⟨readCube law model component, fun _ _ =>
    funext fun _ => Subtype.ext rfl⟩
  backward := ⟨writeCube law model component matched, fun _ _ => CubeSolution.ext rfl⟩
  backward_forward cube := CubeSolution.ext (funext fun sort => funext fun name =>
    Prod.ext (congrArg (fun env => env sort name) cube.assigns.symm) rfl)
  forward_backward _ := funext fun _ => Subtype.ext rfl

private abbrev pointTable : CoherentTableSeedComparison.Table.{m} :=
  CoherentTableSeedComparison.discrete (PUnit : Type m)

private theorem anyPoint {e : Nat} (first next : (space (pointTable.{m})).At e) : first = next :=
  Prod.ext (Subsingleton.elim (α := PUnit) _ _) (funext fun _ => Subsingleton.elim (α := PUnit) _ _)

def solutionProjection : Map (cubeSolutions law model component) (space (pointTable.{m})) :=
  ⟨fun _ => (PUnit.unit,fun _ => PUnit.unit), fun _ _ => rfl⟩

/-- A simultaneous label solution provides actual chosen fills for
    every allowed relative face of the full guard solution presheaf. -/
noncomputable def solutionFillers (cof : Cofibrations)
    (matched : ComponentPremises law model component) (found : Nonempty (LabelsSolving law model component)) :
    ProfileCompiler.Independent.PrefixLimits.CoverModels.CubeLifting.HasFillers
      (solutionProjection law model component) cof := by
  open ProfileCompiler.Independent.PrefixLimits.CoverModels in
  intro d extent allowed parameter boundary _
  let isom := solutionsIso law model component matched
  let table : CoherentTableSeedComparison.Table.{m} := ⟨PUnit,LabelsSolving law model component,found⟩
  let asTable : Map (cubeSolutions law model component) (space table) :=
    ⟨fun point => (PUnit.unit,isom.forward.apply point),fun value probe =>
      Prod.ext rfl (isom.forward.natural value probe)⟩
  let presented := CubeLifting.mapPartial asTable boundary
  let chosen := CoherentTableSeedComparison.project_lifts cof table extent allowed parameter presented
    (fun _ _ => anyPoint _ _)
  refine ⟨isom.backward.apply chosen.value.2,anyPoint _ _,?_⟩
  intro e probe visible
  exact (isom.backward.natural chosen.value.2 probe).trans
    ((congrArg isom.backward.apply
        (congrArg (fun value : (space table).At e => value.2) (chosen.agrees probe visible))).trans
      (isom.backward_forward (boundary.value probe visible)))

theorem solution_fillers_iff (matched : ComponentPremises law model component) :
    Nonempty (ProfileCompiler.Independent.PrefixLimits.CoverModels.CubeLifting.HasFillers
      (solutionProjection law model component) Cofibrations.original) ↔
        Nonempty (LabelsSolving law model component) := by
  constructor
  · rintro ⟨lifts⟩
    have absent {e : Nat} (sub : CubeSub 0 e) : ¬ (Extent.formula (.bottom : BoundSides.Dimension 0)).holds sub := by
      intro visible
      have impossible := (Extent.formula_holds (.bottom : BoundSides.Dimension 0) sub).mp visible
      cases impossible
    let empty : Partial (cubeSolutions law model component) (Extent.formula (.bottom : BoundSides.Dimension 0)) :=
      ⟨fun sub active => (absent sub active).elim,fun sub _ active _ => (absent sub active).elim,
        fun {_} {sub} {_} _ active _ => (absent sub active).elim⟩
    let base : (space (pointTable.{m})).At 0 := (PUnit.unit,fun _ => PUnit.unit)
    let chosen := lifts (Extent.formula .bottom) ⟨.bottom,rfl⟩ base empty (fun sub active => (absent sub active).elim)
    exact ⟨readCube law model component chosen.value Fin.elim0⟩
  · intro found
    exact ⟨solutionFillers law model component Cofibrations.original matched found⟩

end SolutionPresheaves

section StructuralLifts

variable (model : Algebra profile) (law : Law profile)

/-- Each premise equates two variables of its declared sort. The
    family of such equalities may itself be arbitrarily indexed. -/
def VariableGuards : Prop :=
  ∀ p, ∃ (first next : law.Variable (law.premise p).sort),
    (law.premise p).left = .var first ∧ (law.premise p).right = .var next

theorem lifts_variable_guards (variables : VariableGuards law) : LiftsGuards law model := by
  intro component compatible
  let labels : LabelEnv model law.Variable := fun sort _ => Classical.choice (model.carrier sort).present
  refine ⟨⟨labels,?_⟩⟩
  intro p
  obtain ⟨first,next,one,two⟩ := variables p
  rw [one,two]
  rfl

/-- Chosen representatives of the components preserve every
    operation on the complete actual input tuple. -/
structure LabelSection where
  pick : ∀ sort, (model.carrier sort).Component → (model.carrier sort).Label
  preserves : ∀ op (inputs : ∀ slot, (model.carrier (profile.input op slot)).Component),
    (model.operation op).label inputs (fun slot => pick (profile.input op slot) (inputs slot)) =
      pick (profile.output op) ((model.operation op).component inputs)

namespace LabelSection

variable {model} (sectionMap : LabelSection model)

/-- A label section is an actual algebra map from the reflected
    point tables, splitting the projection. -/
def strict :
    Hom profile ((includeComponents profile).obj ((reflect profile).obj model)) model where
  atSort sort := ⟨id,fun component _ => sectionMap.pick sort component⟩
  preserves op := by
    have labelFields :
        (fun (components : ∀ slot, (model.carrier (profile.input op slot)).Component)
            (_labels : ∀ _slot : profile.Slot op, PUnit) =>
          sectionMap.pick (profile.output op) ((model.operation op).component components)) =
        (fun components _ =>
          (model.operation op).label components
            (fun slot => sectionMap.pick (profile.input op slot) (components slot))) := by
      funext components labels
      exact (sectionMap.preserves op components).symm
    exact congrArg (fun label =>
      (⟨(model.operation op).component,label⟩ :
        TableMap (productTable (fun slot => CoherentTableSeedComparison.discrete
          (model.carrier (profile.input op slot)).Component)) (model.carrier (profile.output op)))) labelFields

theorem splits :
    sectionMap.strict.comp ((projection profile).component model) =
      Hom.identity ((includeComponents profile).obj ((reflect profile).obj model)) := by
  apply Hom.ext
  funext sort
  let mk (labels : (model.carrier sort).Component → PUnit → PUnit) :
      TableMap (CoherentTableSeedComparison.discrete (model.carrier sort).Component)
        (CoherentTableSeedComparison.discrete (model.carrier sort).Component) := ⟨id,labels⟩
  exact congrArg mk (funext fun _ => funext fun label => Subsingleton.elim (α := PUnit) PUnit.unit label)

/-- Conversely, a literal strict split section supplies the same
    component representatives and their simultaneous operation law. -/
def ofStrict (maps : Hom profile ((includeComponents profile).obj ((reflect profile).obj model)) model)
    (splits : maps.comp ((projection profile).component model) =
      Hom.identity ((includeComponents profile).obj ((reflect profile).obj model))) : LabelSection model where
  pick sort component := (maps.atSort sort).label component PUnit.unit
  preserves op inputs := by
    have readComponent (sort : profile.SortName) (point : (model.carrier sort).Component) :
        (maps.atSort sort).component point = point :=
      congrArg (fun arrows => (arrows.atSort sort).component point) splits
    have readInputs : (fun slot => (maps.atSort (profile.input op slot)).component (inputs slot)) = inputs :=
      funext fun slot => readComponent (profile.input op slot) (inputs slot)
    have algebra := congrArg (fun arrow :
      TableMap (productTable (fun slot => CoherentTableSeedComparison.discrete
        (model.carrier (profile.input op slot)).Component)) (model.carrier (profile.output op)) =>
      arrow.label inputs (fun _ => PUnit.unit)) (maps.preserves op)
    exact (congrArg (fun components => (model.operation op).label components
      (fun slot => (maps.atSort (profile.input op slot)).label (inputs slot) PUnit.unit)) readInputs).symm.trans
      algebra.symm

/-- Applying a term to component representatives gives the selected
    representative of its component evaluation. -/
theorem reads_term {Variable : profile.SortName → Type m}
    (components : ComponentEnv ((reflect profile).obj model) Variable) {sort}
    (term : Term profile Variable sort) :
    labelValue model components (fun s x => sectionMap.pick s (components s x)) term =
      sectionMap.pick sort (term.componentValue ((reflect profile).obj model) components) := by
  induction term with
  | var _ => rfl
  | apply op slots preserved =>
    let input := fun slot => (slots slot).componentValue ((reflect profile).obj model) components
    exact (congrArg ((model.operation op).label input) (funext preserved)).trans
      (sectionMap.preserves op input)

include sectionMap in
theorem lifts (law : Law profile) : LiftsGuards law model := by
  intro components checked
  refine ⟨⟨fun sort name => sectionMap.pick sort (components sort name),?_⟩⟩
  intro p
  exact (sectionMap.reads_term components (law.premise p).left).trans
    ((congrArg (sectionMap.pick (law.premise p).sort) (checked p)).trans
      (sectionMap.reads_term components (law.premise p).right).symm)

end LabelSection

theorem reflect_full_cube (holds : FullCubeGuardObstruction.fullCubeGuard law model) (lifts : LiftsGuards law model) :
    law.componentHolds ((reflect profile).obj model) := by
  intro component givenPremises
  obtain ⟨env,compared,guard⟩ := (cube_lift_iff law model component 0).mpr ⟨givenPremises,lifts component givenPremises⟩
  have checked :
      law.conclusion.left.componentValue ((reflect profile).obj model) (componentsOf model env) =
        law.conclusion.right.componentValue ((reflect profile).obj model) (componentsOf model env) :=
    (Term.reads_component model env law.conclusion.left).symm.trans
      ((congrArg Prod.fst (holds env guard)).trans (Term.reads_component model env law.conclusion.right))
  exact compared ▸ checked

theorem include_full_cube (componentModel : ComponentAlgebra profile) (holds : law.componentHolds componentModel) :
    FullCubeGuardObstruction.fullCubeGuard law ((includeComponents profile).obj componentModel) :=
  fun env checked => law.includeHolds componentModel holds env (fun p => congrArg Prod.fst (checked p))

theorem include_guard_lifts (componentModel : ComponentAlgebra profile) :
    LiftsGuards law ((includeComponents profile).obj componentModel) := by
  intro component _
  exact ⟨⟨fun _ _ => PUnit.unit,fun _ => Subsingleton.elim (α := PUnit) _ _⟩⟩

end StructuralLifts

section FullCubeLawfulModels

universe u v

private def full (D : SortCategory.{u,v}) (obeys : D.Obj → Prop) : SortCategory.{u,v} where
  Obj := {entry : D.Obj // obeys entry}
  Hom a b := D.Hom a.val b.val
  id a := D.id a.val
  thenDo first next := D.thenDo first next
  id_then _ := D.id_then _
  then_id _ := D.then_id _
  assoc _ _ _ := D.assoc _ _ _

variable {L : Type m} (laws : L → Law profile)

def GuardLawful (model : Algebra profile) : Prop :=
  ∀ address, FullCubeGuardObstruction.fullCubeGuard (laws address) model ∧ LiftsGuards (laws address) model

def guardedTables : SortCategory.{m+1,m} := full (category profile) (GuardLawful laws)

set_option hygiene false in
local notation "Tables" => guardedTables laws
set_option hygiene false in
local notation "Components" => Laws.components laws

def reflectGuarded : Functor Tables Components where
  obj table := ⟨(reflect profile).obj table.val, fun address =>
    reflect_full_cube table.val (laws address) (table.property address).1 (table.property address).2⟩
  map arrow := (reflect profile).map arrow
  map_id table := (reflect profile).map_id table.val
  map_comp _ _ := (reflect profile).map_comp _ _

def includeGuarded : Functor Components Tables where
  obj component := ⟨(includeComponents profile).obj component.val, fun address =>
    ⟨include_full_cube (laws address) component.val (component.property address),
      include_guard_lifts (laws address) component.val⟩⟩
  map arrow := (includeComponents profile).map arrow
  map_id component := (includeComponents profile).map_id component.val
  map_comp _ _ := (includeComponents profile).map_comp _ _

theorem guarded_retraction :
    (includeGuarded laws).comp (reflectGuarded laws) = Nerve.identity Components :=
  rfl

def guardedProjection :
    Transformation (Nerve.identity Tables) ((reflectGuarded laws).comp (includeGuarded laws)) where
  component model := (projection profile).component model.val
  natural arrow := (projection profile).natural arrow

noncomputable def guarded_projection_lifts (cof : Cofibrations) (model : (Tables).Obj)
    (sort : profile.SortName) :
    CubeLifting.HasFillers (((guardedProjection laws).component model).atSort sort).cubical cof :=
  projection_certified cof model.val sort

noncomputable def guarded_reflected_inverse {a b : (Tables).Obj} (arrow : (Tables).Hom a b)
    (lifts : ∀ sort, CubeLifting.HasFillers (arrow.atSort sort).cubical Cofibrations.original) :
    Inverse ((reflectGuarded laws).map arrow) :=
  let inverse := componentInverse arrow lifts
  ⟨inverse.inv,inverse.forward_inv,inverse.inv_forward⟩

section Seed

variable (seed : profile.SortName → CoherentTableSeedComparison.Table.{m})

set_option hygiene false in
local notation "TableSeed" => Seed.category (forget profile) seed

def guardedSeeds : SortCategory.{m+1,m} := full TableSeed (fun model => GuardLawful laws model.model)

set_option hygiene false in
local notation "GuardedSeeds" => guardedSeeds laws seed
set_option hygiene false in
local notation "ComponentSeeds" => Laws.seededComponents laws seed

def reflectGuardedSeed : Functor GuardedSeeds ComponentSeeds where
  obj seedModel := ⟨(reflectSeeded profile seed).obj seedModel.val, fun address =>
    reflect_full_cube seedModel.val.model (laws address) (seedModel.property address).1 (seedModel.property address).2⟩
  map arrow := (reflectSeeded profile seed).map arrow
  map_id seedModel := (reflectSeeded profile seed).map_id seedModel.val
  map_comp _ _ := (reflectSeeded profile seed).map_comp _ _

def includeGuardedSeed : Functor ComponentSeeds GuardedSeeds where
  obj seedModel := ⟨(includeSeeded profile seed).obj seedModel.val, fun address =>
    ⟨include_full_cube (laws address) seedModel.val.model (seedModel.property address),
      include_guard_lifts (laws address) seedModel.val.model⟩⟩
  map arrow := (includeSeeded profile seed).map arrow
  map_id seedModel := (includeSeeded profile seed).map_id seedModel.val
  map_comp _ _ := (includeSeeded profile seed).map_comp _ _

theorem guarded_seed_retraction :
    (includeGuardedSeed laws seed).comp (reflectGuardedSeed laws seed) = Nerve.identity ComponentSeeds :=
  rfl

def guardedSeedProjection :
    Transformation (Nerve.identity GuardedSeeds) ((reflectGuardedSeed laws seed).comp (includeGuardedSeed laws seed)) where
  component model := (seededProjection profile seed).component model.val
  natural arrow := (seededProjection profile seed).natural arrow

noncomputable def guarded_seed_projection_lifts (cof : Cofibrations) (model : (GuardedSeeds).Obj)
    (sort : profile.SortName) :
    CubeLifting.HasFillers (((guardedSeedProjection laws seed).component model).val.atSort sort).cubical cof :=
  seededProjection_certified profile seed cof model.val sort

noncomputable def guarded_seed_inverse {a b : (GuardedSeeds).Obj} (arrow : (GuardedSeeds).Hom a b)
    (lifts : ∀ sort, CubeLifting.HasFillers (arrow.val.atSort sort).cubical Cofibrations.original) :
    Inverse ((reflectGuardedSeed laws seed).map arrow) :=
  let inverse := seededInverse profile seed arrow lifts
  ⟨inverse.inv,inverse.forward_inv,inverse.inv_forward⟩

def unseedGuarded : Functor GuardedSeeds Tables where
  obj model := ⟨model.val.model, model.property⟩
  map arrow := arrow.val
  map_id _ := rfl
  map_comp _ _ := rfl

theorem guarded_seed_forget :
    (reflectGuardedSeed laws seed).comp (Laws.unseedComponents laws seed) =
      (unseedGuarded laws seed).comp (reflectGuarded laws) :=
  rfl

end Seed

end FullCubeLawfulModels

namespace AcceptedLabelSensitiveGuard

open AcceptedBinary (binaryProfile bitAlgebra accepted actualRows actualFull)
open AcceptedBinaryLaw (binaryLaw)

theorem premises_are_variables : VariableGuards (profile := binaryProfile) binaryLaw :=
  fun _ => ⟨false,true,rfl,rfl⟩

/-- The actual coherent XOR operation respects the full-cube
    conditional law x = y ⇒ xor(x,x) = xor(x,y), including labels. -/
theorem original_holds : FullCubeGuardObstruction.fullCubeGuard binaryLaw bitAlgebra := by
  intro d env guards
  let common : TableEnv bitAlgebra binaryLaw.Variable d := fun sort _ => env sort false
  have atBoth : env () false = env () true := guards PUnit.unit
  have replace : env = common := by
    funext sort name
    cases sort
    cases name
    · rfl
    · exact atBoth.symm
  rw [replace]
  rfl

theorem actual_acceptance_and_guard :
    accepted.Full (actualRows bitAlgebra) ∧ FullCubeGuardObstruction.fullCubeGuard binaryLaw bitAlgebra ∧
      LiftsGuards binaryLaw bitAlgebra :=
  ⟨actualFull bitAlgebra,original_holds,lifts_variable_guards bitAlgebra binaryLaw premises_are_variables⟩

/-- The same model fails the component-only guard condition. The
    variables have equal components but different vertex labels. -/
theorem component_only_guard_fails : ¬ binaryLaw.tableHolds bitAlgebra := by
  intro holds
  let env : TableEnv bitAlgebra binaryLaw.Variable 0 := fun _ name => (false,fun _ => name)
  have outputEq := holds env (fun _ => rfl)
  have labels := congrArg (fun result : (space (bitAlgebra.carrier ())).At 0 => result.2 Fin.elim0) outputEq
  change false = true at labels
  cases labels

theorem reflected_holds :
    binaryLaw.componentHolds ((reflect binaryProfile).obj bitAlgebra) :=
  reflect_full_cube bitAlgebra binaryLaw original_holds
    (lifts_variable_guards bitAlgebra binaryLaw premises_are_variables)

end AcceptedLabelSensitiveGuard

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CoherentArityModels.Laws.GuardLifting
