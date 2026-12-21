import CubicalSignatureCoherentArityModels

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CoherentArityModels.Laws

open BoundSides (CubeSub)
open CoherentTableSeedComparison (TableMap space sets)
open RoofLocalization (Functor Transformation Inverse)
open RoofNerves

universe m

/-- A sorted expression uses the declared dependent slot table at
    every operation, including externally indexed input families. -/
inductive Term (profile : Profile.{m}) (Variable : profile.SortName → Type m) : profile.SortName → Type m where
  | var {sort} (name : Variable sort) : Term profile Variable sort
  | apply (op : profile.Operation)
      (inputs : ∀ slot : profile.Slot op, Term profile Variable (profile.input op slot)) :
      Term profile Variable (profile.output op)

variable {profile : Profile.{m}}

abbrev TableEnv (model : Algebra profile) (Variable : profile.SortName → Type m) (d : Nat) :=
  ∀ sort, Variable sort → (space (model.carrier sort)).At d

abbrev ComponentEnv (model : ComponentAlgebra profile) (Variable : profile.SortName → Type m) :=
  ∀ sort, Variable sort → model.carrier sort

namespace Term

variable {Variable : profile.SortName → Type m}

def tableValue (model : Algebra profile) {d : Nat} (env : TableEnv model Variable d) :
    ∀ {sort}, Term profile Variable sort → (space (model.carrier sort)).At d
  | sort, .var name => env sort name
  | _, .apply op slots => (model.operation op).cubical.apply (inputCube (fun slot => tableValue model env (slots slot)))

def componentValue (model : ComponentAlgebra profile) (env : ComponentEnv model Variable) :
    ∀ {sort}, Term profile Variable sort → model.carrier sort
  | sort, .var name => env sort name
  | _, .apply op slots => model.operation op (fun slot => componentValue model env (slots slot))

/-- Projection of actual evaluation reads the component evaluation,
    even for nested expressions with dependent slot indices. -/
theorem reads_component (model : Algebra profile) {d : Nat} (env : TableEnv model Variable d)
    {sort} (value : Term profile Variable sort) :
    (tableValue model env value).1 =
      componentValue ((reflect profile).obj model) (fun sort name => (env sort name).1) value := by
  induction value with
  | var _ => rfl
  | apply op inputs read =>
    exact congrArg (model.operation op).component (funext read)

theorem value_restrict (model : Algebra profile) {d e : Nat} (env : TableEnv model Variable d) (sub : CubeSub d e)
    {sort} (value : Term profile Variable sort) :
    (space (model.carrier sort)).restrict (tableValue model env value) sub =
      tableValue model (fun sort name => (space (model.carrier sort)).restrict (env sort name) sub) value := by
  induction value with
  | var _ => rfl
  | apply op inputs ih =>
    let tuple := inputCube (fun slot => tableValue model env (inputs slot))
    exact ((model.operation op).cubical.natural tuple sub).trans
      (congrArg (fun values =>
        (model.operation op).cubical.apply
          (inputCube (table := fun slot => model.carrier (profile.input op slot)) values))
        (funext ih))

/-- Strict preservation of operations implies strict preservation of
    evaluated nested expressions at all cube dimensions. -/
theorem value_map {source target : Algebra profile} (map : Hom profile source target)
    {d : Nat} (env : TableEnv source Variable d) {sort} (value : Term profile Variable sort) :
    (map.atSort sort).cubical.apply (tableValue source env value) =
      tableValue target (fun sort name => (map.atSort sort).cubical.apply (env sort name)) value := by
  induction value with
  | var _ => rfl
  | apply op inputs witnessed =>
    let tuple := inputCube (fun slot => tableValue source env (inputs slot))
    exact (congrArg (fun square => square.cubical.apply tuple) (map.preserves op)).trans
      (congrArg (fun values =>
        (target.operation op).cubical.apply
          (inputCube (table := fun slot => target.carrier (profile.input op slot)) values))
        (funext witnessed))

end Term

structure Equation (profile : Profile.{m}) (Variable : profile.SortName → Type m) where
  sort : profile.SortName
  left : Term profile Variable sort
  right : Term profile Variable sort

/-- Premises compare the components of operation expressions.
    The conclusion compares the complete evaluated cubes. -/
structure Law (profile : Profile.{m}) where
  Variable : profile.SortName → Type m
  Premises : Type m
  premise : Premises → Equation profile Variable
  conclusion : Equation profile Variable

namespace Law

def tableHolds (law : Law profile) (model : Algebra profile) : Prop :=
  ∀ {d : Nat} (env : TableEnv model law.Variable d),
    (∀ p, ((law.premise p).left.tableValue model env).1 = ((law.premise p).right.tableValue model env).1) →
    law.conclusion.left.tableValue model env = law.conclusion.right.tableValue model env

def componentHolds (law : Law profile) (model : ComponentAlgebra profile) : Prop :=
  ∀ env : ComponentEnv model law.Variable,
    (∀ p, (law.premise p).left.componentValue model env = (law.premise p).right.componentValue model env) →
    law.conclusion.left.componentValue model env = law.conclusion.right.componentValue model env

theorem reflect (law : Law profile) (model : Algebra profile) (holds : law.tableHolds model) :
    law.componentHolds ((CoherentArityModels.reflect profile).obj model) := by
  intro env tests
  let lifted : TableEnv model law.Variable 0 :=
    fun sort name => (env sort name,fun _ => Classical.choice (model.carrier sort).present)
  have tested (p : law.Premises) :
      ((law.premise p).left.tableValue model lifted).1 = ((law.premise p).right.tableValue model lifted).1 :=
    (Term.reads_component model lifted (law.premise p).left).trans
      ((tests p).trans (Term.reads_component model lifted (law.premise p).right).symm)
  exact (Term.reads_component model lifted law.conclusion.left).symm.trans
    ((congrArg Prod.fst (holds lifted tested)).trans (Term.reads_component model lifted law.conclusion.right))

theorem includeHolds (law : Law profile) (model : ComponentAlgebra profile) (holds : law.componentHolds model) :
    law.tableHolds ((includeComponents profile).obj model) := by
  let table := (includeComponents profile).obj model
  intro d env tests
  have tested (p : law.Premises) :
      (law.premise p).left.componentValue model (fun sort name => (env sort name).1) =
        (law.premise p).right.componentValue model (fun sort name => (env sort name).1) :=
    (Term.reads_component table env (law.premise p).left).symm.trans
      ((tests p).trans (Term.reads_component table env (law.premise p).right))
  exact Prod.ext ((Term.reads_component table env law.conclusion.left).trans
    ((holds _ tested).trans (Term.reads_component table env law.conclusion.right).symm))
    (funext fun _ => Subsingleton.elim (α := PUnit) _ _)

end Law

section LawfulCategories

universe u v

private def fullSubcategory (D : SortCategory.{u,v}) (chosen : D.Obj → Prop) : SortCategory.{u,v} where
  Obj := {object : D.Obj // chosen object}
  Hom a b := D.Hom a.val b.val
  id a := D.id a.val
  thenDo first next := D.thenDo first next
  id_then f := D.id_then f
  then_id f := D.then_id f
  assoc f g h := D.assoc f g h

variable {L : Type m} (laws : L → Law profile)

abbrev TableLawful (model : Algebra profile) : Prop :=
  ∀ law, (laws law).tableHolds model

abbrev ComponentLawful (model : ComponentAlgebra profile) : Prop :=
  ∀ law, (laws law).componentHolds model

def tableCategory : SortCategory.{m+1,m} :=
  fullSubcategory (category profile) (TableLawful laws)

def components : SortCategory.{m+1,m} :=
  fullSubcategory (componentCategory profile) (ComponentLawful laws)

set_option hygiene false in
local notation "Tables" => tableCategory laws
set_option hygiene false in
local notation "Components" => components laws

def reflectLawful : Functor Tables Components where
  obj model := ⟨(reflect profile).obj model.val, fun i => (laws i).reflect model.val (model.property i)⟩
  map arrow := (reflect profile).map arrow
  map_id model := (reflect profile).map_id model.val
  map_comp _ _ := (reflect profile).map_comp _ _

def includeLawful : Functor Components Tables where
  obj model := ⟨(includeComponents profile).obj model.val, fun i => (laws i).includeHolds model.val (model.property i)⟩
  map arrow := (includeComponents profile).map arrow
  map_id model := (includeComponents profile).map_id model.val
  map_comp _ _ := (includeComponents profile).map_comp _ _

theorem lawful_retraction :
    (includeLawful laws).comp (reflectLawful laws) = Nerve.identity Components := rfl

def lawfulProjection :
    Transformation (Nerve.identity Tables) ((reflectLawful laws).comp (includeLawful laws)) where
  component model := (projection profile).component model.val
  natural move := (projection profile).natural move

noncomputable def projection_lifts (cof : Cofibrations) (model : (Tables).Obj) (sort : profile.SortName) :
    CubeLifting.HasFillers (((lawfulProjection laws).component model).atSort sort).cubical cof :=
  projection_certified cof model.val sort

noncomputable def reflected_inverse {a b : (Tables).Obj} (arrow : (Tables).Hom a b)
    (lifts : ∀ sort, CubeLifting.HasFillers (arrow.atSort sort).cubical Cofibrations.original) :
    Inverse ((reflectLawful laws).map arrow) :=
  let inverse := componentInverse arrow lifts
  ⟨inverse.inv,inverse.forward_inv,inverse.inv_forward⟩

def forgetLawful : Functor Tables (families profile.SortName CoherentTableSeedComparison.tables) where
  obj model := (forget profile).obj model.val
  map arrow := (forget profile).map arrow
  map_id model := (forget profile).map_id model.val
  map_comp _ _ := (forget profile).map_comp _ _

def forgetLawfulComponents : Functor Components (families profile.SortName sets) where
  obj model := (forgetComponents profile).obj model.val
  map arrow := (forgetComponents profile).map arrow
  map_id model := (forgetComponents profile).map_id model.val
  map_comp _ _ := (forgetComponents profile).map_comp _ _

theorem lawful_forget :
    (reflectLawful laws).comp (forgetLawfulComponents laws) =
      (forgetLawful laws).comp (familyFunctor profile.SortName CoherentTableSeedComparison.componentFunctor) :=
  rfl

section Seeded

variable (seed : profile.SortName → CoherentTableSeedComparison.Table.{m})

set_option hygiene false in
local notation "OldTables" => Seed.category (forget profile) seed
set_option hygiene false in
local notation "OldComponents" => Seed.category (forgetComponents profile) (fun sort => (seed sort).Component)

def seededTables : SortCategory.{m+1,m} :=
  fullSubcategory OldTables (fun model => TableLawful laws model.model)

def seededComponents : SortCategory.{m+1,m} :=
  fullSubcategory OldComponents (fun model => ComponentLawful laws model.model)

set_option hygiene false in
local notation "SeededTables" => seededTables laws seed
set_option hygiene false in
local notation "SeededComponents" => seededComponents laws seed

def reflectLawfulSeed : Functor SeededTables SeededComponents where
  obj model := ⟨(reflectSeeded profile seed).obj model.val,
    fun i => (laws i).reflect model.val.model (model.property i)⟩
  map arrow := (reflectSeeded profile seed).map arrow
  map_id model := (reflectSeeded profile seed).map_id model.val
  map_comp _ _ := (reflectSeeded profile seed).map_comp _ _

def includeLawfulSeed : Functor SeededComponents SeededTables where
  obj model := ⟨(includeSeeded profile seed).obj model.val,
    fun i => (laws i).includeHolds model.val.model (model.property i)⟩
  map arrow := (includeSeeded profile seed).map arrow
  map_id model := (includeSeeded profile seed).map_id model.val
  map_comp _ _ := (includeSeeded profile seed).map_comp _ _

theorem lawful_seed_retraction :
    (includeLawfulSeed laws seed).comp (reflectLawfulSeed laws seed) = Nerve.identity SeededComponents :=
  rfl

/-- Natural projection in the strict fixed-seed category, retaining
    the literal chosen seed triangle. -/
def lawfulSeedProjection :
    Transformation (Nerve.identity SeededTables) ((reflectLawfulSeed laws seed).comp (includeLawfulSeed laws seed)) where
  component model := (seededProjection profile seed).component model.val
  natural arrow := (seededProjection profile seed).natural arrow

noncomputable def seed_projection_lifts (cof : Cofibrations) (model : (SeededTables).Obj)
    (sort : profile.SortName) :
    CubeLifting.HasFillers (((lawfulSeedProjection laws seed).component model).val.atSort sort).cubical cof :=
  seededProjection_certified profile seed cof model.val sort

noncomputable def seed_reflected_inverse {a b : (SeededTables).Obj} (arrow : (SeededTables).Hom a b)
    (lifts : ∀ sort, CubeLifting.HasFillers (arrow.val.atSort sort).cubical Cofibrations.original) :
    Inverse ((reflectLawfulSeed laws seed).map arrow) :=
  let inverse := seededInverse profile seed arrow lifts
  ⟨inverse.inv,inverse.forward_inv,inverse.inv_forward⟩

def unseed : Functor SeededTables Tables where
  obj model := ⟨model.val.model, model.property⟩
  map move := move.val
  map_id _ := rfl
  map_comp _ _ := rfl

def unseedComponents : Functor SeededComponents Components where
  obj model := ⟨model.val.model, model.property⟩
  map move := move.val
  map_id _ := rfl
  map_comp _ _ := rfl

theorem lawful_seed_forget :
    (reflectLawfulSeed laws seed).comp (unseedComponents laws seed) =
      (unseed laws seed).comp (reflectLawful laws) :=
  rfl

end Seeded

end LawfulCategories

namespace AcceptedBinaryLaw

open AcceptedBinary (binaryProfile symbol bitAlgebra accepted actualRows actualFull)

private abbrev Variables (_sort : binaryProfile.SortName) : Type := Bool

private def chooseName : binaryProfile.Slot symbol → Bool
  | .inl (.inl impossible) => impossible.elim
  | .inl (.inr _) => false
  | .inr _ => true

private def first : Term binaryProfile Variables () := .var false
private def next : Term binaryProfile Variables () := .var true

/-- A genuine conditional law on the two accepted slots. Its premise
    compares the components of the two variables. The conclusion
    compares the complete output cubes of the two indicated calls. -/
def binaryLaw : Law binaryProfile where
  Variable := Variables
  Premises := PUnit
  premise _ := ⟨(),first,next⟩
  conclusion := ⟨(),.apply symbol (fun _ => first),
    .apply symbol (fun slot => .var (chooseName slot))⟩

/-- Preserve both component inputs of the actual XOR operation and
    give it constant false labels. -/
def labelBlindBinary : Algebra binaryProfile where
  carrier := bitAlgebra.carrier
  operation op := ⟨(bitAlgebra.operation op).component, fun _ _ => false⟩

theorem binaryHolds : binaryLaw.tableHolds labelBlindBinary := by
  intro d env matching
  have inputs : (fun slot : binaryProfile.Slot symbol => (env (binaryProfile.input symbol slot) false).1) =
      (fun slot => (env (binaryProfile.input symbol slot) (chooseName slot)).1) := by
    funext slot
    cases chooseName slot
    · rfl
    · exact matching PUnit.unit
  exact Prod.ext (congrArg (labelBlindBinary.operation symbol).component inputs) rfl

/-- Fullness of the actual accepted binary row model and validity of
    the nonempty conditional theory on its coherent table operation. -/
theorem binaryFullAndLaw : accepted.Full (actualRows labelBlindBinary) ∧ binaryLaw.tableHolds labelBlindBinary :=
  ⟨actualFull labelBlindBinary,binaryHolds⟩

private def differing : TableEnv labelBlindBinary Variables 0 :=
  fun _ name => (name,fun _ => false)

/-- The premise supplies a real restriction. Without it the chosen
    pair of actual binary applications has different components. -/
theorem binary_conclusion_can_fail :
    binaryLaw.conclusion.left.tableValue labelBlindBinary differing ≠
      binaryLaw.conclusion.right.tableValue labelBlindBinary differing := by
  intro falseEquality
  have components := congrArg (fun input : (space (labelBlindBinary.carrier ())).At 0 => input.1) falseEquality
  change false = true at components
  cases components

theorem binaryLaw_after_reflection :
    binaryLaw.componentHolds ((reflect binaryProfile).obj labelBlindBinary) :=
  binaryLaw.reflect labelBlindBinary binaryHolds

end AcceptedBinaryLaw

namespace FullCubeGuardObstruction

/-- Compare the complete cubes of the premises as well as of the
    conclusion. This stronger guard does not survive reflection. -/
def fullCubeGuard (law : Law profile) (model : Algebra profile) : Prop :=
  ∀ {d : Nat} (env : TableEnv model law.Variable d),
    (∀ p, (law.premise p).left.tableValue model env = (law.premise p).right.tableValue model env) →
    law.conclusion.left.tableValue model env = law.conclusion.right.tableValue model env

def constantsProfile : Profile.{0} where
  SortName := Unit
  Operation := Fin 4
  Slot _ := PEmpty
  input _ _ := ()
  output _ := ()

private abbrev Vars (_sort : Unit) : Type := PEmpty

private def constantTerm (index : Fin 4) : Term constantsProfile Vars () :=
  .apply index (fun no => no.elim)

def exampleLaw : Law constantsProfile where
  Variable := Vars
  Premises := PUnit
  premise _ := ⟨(),constantTerm 0,constantTerm 1⟩
  conclusion := ⟨(),constantTerm 2,constantTerm 3⟩

private def booleanTable : CoherentTableSeedComparison.Table.{0} := ⟨Bool,Bool,⟨false⟩⟩

def exampleModel : Algebra constantsProfile where
  carrier _ := booleanTable
  operation index := ⟨fun _ => index.val == 3, fun _ _ => index.val == 1⟩

/-- The two premise constants have the same component and different
    labels, so this guard never holds in the cubical model. -/
theorem original_holds : fullCubeGuard exampleLaw exampleModel := by
  intro d env guards
  have restricted := congrArg (fun point : (space booleanTable).At d => point.2 (fun _ => false)) (guards PUnit.unit)
  change false = true at restricted
  cases restricted

/-- Collapsing the component labels makes the premise true, while
    the conclusion still compares different components. -/
theorem after_reflection_fails :
    ¬ exampleLaw.componentHolds ((reflect constantsProfile).obj exampleModel) := by
  intro holds
  let env : ComponentEnv ((reflect constantsProfile).obj exampleModel) Vars := fun _ no => no.elim
  have wrong := holds env (fun _ => rfl)
  change false = true at wrong
  cases wrong

theorem after_inclusion_fails :
    ¬ fullCubeGuard exampleLaw ((includeComponents constantsProfile).obj ((reflect constantsProfile).obj exampleModel)) := by
  intro holds
  let table := (includeComponents constantsProfile).obj ((reflect constantsProfile).obj exampleModel)
  let env : TableEnv table Vars 0 := fun _ no => no.elim
  have same := holds env (fun _ => rfl)
  have wrong := congrArg (fun point : (space (table.carrier ())).At 0 => point.1) same
  change false = true at wrong
  cases wrong

end FullCubeGuardObstruction

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CoherentArityModels.Laws
