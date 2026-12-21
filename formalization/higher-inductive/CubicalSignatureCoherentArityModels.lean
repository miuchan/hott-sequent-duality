import CubicalSignatureCoherentTableSeedComparison

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CoherentArityModels

open CoherentTableSeedComparison (TableMap space discrete project sets)
open RoofLocalization (Functor Transformation Inverse)
open RoofNerves

universe m

/-- Input slots may be arbitrary small types. Every slot and every
    result has its own declared sort. -/
structure Profile where
  SortName : Type m
  Operation : Type m
  Slot : Operation → Type m
  input : ∀ op, Slot op → SortName
  output : Operation → SortName

/-- The diagonal table formed by the actual input slots. Its cubes
    canonically give a product of the separate slot cubes. -/
def productTable {I : Type m} (table : I → CoherentTableSeedComparison.Table.{m}) : CoherentTableSeedComparison.Table.{m} where
  Component := ∀ slot, (table slot).Component
  Label := ∀ slot, (table slot).Label
  present := ⟨fun slot => Classical.choice (table slot).present⟩

def slotCubes {I : Type m} {table : I → CoherentTableSeedComparison.Table.{m}} {d : Nat} (cube : (space (productTable table)).At d) :
    ∀ slot, (space (table slot)).At d :=
  fun slot => (cube.1 slot, fun vertex => cube.2 vertex slot)

def inputCube {I : Type m} {table : I → CoherentTableSeedComparison.Table.{m}} {d : Nat} (cubes : ∀ slot, (space (table slot)).At d) :
    (space (productTable table)).At d :=
  (fun slot => (cubes slot).1, fun vertex slot => (cubes slot).2 vertex)

theorem slot_input {I : Type m} {table : I → CoherentTableSeedComparison.Table.{m}} {d : Nat} (cubes : ∀ slot, (space (table slot)).At d) :
    slotCubes (inputCube cubes) = cubes := rfl

theorem input_slot {I : Type m} {table : I → CoherentTableSeedComparison.Table.{m}} {d : Nat} (cube : (space (productTable table)).At d) :
    inputCube (slotCubes cube) = cube := rfl

def productMap {I : Type m} {A B : I → CoherentTableSeedComparison.Table.{m}} (maps : ∀ slot, TableMap (A slot) (B slot)) :
    TableMap (productTable A) (productTable B) :=
  ⟨fun components slot => (maps slot).component (components slot),
    fun components labels slot => (maps slot).label (components slot) (labels slot)⟩

variable (profile : Profile.{m})

structure Algebra where
  carrier : profile.SortName → CoherentTableSeedComparison.Table.{m}
  operation : ∀ op, TableMap (productTable (fun slot => carrier (profile.input op slot)))
    (carrier (profile.output op))

structure Hom (first next : Algebra profile) where
  atSort : ∀ sort, TableMap (first.carrier sort) (next.carrier sort)
  preserves : ∀ op, (first.operation op).comp (atSort (profile.output op)) =
    (productMap (fun slot => atSort (profile.input op slot))).comp (next.operation op)

namespace Hom

variable {profile}

theorem ext {a b : Algebra profile} {first next : Hom profile a b}
    (same : first.atSort = next.atSort) : first = next := by
  cases first
  cases next
  cases same
  rfl

def identity (a : Algebra profile) : Hom profile a a :=
  ⟨fun sort => TableMap.identity (a.carrier sort), fun _ => rfl⟩

def comp {a b c : Algebra profile} (first : Hom profile a b) (next : Hom profile b c) : Hom profile a c where
  atSort sort := (first.atSort sort).comp (next.atSort sort)
  preserves op :=
    (congrArg (fun arrow => arrow.comp (next.atSort (profile.output op))) (first.preserves op)).trans
      (congrArg ((productMap (fun slot => first.atSort (profile.input op slot))).comp) (next.preserves op))

end Hom

def category : SortCategory.{m+1,m} where
  Obj := Algebra profile
  Hom := Hom profile
  id := Hom.identity
  thenDo := Hom.comp
  id_then _ := Hom.ext rfl
  then_id _ := Hom.ext rfl
  assoc _ _ _ := Hom.ext rfl

structure ComponentAlgebra where
  carrier : profile.SortName → Type m
  operation : ∀ op, (∀ slot, carrier (profile.input op slot)) → carrier (profile.output op)

structure ComponentMap (first next : ComponentAlgebra profile) where
  atSort : ∀ sort, first.carrier sort → next.carrier sort
  preserves : ∀ op inputs,
    atSort (profile.output op) (first.operation op inputs) =
      next.operation op (fun slot => atSort (profile.input op slot) (inputs slot))

namespace ComponentMap

variable {profile}

theorem ext {a b : ComponentAlgebra profile} {first next : ComponentMap profile a b}
    (same : first.atSort = next.atSort) : first = next := by
  cases first
  cases next
  cases same
  rfl

def identity (a : ComponentAlgebra profile) : ComponentMap profile a a :=
  ⟨fun _ => id, fun _ _ => rfl⟩

def comp {a b c : ComponentAlgebra profile} (first : ComponentMap profile a b) (next : ComponentMap profile b c) :
    ComponentMap profile a c where
  atSort sort := next.atSort sort ∘ first.atSort sort
  preserves op inputs :=
    (congrArg (next.atSort (profile.output op)) (first.preserves op inputs)).trans
      (next.preserves op (fun slot => first.atSort (profile.input op slot) (inputs slot)))

end ComponentMap

def componentCategory : SortCategory.{m+1,m} where
  Obj := ComponentAlgebra profile
  Hom := ComponentMap profile
  id := ComponentMap.identity
  thenDo := ComponentMap.comp
  id_then _ := ComponentMap.ext rfl
  then_id _ := ComponentMap.ext rfl
  assoc _ _ _ := ComponentMap.ext rfl

def reflect : Functor (category profile) (componentCategory profile) where
  obj model := ⟨fun sort => (model.carrier sort).Component, fun op => (model.operation op).component⟩
  map arrow := ⟨fun sort => (arrow.atSort sort).component, fun op args =>
    congrArg (fun f => f.component args) (arrow.preserves op)⟩
  map_id _ := ComponentMap.ext rfl
  map_comp _ _ := ComponentMap.ext rfl

def includeComponents : Functor (componentCategory profile) (category profile) where
  obj model := ⟨fun sort => discrete (model.carrier sort), fun op => ⟨model.operation op, fun _ _ => PUnit.unit⟩⟩
  map {a b} arrow := ⟨fun sort => ⟨arrow.atSort sort, fun _ _ => PUnit.unit⟩, fun op =>
    congrArg (fun run => (⟨run, fun _ _ => PUnit.unit⟩ :
      TableMap (productTable (fun slot => discrete (a.carrier (profile.input op slot))))
        (discrete (b.carrier (profile.output op)))))
      (funext (arrow.preserves op))⟩
  map_id _ := Hom.ext rfl
  map_comp _ _ := Hom.ext rfl

theorem reflect_include : (includeComponents profile).comp (reflect profile) = Nerve.identity (componentCategory profile) :=
  rfl

def projection : Transformation (Nerve.identity (category profile)) ((reflect profile).comp (includeComponents profile)) where
  component model := ⟨fun sort => project (model.carrier sort), fun _ => rfl⟩
  natural _ := Hom.ext rfl

variable {profile}

/-- The genuine chosen lifting witness of the projection acts
    independently at every declared sort. -/
noncomputable def projection_certified (cof : Cofibrations) (model : Algebra profile) (sort : profile.SortName) :
    CubeLifting.HasFillers (((projection profile).component model).atSort sort).cubical cof :=
  CoherentTableSeedComparison.project_lifts cof (model.carrier sort)

/-- Inverting certified arrows on components preserves the entire
    operation table, including every argument of every operation. -/
noncomputable def componentInverse {source target : Algebra profile} (arrow : Hom profile source target)
    (lifts : ∀ sort, CubeLifting.HasFillers (arrow.atSort sort).cubical Cofibrations.original) :
    Inverse ((reflect profile).map arrow) := by
  let forwarded := (reflect profile).map arrow
  let reverse (sort : profile.SortName) := CoherentTableSeedComparison.componentInverse (arrow.atSort sort) (lifts sort)
  let backwards (sort : profile.SortName) := (reverse sort).inv
  have back_forward (sort : profile.SortName) (value : (source.carrier sort).Component) :
      backwards sort (forwarded.atSort sort value) = value :=
    congrFun (reverse sort).forward_inv value
  have forward_back (sort : profile.SortName) (value : (target.carrier sort).Component) :
      forwarded.atSort sort (backwards sort value) = value :=
    congrFun (reverse sort).inv_forward value
  refine ⟨⟨backwards, ?_⟩, ComponentMap.ext (funext fun sort => funext (back_forward sort)),
    ComponentMap.ext (funext fun sort => funext (forward_back sort))⟩
  intro op inputs
  apply CoherentTableSeedComparison.lifts_inj_components
    (arrow.atSort (profile.output op)) (lifts (profile.output op))
  change forwarded.atSort (profile.output op) (backwards (profile.output op) ((target.operation op).component inputs)) =
    forwarded.atSort (profile.output op) ((source.operation op).component (fun slot => backwards _ (inputs slot)))
  exact (forward_back _ _).trans
    ((congrArg (target.operation op).component (funext fun slot => forward_back _ (inputs slot))).symm.trans
      (forwarded.preserves op (fun slot => backwards _ (inputs slot))).symm)
section SortFamilies

universe u v w x

def families (I : Type m) (D : SortCategory.{u,v}) : SortCategory.{max m u,max m v} where
  Obj := I → D.Obj
  Hom a b := ∀ slot, D.Hom (a slot) (b slot)
  id model slot := D.id (model slot)
  thenDo first next slot := D.thenDo (first slot) (next slot)
  id_then _ := funext fun _ => D.id_then _
  then_id _ := funext fun _ => D.then_id _
  assoc _ _ _ := funext fun _ => D.assoc _ _ _

def familyFunctor (I : Type m) {D : SortCategory.{u,v}} {E : SortCategory.{w,x}} (F : Functor D E) :
    Functor (families I D) (families I E) where
  obj model slot := F.obj (model slot)
  map arrow slot := F.map (arrow slot)
  map_id _ := funext fun _ => F.map_id _
  map_comp first next := funext fun slot => F.map_comp (first slot) (next slot)

end SortFamilies

variable (profile)

def forget : Functor (category profile) (families profile.SortName CoherentTableSeedComparison.tables) where
  obj := Algebra.carrier
  map := Hom.atSort
  map_id _ := rfl
  map_comp _ _ := rfl

def forgetComponents : Functor (componentCategory profile) (families profile.SortName sets) where
  obj := ComponentAlgebra.carrier
  map := ComponentMap.atSort
  map_id _ := rfl
  map_comp _ _ := rfl

theorem reflect_forget :
    (reflect profile).comp (forgetComponents profile) =
      (forget profile).comp (familyFunctor profile.SortName CoherentTableSeedComparison.componentFunctor) :=
  rfl

namespace Seed

universe u v w x

variable {D : SortCategory.{u,v}} {E : SortCategory.{w,x}}

structure Object (F : Functor D E) (seed : E.Obj) where
  model : D.Obj
  unit : E.Hom seed (F.obj model)

abbrev Arrow {F : Functor D E} {seed : E.Obj} (source target : Object F seed) :=
  {move : D.Hom source.model target.model // E.thenDo source.unit (F.map move) = target.unit}

def category (F : Functor D E) (seed : E.Obj) : SortCategory.{max u x,v} where
  Obj := Object F seed
  Hom := Arrow
  id model := ⟨D.id model.model, (congrArg (E.thenDo model.unit) (F.map_id _)).trans (E.then_id _)⟩
  thenDo {_ _ _} first next :=
    ⟨D.thenDo first.val next.val,
      (congrArg (E.thenDo _) (F.map_comp _ _)).trans ((E.assoc _ _ _).symm.trans
        ((congrArg (fun move => E.thenDo move (F.map next.val)) first.property).trans next.property))⟩
  id_then _ := Subtype.ext (D.id_then _)
  then_id _ := Subtype.ext (D.then_id _)
  assoc _ _ _ := Subtype.ext (D.assoc _ _ _)

private def reverseArrow {F : Functor D E} {seed : E.Obj} {a b : Object F seed}
    (move : Arrow a b) (inverse : Inverse move.val) : Inverse (E := category F seed) move :=
  ⟨⟨inverse.inv,
    (congrArg (fun step => E.thenDo step (F.map inverse.inv)) move.property.symm).trans
      ((E.assoc _ _ _).trans ((congrArg (E.thenDo a.unit)
        ((F.map_comp _ _).symm.trans ((congrArg F.map inverse.forward_inv).trans (F.map_id _)))).trans
        (E.then_id _)))⟩,
    Subtype.ext inverse.forward_inv, Subtype.ext inverse.inv_forward⟩

end Seed

section FixedSeed

variable (seed : profile.SortName → CoherentTableSeedComparison.Table.{m})

set_option hygiene false in
local notation "Seeded" => Seed.category (forget profile) seed
set_option hygiene false in
local notation "SeedComponents" => Seed.category (forgetComponents profile) (fun sort => (seed sort).Component)

def reflectSeeded : Functor Seeded SeedComponents where
  obj model := ⟨(reflect profile).obj model.model, fun sort => (model.unit sort).component⟩
  map arrow := ⟨(reflect profile).map arrow.val, by
    funext sort
    exact congrArg (fun maps => (maps sort).component) arrow.property⟩
  map_id _ := Subtype.ext rfl
  map_comp _ _ := Subtype.ext rfl

def includeSeeded : Functor SeedComponents Seeded where
  obj model := ⟨(includeComponents profile).obj model.model, fun sort => ⟨model.unit sort,fun _ _ => PUnit.unit⟩⟩
  map {a b} arrow := ⟨(includeComponents profile).map arrow.val, by
    funext sort
    exact congrArg (fun determines => (⟨determines, fun _ _ => PUnit.unit⟩ :
      TableMap (seed sort) (discrete (b.model.carrier sort)))) (congrFun arrow.property sort)⟩
  map_id _ := Subtype.ext rfl
  map_comp _ _ := Subtype.ext rfl

theorem reflect_includeSeeded :
    (includeSeeded profile seed).comp (reflectSeeded profile seed) = Nerve.identity SeedComponents :=
  rfl

def seededProjection :
    Transformation (Nerve.identity Seeded) ((reflectSeeded profile seed).comp (includeSeeded profile seed)) where
  component model := ⟨(projection profile).component model.model, rfl⟩
  natural arrow := Subtype.ext ((projection profile).natural arrow.val)

noncomputable def seededProjection_certified (cof : Cofibrations) (model : (Seeded).Obj) (sort : profile.SortName) :
    CubeLifting.HasFillers (((seededProjection profile seed).component model).val.atSort sort).cubical cof :=
  projection_certified cof model.model sort

noncomputable def seededInverse {a b : (Seeded).Obj} (arrow : (Seeded).Hom a b)
    (lifts : ∀ sort, CubeLifting.HasFillers (arrow.val.atSort sort).cubical Cofibrations.original) :
    Inverse ((reflectSeeded profile seed).map arrow) :=
  Seed.reverseArrow _ (componentInverse arrow.val lifts)

end FixedSeed

namespace AcceptedBinary

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open AppendConstruction FiniteRawScope
open DeclarativeRaw.Named (Names)

private def sort : SortCategory.{0,0} where
  Obj := Unit
  Hom _ _ := Unit
  id _ := ()
  thenDo _ _ := ()
  id_then _ := Subsingleton.elim _ _
  then_id _ := Subsingleton.elim _ _
  assoc _ _ _ := rfl

private def diagram (carrier : Presheaf.{0}) : Diagram.{0,0,0} sort where
  carrier _ := carrier
  arrow _ := Map.identityMap _
  identity _ := rfl
  compose _ _ _ := rfl

private def chain : DiagramChain DirectedStages.natural sort where
  stage _ := diagram Russell.terminalContext
  advance _ := CoverModels.identity _
  identity _ := rfl
  compose _ _ _ := rfl

private def uniqueRoot : Names Unit PUnit where
  lookup _ := some PUnit.unit
  denotes _ x := PUnit.unit = x
  exact _ _ := ⟨Option.some.inj,congrArg some⟩

private def noNames {A : Type} : Names Unit A where
  lookup _ := none
  denotes _ _ := False
  exact _ _ := by simp

private def names : Names Unit sort.Obj where
  lookup _ := some ()
  denotes _ x := () = x
  exact _ _ := ⟨Option.some.inj,congrArg some⟩

private def table : ProfileCompiler.Table Unit Unit Unit PUnit Unit where
  names := uniqueRoot
  declare _ := .product PUnit noNames (fun _ => .literal () 0) <|
    .product PUnit noNames (fun _ => .literal () 0) <|
      .result noNames (.literal () 0)

private def body : Body (J := sort) table where
  arguments _ := .extend (.extend .empty noNames fun _ => none) noNames (fun _ => none)
  IndexLaw _ _ := PEmpty
  index law := law.elim
  Identity := PEmpty
  identity law := law.elim

private def layouts : WrittenLayouts body where
  roots := ConstructorOperands.Layout.unit
  binders _ := .product ConstructorOperands.Layout.unit (.product ConstructorOperands.Layout.unit .result)
  indices := ⟨[],fun a => a.2.2.elim⟩
  cells := FiniteNamedCompiler.Cover.empty

private def sortEq : DecidableEq sort.Obj := inferInstanceAs (DecidableEq Unit)
private def arrowEq (_ _ : Unit) : DecidableEq Unit := inferInstance

/-- Actual accepted raw source with two written arguments. -/
def accepted : AdaptiveSequential.Stage (VarLabel := Unit) (Token := Unit) chain names sortEq :=
  ⟨PUnit,Unit,table,body,(layouts.compile chain names sortEq arrowEq).get (by decide)⟩

def binaryProfile : Profile.{0} where
  SortName := Unit
  Operation := accepted.signature.Operation
  Slot op := (accepted.signature.head op).inputs.scope.Variable
  input _ _ := ()
  output _ := ()

def symbol : accepted.signature.Operation := ⟨PUnit.unit,PUnit.unit⟩

private theorem only_symbol (op : accepted.signature.Operation) : op = symbol := by
  rcases op with ⟨root,alt⟩
  cases root
  cases alt
  rfl

private def firstSlot : binaryProfile.Slot symbol := Sum.inl (Sum.inr PUnit.unit)
private def secondSlot : binaryProfile.Slot symbol := Sum.inr PUnit.unit

theorem distinct_slots : firstSlot ≠ secondSlot := fun different => nomatch different

private abbrev carrierOf (model : Algebra binaryProfile) : Presheaf.{0} :=
  space (model.carrier ())

private theorem slotCube (op : accepted.signature.Operation) (slot : binaryProfile.Slot op) :
    (accepted.signature.head op).inputs.scope.cube slot = 0 := by
  cases only_symbol op
  rcases slot with (impossible | fromFirst) | fromSecond
  · exact impossible.elim
  · rfl
  · rfl

private theorem resultCube (op : accepted.signature.Operation) :
    (accepted.signature.head op).cube = 0 := by
  cases only_symbol op
  rfl

private def inputValues (A : Presheaf.{0}) (op : accepted.signature.Operation)
    (env : (accepted.signature.head op).inputs.scope.Env (diagram A)) : ∀ _slot : binaryProfile.Slot op, A.At 0 :=
  fun slot => cast (congrArg A.At (slotCube op slot)) (env slot)

private def readInputValues (A : Presheaf.{0}) (op : accepted.signature.Operation)
    (values : ∀ _slot : binaryProfile.Slot op, A.At 0) :
    (accepted.signature.head op).inputs.scope.Env (diagram A) :=
  fun slot => cast (congrArg A.At (slotCube op slot).symm) (values slot)

private theorem input_read (A : Presheaf.{0}) (op : accepted.signature.Operation)
    (values : ∀ _slot : binaryProfile.Slot op, A.At 0) : inputValues A op (readInputValues A op values) = values := by
  funext slot
  exact cast_cast _ _ _

private abbrev vertexOutput (model : Algebra binaryProfile) (op : accepted.signature.Operation)
    (env : (accepted.signature.head op).inputs.scope.Env (diagram (carrierOf model))) : (carrierOf model).At 0 :=
  (model.operation op).cubical.apply (inputCube (inputValues _ op env))

/-- Rows indexed by their complete actual input environment, with
    output given by the coherent product-table operation at degree zero. -/
def actualRows (model : Algebra binaryProfile) : accepted.Rows (diagram (carrierOf model)) where
  Row op := (accepted.signature.head op).inputs.scope.Env (diagram (carrierOf model))
  input env slot := env slot
  output {op} env := cast (congrArg (carrierOf model).At (resultCube op).symm) (vertexOutput model op env)

theorem actualFull (model : Algebra binaryProfile) : accepted.Full (actualRows model) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro op first next same
    exact congrArg (actualRows model).output (funext same)
  · intro op env checks
    exact ⟨env,fun _ => rfl⟩
  · intro op row guard
    cases only_symbol op
    rcases guard with (no | ⟨_, notFirst⟩) | ⟨_, notSecond⟩
    · exact no.elim
    · cases notFirst
    · cases notSecond
  · intro i d law
    cases law with
    | index law => exact law.elim
    | endpoint law _ => exact law.elim

theorem actualSeparated (model : Algebra binaryProfile) : RowImage.Separated (actualRows model) := by
  intro op first next same
  exact funext same

private def diagramMap {A B : Presheaf.{0}} (move : Map A B) :
    DiagramMap (diagram A) (diagram B) :=
  ⟨fun _ => move, fun _ _ => rfl⟩

private theorem apply_cast {A B : Presheaf.{0}} (move : Map A B) {d e : Nat} (value : A.At d) (same : d = e) :
    move.apply (cast (congrArg A.At same) value) =
      cast (congrArg B.At same) (move.apply value) := by
  cases same
  rfl

private theorem inputs_map {A B : Presheaf.{0}} (move : Map A B)
    (op : accepted.signature.Operation)
    (env : (accepted.signature.head op).inputs.scope.Env (diagram A)) :
    inputValues B op (env.map (diagramMap move)) =
      (fun slot => move.apply (inputValues A op env slot)) :=
  funext fun slot => (apply_cast move (env slot) (slotCube op slot)).symm

private theorem tuple_map {source target : Algebra binaryProfile}
    (move : CoherentTableSeedComparison.TableMap (source.carrier ()) (target.carrier ()))
    (op : accepted.signature.Operation)
    (env : (accepted.signature.head op).inputs.scope.Env (diagram (carrierOf source))) :
    inputCube (table := fun _ => target.carrier ()) (inputValues _ op (env.map (diagramMap move.cubical))) =
      (productMap (fun _ => move)).cubical.apply (inputCube (table := fun _ => source.carrier ()) (inputValues _ op env)) :=
  congrArg (inputCube (table := fun _ => target.carrier ())) (inputs_map move.cubical op env)

private theorem output_read (model : Algebra binaryProfile) (op : accepted.signature.Operation)
    (env : (actualRows model).Row op) :
    cast (congrArg (carrierOf model).At (resultCube op)) ((actualRows model).output env) =
      vertexOutput model op env := by
  have returns {A : Presheaf.{0}} {d e : Nat} (same : d = e) (value : A.At e) :
      cast (congrArg A.At same) (cast (congrArg A.At same.symm) value) = value := by
    cases same
    rfl
  exact returns (A := carrierOf model) (resultCube op) (vertexOutput model op env)

/-- Strict preservation of the actual binary rows follows from
    the cubical operation square. -/
def actualStrict {source target : Algebra binaryProfile} (move : Hom binaryProfile source target) :
    RowImage.Strict (actualRows source) (actualRows target) where
  fst := diagramMap (move.atSort ()).cubical
  snd :=
    { row := fun env => env.map (diagramMap (move.atSort ()).cubical)
      input _ _ := rfl
      output {op} env := by
        let physical := (move.atSort ()).cubical
        have operation :
            vertexOutput target op (env.map (diagramMap physical)) = physical.apply (vertexOutput source op env) :=
          (congrArg (target.operation op).cubical.apply (tuple_map (move.atSort ()) op env)).trans
            (congrArg (fun maps => maps.cubical.apply
              (inputCube (table := fun _ => source.carrier ()) (inputValues _ op env))) (move.preserves op)).symm
        exact (congrArg (cast (congrArg (carrierOf target).At (resultCube op).symm)) operation).trans
          (apply_cast physical (vertexOutput source op env) (resultCube op).symm).symm }

/-- Read back the natural algebra square from a strict map of the
    actual binary row models. Vertex equality suffices for this
    coherent class, since natural operations are determined there. -/
noncomputable def actualDecode {source target : Algebra binaryProfile}
    (move : RowImage.Strict (actualRows source) (actualRows target)) : Hom binaryProfile source target where
  atSort _ := TableMap.decode (move.1.component ())
  preserves op := by
    let detected := TableMap.decode (move.1.component ())
    let physical := move.1.component ()
    have reads : detected.cubical = physical := TableMap.cubical_decode physical
    have carriers : diagramMap physical = move.1 := by
      apply DiagramMap.ext_components
      intro sortName d value
      cases sortName
      rfl
    apply TableMap.eq_at_vertices
    intro tuple
    let env := readInputValues (carrierOf source) op (slotCubes tuple)
    let nextEnv := move.2.row env
    have named : inputCube (inputValues (carrierOf source) op env) = tuple :=
      (congrArg inputCube (input_read (carrierOf source) op (slotCubes tuple))).trans (input_slot tuple)
    have mapEnv : nextEnv = env.map (diagramMap detected.cubical) :=
      (funext (move.2.input env)).trans
        (congrArg (fun map => env.map map) (carriers.symm.trans (congrArg diagramMap reads.symm)))
    have strict (value : (carrierOf source).At ((accepted.signature.head op).cube)) :
        (move.1.component ((accepted.signature.head op).sort)).apply value = physical.apply value :=
      congrArg (fun map => (map.component ((accepted.signature.head op).sort)).apply value) carriers.symm
    have witnessed : (actualRows target).output nextEnv = physical.apply ((actualRows source).output env) :=
      (move.2.output env).trans (strict ((actualRows source).output env))
    have readOutput : vertexOutput target op nextEnv = physical.apply (vertexOutput source op env) :=
      ((output_read target op nextEnv).symm.trans
        (congrArg (cast (congrArg (carrierOf target).At (resultCube op))) witnessed)).trans
        (((apply_cast physical ((actualRows source).output env) (resultCube op)).symm).trans
          (congrArg physical.apply (output_read source op env)))
    have normalized := (congrArg (fun map => map.apply ((source.operation op).cubical.apply tuple)) reads)
    exact normalized.trans (((congrArg physical.apply (congrArg (source.operation op).cubical.apply named)).symm).trans
      (readOutput.symm.trans
        ((congrArg (vertexOutput target op) mapEnv).trans
          ((congrArg (target.operation op).cubical.apply (tuple_map detected op env)).trans
            (congrArg (fun input => (target.operation op).cubical.apply
              ((productMap (fun _ => detected)).cubical.apply input)) named)))))

theorem decode_strict {source target : Algebra binaryProfile} (move : Hom binaryProfile source target) :
    actualDecode (actualStrict move) = move := by
  apply Hom.ext
  funext sortName
  cases sortName
  exact TableMap.decode_cubical _

theorem strict_decode {source target : Algebra binaryProfile}
    (move : RowImage.Strict (actualRows source) (actualRows target)) : actualStrict (actualDecode move) = move := by
  apply RowImage.Strict.ext (actualSeparated target)
  apply DiagramMap.ext_components
  intro sortName degree point
  cases sortName
  exact congrArg (fun map : Map (carrierOf source) (carrierOf target) => map.apply point)
    (TableMap.cubical_decode (move.1.component ()))

section SeededRows

open RelativeSeedSlices (Object Restriction)

private def noRoots : PEmpty → accepted.signature.Constructor := PEmpty.elim

def removeOperations : RelativeSeedSlices.Restriction chain (OperationReindex.indexed accepted.signature noRoots) accepted.signature :=
  RelativeSeedSlices.Restriction.indexed (C := chain) (big := accepted.signature) noRoots

def seedRows (seedTable : CoherentTableSeedComparison.Table.{0}) :
    RowImage.Rows ((OperationReindex.indexed accepted.signature noRoots).profile chain) (diagram (space seedTable)) where
  Row _ := PEmpty
  input row _ := row.elim
  output row := row.elim

variable (seedTable : CoherentTableSeedComparison.Table.{0})

set_option hygiene false in
local notation "SeedTables" => Seed.category (forget binaryProfile) (fun _ => seedTable)
set_option hygiene false in
local notation "SeedRows" => RelativeSeedSlices.fullCategory removeOperations accepted.written (seedRows seedTable)

/-- The actual accepted binary rows and literal old seed map. -/
def actualSeeded (model : (SeedTables).Obj) : (SeedRows).Obj :=
  ⟨diagram (carrierOf model.model), actualRows model.model, actualFull model.model,
    ⟨diagramMap (model.unit ()).cubical, ⟨PEmpty.elim, fun row _ => row.elim, fun row => row.elim⟩⟩⟩

def encodeSeeded {source target : (SeedTables).Obj} (move : (SeedTables).Hom source target) :
    (SeedRows).Hom (actualSeeded seedTable source) (actualSeeded seedTable target) where
  val := actualStrict move.val
  property := by
    apply RowImage.Strict.ext (removeOperations.separated _ (actualSeparated target.model))
    have atSort := congrFun move.property ()
    exact congrArg (fun map => diagramMap (TableMap.cubical map)) atSort

/-- The same strict triangle is read back, including its exact old
    seed arrow. The old signature is the empty indexed restriction. -/
noncomputable def decodeSeeded {source target : (SeedTables).Obj}
    (move : (SeedRows).Hom (actualSeeded seedTable source) (actualSeeded seedTable target)) :
    (SeedTables).Hom source target where
  val := actualDecode move.val
  property := by
    funext sortName
    cases sortName
    apply TableMap.eq_at_vertices
    intro cube
    have preserves := congrArg Sigma.fst move.property
    have strict :
        (move.val.1.component ()).apply ((source.unit ()).cubical.apply cube) =
          (target.unit ()).cubical.apply cube :=
      congrArg (fun map : DiagramMap (diagram (space seedTable)) (diagram (carrierOf target.model)) =>
        (map.component ()).apply cube) preserves
    have actual := TableMap.cubical_decode (move.val.1.component ())
    exact (congrArg (fun map : Map (carrierOf source.model) (carrierOf target.model) =>
      map.apply ((source.unit ()).cubical.apply cube)) actual).trans strict

theorem decode_encodeSeeded {source target : (SeedTables).Obj} (move : (SeedTables).Hom source target) :
    decodeSeeded seedTable (encodeSeeded seedTable move) = move :=
  Subtype.ext (decode_strict move.val)

theorem encode_decodeSeeded {source target : (SeedTables).Obj}
    (move : (SeedRows).Hom (actualSeeded seedTable source) (actualSeeded seedTable target)) :
    encodeSeeded seedTable (decodeSeeded seedTable move) = move :=
  Subtype.ext (strict_decode move.val)

theorem actual_certified_iff {source target : (SeedTables).Obj} (move : (SeedTables).Hom source target)
    (cof : Cofibrations) :
    Nonempty (LeftLeg cof (encodeSeeded seedTable move).val.1) ↔
      Nonempty (CubeLifting.HasFillers (move.val.atSort ()).cubical cof) :=
  ⟨fun ⟨lifts⟩ => ⟨lifts ()⟩, fun ⟨lifts⟩ => ⟨fun _ => lifts⟩⟩

end SeededRows

private def bitTable : CoherentTableSeedComparison.Table.{0} :=
  ⟨Bool,Bool,⟨false⟩⟩

/-- Independently variable components and labels enter both actual
    argument slots of the binary operator. -/
def bitAlgebra : Algebra binaryProfile where
  carrier _ := bitTable
  operation op := by
    cases only_symbol op
    exact ⟨fun values => Bool.xor (values firstSlot) (values secondSlot),
      fun _ labels => Bool.xor (labels firstSlot) (labels secondSlot)⟩

private def bit (value : Bool) : (space bitTable).At 0 := (value,fun _ => value)

private def bitRow (first second : Bool) : (actualRows bitAlgebra).Row symbol :=
  readInputValues _ symbol (fun slot => match slot with
    | .inl (.inl impossible) => impossible.elim
    | .inl (.inr _) => bit first
    | .inr _ => bit second)

set_option maxHeartbeats 600000 in
theorem distinct_operands_read :
    ((actualRows bitAlgebra).output (bitRow true false)).1 = true ∧
    ((actualRows bitAlgebra).output (bitRow false true)).1 = true ∧
    ((actualRows bitAlgebra).output (bitRow false false)).1 = false :=
  ⟨rfl,rfl,rfl⟩

end AcceptedBinary

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CoherentArityModels
