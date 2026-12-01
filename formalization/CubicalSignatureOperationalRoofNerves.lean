import CubicalSignatureOperationalPullbacks

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalRoofNerves

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open DeclarativeRaw.Named (Names)
open RoofLocalization (Model Strict Functor Inverse Transformation)
open OperationalPathModels (Program Derives OutputComplete Laws)
open OperationalPullbacks (generated generatedMap generated_ext)
open GuardedRoofComposition (Denominator)
open ComponentRoofNerves (CoversRows)
open RoofFillerIndependence (BareRoof)
open BrownDenominators (UniformLeg UniformRoof)
open RoofNerves

universe m u v

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} {header : Table.Checked sorts table}
  {body : Body (J := J) table} {I : Type m} {parts : I → Prefix (C := C) header body}
  (covers : Cover header body parts) {sortEq : DecidableEq J.Obj}

set_option hygiene false in
local notation "Written" => (stage (sortEq := sortEq) covers).written
set_option hygiene false in
local notation "Profile" => header.signature.profile C
set_option hygiene false in
local notation "Faces" => Cofibrations.original

variable (program : Program header.signature C) (laws : Laws (Written) program)
  (complete : ∀ carrier : Diagram.{m,m,m} J, OutputComplete (Written) program carrier)

set_option hygiene false in
local notation "Gen(" diagram ")" => generated covers program laws complete diagram
set_option hygiene false in
local notation "Map(" arrow ")" => generatedMap covers program laws complete arrow
set_option hygiene false in
local notation "Roofs(" a "," b ")" => ComponentRoofNerves.roofCategory covers (Gen(a)) (Gen(b))

variable {X Y Z : Diagram.{m,m,m} J}

/-- Every admitted target tuple has a lifted tuple with an actual
admission derivation. Output witnesses are computed by the program. -/
def CoversAdmission (arrow : DiagramMap X Y) : Prop :=
  ∀ {op} (tuple : ((Profile).scopeOf op).Env Y),
    Derives (Written) program Y (.admitted op tuple) →
    ∃ lifted : ((Profile).scopeOf op).Env X,
      Derives (Written) program X (.admitted op lifted) ∧ lifted.map arrow = tuple

/-- On generated operational models the real guarded row condition
is exactly coverage of operational derivations of input admission. -/
theorem coversRows_iff_admission (arrow : DiagramMap X Y) :
    CoversRows covers (Map(arrow)) ↔ CoversAdmission covers (sortEq := sortEq) program arrow := by
  constructor
  · intro covered op tuple admitted
    obtain ⟨output,computed⟩ := complete Y op tuple admitted
    let row : (Gen(Y)).rows.Row op := ⟨tuple,output,admitted,computed⟩
    obtain ⟨lifted,reads⟩ := covered row
    exact ⟨lifted.input,lifted.admitted,funext reads⟩
  · intro covered op row
    obtain ⟨lifted,admitted,reads⟩ := covered row.input row.admitted
    obtain ⟨output,computed⟩ := complete X op lifted admitted
    exact ⟨⟨lifted,output,admitted,computed⟩,congrFun reads⟩

/-- A guarded roof of generated models keeps the actual carrier apex
and its full guarded denominator certificate. Its strict endpoint
maps are canonical because operational outputs are deterministic. -/
structure OperationalRoof (X Y : Diagram.{m,m,m} J) where
  apex : Diagram.{m,m,m} J
  left : DiagramMap apex X
  right : DiagramMap apex Y
  denominator : Denominator covers (Map(left))

namespace OperationalRoof

variable (roof : OperationalRoof covers program laws complete X Y)

noncomputable def realize : (Roofs(X,Y)).Obj := by
  let uniform := Classical.choice roof.denominator.uniform
  let bare : BareRoof covers Faces (Gen(X)) (Gen(Y)) :=
    ⟨Gen(roof.apex),Map(roof.left),Map(roof.right),⟨fun sort => (uniform sort).lifts⟩⟩
  exact ⟨⟨bare,roof.denominator.uniform⟩,roof.denominator.rows⟩

end OperationalRoof

/-- Morphisms are the actual strict roof refinements, with no
replacement or reflection of the row equalities in their triangles. -/
noncomputable def operationalCategory (X Y : Diagram.{m,m,m} J) : SortCategory.{m+1,m} where
  Obj := OperationalRoof covers program laws complete X Y
  Hom first next := (Roofs(X,Y)).Hom (first.realize covers program laws complete) (next.realize covers program laws complete)
  id roof := (Roofs(X,Y)).id (roof.realize covers program laws complete)
  thenDo first next := (Roofs(X,Y)).thenDo first next
  id_then first := (Roofs(X,Y)).id_then first
  then_id first := (Roofs(X,Y)).then_id first
  assoc first next last := (Roofs(X,Y)).assoc first next last

set_option hygiene false in
local notation "Operational(" a "," b ")" => operationalCategory covers program laws complete a b

noncomputable def realize (X Y : Diagram.{m,m,m} J) : Functor (Operational(X,Y)) (Roofs(X,Y)) where
  obj := OperationalRoof.realize covers program laws complete
  map := id
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The carrier formulation remembers exactly uniform cubical lifts
and coverage of actual admitted input tuples. -/
structure DiagramRoof (X Y : Diagram.{m,m,m} J) where
  apex : Diagram.{m,m,m} J
  left : DiagramMap apex X
  right : DiagramMap apex Y
  uniform : Nonempty (UniformLeg left Faces)
  coversInputs : CoversAdmission covers (sortEq := sortEq) program left

namespace DiagramRoof

structure Refinement (first next : DiagramRoof covers (sortEq := sortEq) program X Y) where
  value : DiagramMap first.apex next.apex
  left : composeMap value next.left = first.left
  right : composeMap value next.right = first.right

namespace Refinement

variable {first next last : DiagramRoof covers (sortEq := sortEq) program X Y}

def identity (roof : DiagramRoof covers (sortEq := sortEq) program X Y) : Refinement covers program roof roof :=
  ⟨CoverModels.identity _,rfl,rfl⟩

def compose (one : Refinement covers program first next) (two : Refinement covers program next last) :
    Refinement covers program first last :=
  ⟨composeMap one.value two.value,
    (congrArg (composeMap one.value) two.left).trans one.left,
    (congrArg (composeMap one.value) two.right).trans one.right⟩

theorem ext {one two : Refinement covers program first next} (same : one.value = two.value) : one = two := by
  cases one
  cases two
  cases same
  rfl

end Refinement

end DiagramRoof

def diagramCategory (X Y : Diagram.{m,m,m} J) : SortCategory.{m+1,m} where
  Obj := DiagramRoof covers (sortEq := sortEq) program X Y
  Hom := DiagramRoof.Refinement covers (sortEq := sortEq) program
  id := DiagramRoof.Refinement.identity covers program
  thenDo := DiagramRoof.Refinement.compose covers program
  id_then _ := rfl
  then_id _ := rfl
  assoc _ _ _ := rfl

set_option hygiene false in
local notation "Geometric(" a "," b ")" => diagramCategory covers (sortEq := sortEq) program a b

def readRoof (roof : (Operational(X,Y)).Obj) : (Geometric(X,Y)).Obj :=
  ⟨roof.apex,roof.left,roof.right,roof.denominator.uniform,
    (coversRows_iff_admission covers program laws complete roof.left).mp roof.denominator.rows⟩

def writeRoof (roof : (Geometric(X,Y)).Obj) : (Operational(X,Y)).Obj :=
  ⟨roof.apex,roof.left,roof.right,
    ⟨roof.uniform,(coversRows_iff_admission covers program laws complete roof.left).mpr roof.coversInputs⟩⟩

noncomputable def read : Functor (Operational(X,Y)) (Geometric(X,Y)) where
  obj := readRoof covers program laws complete
  map move := ⟨move.value.carrier,
    congrArg Strict.carrier move.left,congrArg Strict.carrier move.right⟩
  map_id _ := rfl
  map_comp _ _ := rfl

noncomputable def write : Functor (Geometric(X,Y)) (Operational(X,Y)) where
  obj := writeRoof covers program laws complete
  map move := ⟨Map(move.value),
    generated_ext covers program laws complete move.left,generated_ext covers program laws complete move.right⟩
  map_id _ := BareRoof.Arrow.ext covers Faces (generated_ext covers program laws complete rfl)
  map_comp _ _ := BareRoof.Arrow.ext covers Faces (generated_ext covers program laws complete rfl)

theorem write_read :
    (write (X := X) (Y := Y) covers program laws complete).comp (read covers program laws complete) =
      Nerve.identity (Geometric(X,Y)) :=
  rfl

theorem read_write :
    (read (X := X) (Y := Y) covers program laws complete).comp (write covers program laws complete) =
      Nerve.identity (Operational(X,Y)) := by
  refine Functor.ext
    (first := (read (X := X) (Y := Y) covers program laws complete).comp (write covers program laws complete))
    (next := Nerve.identity (Operational(X,Y))) rfl ?_
  apply heq_of_eq
  funext _ _ move
  exact BareRoof.Arrow.ext covers Faces (generated_ext covers program laws complete rfl)

/-- Every degreewise guarded strict ladder over operational models
is recovered exactly from its underlying certified diagram ladder. -/
theorem reconstructSimplex {d : Nat} (simplex : Nerve.Simplex (Operational(X,Y)) d) :
    Nerve.map (write covers program laws complete) (Nerve.map (read covers program laws complete) simplex) = simplex := by
  refine Functor.ext
    (first := Nerve.map (write covers program laws complete) (Nerve.map (read covers program laws complete) simplex))
    (next := simplex) rfl ?_
  apply heq_of_eq
  funext _ _ move
  exact BareRoof.Arrow.ext covers Faces (generated_ext covers program laws complete rfl)

theorem reconstructDiagramSimplex {d : Nat} (simplex : Nerve.Simplex (Geometric(X,Y)) d) :
    Nerve.map (read covers program laws complete) (Nerve.map (write covers program laws complete) simplex) = simplex :=
  rfl

section TransportedChains

variable {E : SortCategory.{u,v}} {a b c x y z : E.Obj}

private def conjugate (first : E.Hom x a) {next : E.Hom y b}
    (inverse : Inverse next) (arrow : E.Hom a b) : E.Hom x y :=
  E.thenDo first (E.thenDo arrow inverse.inv)

private theorem conjugate_natural (first : E.Hom x a) {next : E.Hom y b}
    (inverse : Inverse next) (arrow : E.Hom a b) :
    E.thenDo (conjugate first inverse arrow) next = E.thenDo first arrow :=
  (E.assoc _ _ _).trans
    ((congrArg (E.thenDo first) (E.assoc _ _ _)).trans
      ((congrArg (fun move => E.thenDo first (E.thenDo arrow move)) inverse.inv_forward).trans
        (congrArg (E.thenDo first) (E.then_id arrow))))

private theorem conjugate_identity {first : E.Hom x a} (inverse : Inverse first) :
    conjugate first inverse (E.id a) = E.id x :=
  (congrArg (E.thenDo first) (E.id_then inverse.inv)).trans inverse.forward_inv

private theorem conjugate_compose (first : E.Hom x a) {middle : E.Hom y b} {last : E.Hom z c}
    (middleInverse : Inverse middle) (lastInverse : Inverse last) (f : E.Hom a b) (g : E.Hom b c) :
    conjugate first lastInverse (E.thenDo f g) =
      E.thenDo (conjugate first middleInverse f) (conjugate middle lastInverse g) := by
  apply Inverse.cancel_right lastInverse
  calc
    E.thenDo (conjugate first lastInverse (E.thenDo f g)) last = E.thenDo first (E.thenDo f g) :=
      conjugate_natural _ lastInverse _
    _ = E.thenDo (E.thenDo first f) g := (E.assoc _ _ _).symm
    _ = E.thenDo (E.thenDo (conjugate first middleInverse f) middle) g :=
      congrArg (fun value => E.thenDo value g) (conjugate_natural first middleInverse f).symm
    _ = E.thenDo (conjugate first middleInverse f) (E.thenDo middle g) := E.assoc _ _ _
    _ = E.thenDo (conjugate first middleInverse f) (E.thenDo (conjugate middle lastInverse g) last) :=
      congrArg (E.thenDo (conjugate first middleInverse f)) (conjugate_natural middle lastInverse g).symm
    _ = E.thenDo (E.thenDo (conjugate first middleInverse f) (conjugate middle lastInverse g)) last := (E.assoc _ _ _).symm

end TransportedChains

section Composition

set_option hygiene false in
local notation "ModelCat" => RoofLocalization.strictCategory covers sortEq

variable (first : OperationalRoof covers program laws complete X Y)
  (next : OperationalRoof covers program laws complete Y Z)

private noncomputable abbrev paired :=
  GuardedRoofComposition.composeRoof covers (first.realize covers program laws complete) (next.realize covers program laws complete)

private noncomputable abbrev merge :=
  OperationalPullbacks.pullbackInverse covers program laws complete first.right next.left

/-- The composed roof uses the actual pullback of the carrier legs.
The strict row maps are recovered by pairing the operational
derivations and transporting the paired denominator. -/
noncomputable def compose : OperationalRoof covers program laws complete X Z := by
  let left := composeMap (DiagramPullback.left first.right next.left) first.left
  let right := composeMap (DiagramPullback.right first.right next.left) next.right
  let actual := paired covers program laws complete first next
  let compare := merge covers program laws complete first next
  have original : Denominator covers actual.val.val.left := ⟨actual.val.property,actual.property⟩
  have repair : Denominator covers compare.inv :=
    Denominator.ofInverse covers
      ⟨OperationalPullbacks.toDirect covers program laws complete first.right next.left,
        compare.inv_forward,compare.forward_inv⟩
  have exactLeft : (ModelCat).thenDo compare.inv actual.val.val.left = Map(left) :=
    generated_ext covers program laws complete rfl
  exact ⟨_,left,right,exactLeft ▸ Denominator.compose covers repair original⟩

private theorem separated (D : Diagram.{m,m,m} J) : RowSeparated (Gen(D)).rows := by
  intro op one two same
  have inputs : one.input = two.input := funext same
  exact OperationalPathModels.Row.ext (Written) program inputs
    (OperationalPathModels.evaluation_unique (Written) program one.calculated (inputs.symm ▸ two.calculated))

/-- The comparison is a strict refinement carrying both original
roof triangles. Its value is the operational pullback comparison. -/
noncomputable def composeToPaired :
    (Roofs(X,Z)).Hom ((compose covers program laws complete first next).realize covers program laws complete)
      (paired covers program laws complete first next) :=
  ⟨(merge covers program laws complete first next).inv,
    generated_ext covers program laws complete rfl,generated_ext covers program laws complete rfl⟩

noncomputable def pairedToCompose :
    (Roofs(X,Z)).Hom (paired covers program laws complete first next)
      ((compose covers program laws complete first next).realize covers program laws complete) :=
  ⟨OperationalPullbacks.toDirect covers program laws complete first.right next.left,
    ComponentRoofNerves.strict_eq_of_carrier covers (separated covers program laws complete X) rfl,
    ComponentRoofNerves.strict_eq_of_carrier covers (separated covers program laws complete Z) rfl⟩

/-- The exact comparison does not identify or forget any guard
witnesses: both arrows are strict refinements and inverse. -/
noncomputable def composeComparison :
    Inverse (E := Roofs(X,Z)) (composeToPaired covers program laws complete first next) :=
  let comparison := merge covers program laws complete first next
  ⟨pairedToCompose covers program laws complete first next,
    BareRoof.Arrow.ext covers Faces comparison.inv_forward,
    BareRoof.Arrow.ext covers Faces comparison.forward_inv⟩

section EveryDegree

variable {d : Nat} (firstSimplex : Nerve.Simplex (Operational(X,Y)) d)
  (nextSimplex : Nerve.Simplex (Operational(Y,Z)) d)

private noncomputable abbrev pairedSimplex := GuardedRoofComposition.composeSimplex covers
  (Nerve.map (realize covers program laws complete X Y) firstSimplex)
  (Nerve.map (realize covers program laws complete Y Z) nextSimplex)

/-- Horizontal composition in every degree of the operational
roof nerve, reconstructed from the original paired strict ladder. -/
noncomputable def composeSimplex : Nerve.Simplex (Operational(X,Z)) d where
  obj vertex := compose covers program laws complete (firstSimplex.obj vertex) (nextSimplex.obj vertex)
  map {earlier later} arrow :=
    conjugate (E := Roofs(X,Z)) (composeToPaired covers program laws complete (firstSimplex.obj earlier) (nextSimplex.obj earlier))
      (composeComparison covers program laws complete (firstSimplex.obj later) (nextSimplex.obj later))
      ((pairedSimplex covers program laws complete firstSimplex nextSimplex).map arrow)
  map_id vertex := by
    have identity := (pairedSimplex covers program laws complete firstSimplex nextSimplex).map_id vertex
    exact (congrArg (conjugate (E := Roofs(X,Z)) (composeToPaired covers program laws complete (firstSimplex.obj vertex) (nextSimplex.obj vertex))
      (composeComparison covers program laws complete (firstSimplex.obj vertex) (nextSimplex.obj vertex))) identity).trans
      (conjugate_identity (E := Roofs(X,Z)) _)
  map_comp {a b c} one two := by
    let original := pairedSimplex covers program laws complete firstSimplex nextSimplex
    let start := composeToPaired covers program laws complete (firstSimplex.obj a) (nextSimplex.obj a)
    let middle := composeComparison covers program laws complete (firstSimplex.obj b) (nextSimplex.obj b)
    let final := composeComparison covers program laws complete (firstSimplex.obj c) (nextSimplex.obj c)
    exact (congrArg (conjugate (E := Roofs(X,Z)) start final) (original.map_comp one two)).trans
      (conjugate_compose (E := Roofs(X,Z)) start middle final (original.map one) (original.map two))

/-- Comparison with the genuine paired-row composition in each
ordinal diagram is natural and invertible at every vertex. -/
noncomputable def composeSimplexComparison :
    Transformation (Nerve.map (realize covers program laws complete X Z)
      (composeSimplex covers program laws complete firstSimplex nextSimplex))
      (pairedSimplex covers program laws complete firstSimplex nextSimplex) where
  component vertex := composeToPaired covers program laws complete (firstSimplex.obj vertex) (nextSimplex.obj vertex)
  natural {a b} arrow :=
    conjugate_natural (E := Roofs(X,Z)) (composeToPaired covers program laws complete (firstSimplex.obj a) (nextSimplex.obj a))
      (composeComparison covers program laws complete (firstSimplex.obj b) (nextSimplex.obj b))
      ((pairedSimplex covers program laws complete firstSimplex nextSimplex).map arrow)

theorem composeSimplex_natural {e : Nat} (change : Nerve.OrdinalMap e d) :
    composeSimplex covers program laws complete (Nerve.restrict firstSimplex change) (Nerve.restrict nextSimplex change) =
      Nerve.restrict (composeSimplex covers program laws complete firstSimplex nextSimplex) change :=
  rfl

theorem composeSimplexComparison_natural {e : Nat} (change : Nerve.OrdinalMap e d) :
    HEq (composeSimplexComparison covers program laws complete
      (Nerve.restrict firstSimplex change) (Nerve.restrict nextSimplex change))
      (Nerve.restrictTransformation (composeSimplexComparison covers program laws complete firstSimplex nextSimplex) change) :=
  HEq.rfl

end EveryDegree

end Composition

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalRoofNerves
