import CubicalSignatureGuardedCarrierReflection
import CubicalSignatureKernelPathRows

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedSaturatedEquivalences

open BoundSides (CubeSub)
open CarrierAdjointification (NaturalPath NaturalZigzag WeakInverse)
open RoofLocalization (Functor Inverse)
open GuardedCarrierReflection (mapInverse composeInverse)

universe m u v

namespace GeneralizedCubes

variable {A B : Presheaf.{m}} {d : Nat}

/-- A homotopy between two generalized cubes retains the actual
extra cubical coordinate and its full signed endpoints. -/
structure Path (first next : A.At d) where
  line : A.At (d+1)
  lower : A.restrict line (CubeSub.close false) = first
  upper : A.restrict line (CubeSub.close true) = next

inductive Zigzag : A.At d → A.At d → Type m
  | refl (value : A.At d) : Zigzag value value
  | forward {first next} : Path first next → Zigzag first next
  | backward {first next} : Path next first → Zigzag first next
  | thenPath {first next last} : Zigzag first next → Zigzag next last → Zigzag first last

def Zigzag.reverse : ∀ {first next : A.At d}, Zigzag first next → Zigzag next first
  | _, _, .refl point => .refl point
  | _, _, .forward path => .backward path
  | _, _, .backward path => .forward path
  | _, _, .thenPath prior next => .thenPath (Zigzag.reverse next) (Zigzag.reverse prior)

def Path.map (arrow : Map A B) {first next : A.At d} (edge : Path first next) :
    Path (arrow.apply first) (arrow.apply next) where
  line := arrow.apply edge.line
  lower := (arrow.natural edge.line (CubeSub.close false)).trans (congrArg arrow.apply edge.lower)
  upper := (arrow.natural edge.line (CubeSub.close true)).trans (congrArg arrow.apply edge.upper)

def Zigzag.map (arrow : Map A B) : ∀ {first next : A.At d}, Zigzag first next → Zigzag (arrow.apply first) (arrow.apply next)
  | _, _, .refl point => .refl (arrow.apply point)
  | _, _, .forward path => .forward (path.map arrow)
  | _, _, .backward path => .backward (path.map arrow)
  | _, _, .thenPath prior next => .thenPath (Zigzag.map arrow prior) (Zigzag.map arrow next)

def atCube {first next : Map A B} (value : A.At d) :
    NaturalZigzag first next → Zigzag (first.apply value) (next.apply value)
  | .refl map => .refl (map.apply value)
  | .forward path => .forward ⟨path.line value,path.lower value,path.upper value⟩
  | .backward path => .backward ⟨path.line value,path.lower value,path.upper value⟩
  | .thenPath left right => .thenPath (atCube value left) (atCube value right)

def setoid (A : Presheaf.{m}) (d : Nat) : Setoid (A.At d) where
  r first next := Nonempty (Zigzag first next)
  iseqv := ⟨fun point => ⟨.refl point⟩, fun ⟨trace⟩ => ⟨trace.reverse⟩,
    fun ⟨first⟩ ⟨next⟩ => ⟨.thenPath first next⟩⟩

abbrev Components (A : Presheaf.{m}) (d : Nat) := Quotient (setoid A d)

def component (cube : A.At d) : Components A d := Quotient.mk _ cube

theorem component_eq_iff {first next : A.At d} :
    component first = component next ↔ Nonempty (Zigzag first next) :=
  ⟨Quotient.exact (s := setoid A d),Quotient.sound (s := setoid A d)⟩

def componentMap (arrow : Map A B) : Components A d → Components B d :=
  Quotient.lift (fun cube => component (arrow.apply cube))
    (fun _ _ ⟨trace⟩ => component_eq_iff.mpr ⟨trace.map arrow⟩)

theorem componentMap_id (source : Components A d) :
    componentMap (Map.identityMap A) source = source := by
  obtain ⟨cube, rfl⟩ := Quotient.exists_rep source
  rfl

theorem componentMap_comp {C : Presheaf.{m}} (first : Map A B) (next : Map B C) (source : Components A d) :
    componentMap (first.thenMap next) source = componentMap next (componentMap first source) := by
  obtain ⟨cube, rfl⟩ := Quotient.exists_rep source
  rfl

theorem componentMap_left_inverse (arrow : Map A B) (weak : WeakInverse arrow) (source : Components A d) :
    componentMap weak.inverse (componentMap arrow source) = source := by
  obtain ⟨cube, rfl⟩ := Quotient.exists_rep source
  exact component_eq_iff.mpr ⟨atCube cube weak.unit⟩

theorem componentMap_injective (arrow : Map A B) (weak : WeakInverse arrow) :
    Function.Injective (componentMap (d := d) arrow) := fun {_ _} h =>
  (componentMap_left_inverse arrow weak _).symm.trans
    ((congrArg (componentMap weak.inverse) h).trans (componentMap_left_inverse arrow weak _))

section Fibrant

open BrownMappingPathDenominators (CarrierKan fibreData)
open CarrierAdjointification (OpenSquare)

private def Path.reverse {first next : A.At d} (edge : Path first next) : Path next first :=
  ⟨A.restrict edge.line (reverseLineSub d),
    (restrict_reverseLine_close A edge.line false).trans edge.upper,
    (restrict_reverseLine_close A edge.line true).trans edge.lower⟩

private def Path.constant (cube : A.At d) : Path cube cube :=
  ⟨A.restrict cube CubeSub.weaken,restrict_weaken_close A cube false,restrict_weaken_close A cube true⟩

private def appendSquare {first middle last : A.At d} (left : Path first middle) (right : Path middle last) :
    OpenSquare (fibreData (Map.identityMap A)).baseOver d where
  parameter := (fibreData (Map.identityMap A)).baseOver.apply (A.restrict left.line CubeSub.weaken)
  cap := left.line
  sides side := if side then right.line else A.restrict first CubeSub.weaken
  capAt := rfl
  sideAt _ := rfl
  meets side := by
    cases side
    · exact (restrict_weaken_close A first false).trans left.lower.symm
    · exact right.lower.trans left.upper.symm

private def Path.append (kan : CarrierKan A) {first middle last : A.At d}
    (left : Path first middle) (right : Path middle last) : Path first last :=
  let square := appendSquare left right
  ⟨square.output kan, (square.output_face kan false).trans (restrict_weaken_close A first true),
    (square.output_face kan true).trans right.upper⟩

/-- A finite zigzag of generalized cubes yields a single actual
cubical line on a fibrant carrier. -/
def Zigzag.single (kan : CarrierKan A) : ∀ {first next : A.At d}, Zigzag first next → Path first next
  | _, _, .refl cube => Path.constant cube
  | _, _, .forward path => path
  | _, _, .backward path => path.reverse
  | _, _, .thenPath first next => (Zigzag.single kan first).append kan (Zigzag.single kan next)

theorem exists_path_of_component (kan : CarrierKan A) {first next : A.At d}
    (equal : component first = component next) : Nonempty (Path first next) := by
  obtain ⟨path⟩ := component_eq_iff.mp equal
  exact ⟨path.single kan⟩

end Fibrant

end GeneralizedCubes

section Geometry

open BrownPathRows (EndpointPairs)
open GeneralizedCubes (component component_eq_iff)

variable {J : SortCategory.{m,m}} {X Q : Diagram.{m,m,m} J}
  (projection : DiagramMap X Q) (geometry : EndpointPairs projection)

include geometry

private theorem path_projection {i : J.Obj} {d : Nat} {first next : (X.carrier i).At d}
    (path : GeneralizedCubes.Path first next) :
      (projection.component i).apply first = (projection.component i).apply next :=
  (congrArg (projection.component i).apply path.lower).symm.trans
    ((geometry.compatible path.line).symm.trans (congrArg (projection.component i).apply path.upper))

private theorem zigzag_projection {i : J.Obj} {d : Nat} {first next : (X.carrier i).At d}
    (path : GeneralizedCubes.Zigzag first next) :
      (projection.component i).apply first = (projection.component i).apply next := by
  induction path with
  | refl _ => rfl
  | forward step => exact path_projection projection geometry step
  | backward step => exact (path_projection projection geometry step).symm
  | thenPath _ _ one two => exact one.trans two

/-- In the actual endpoint-pair geometry, equality of generalized
cube components is exactly equality of their projected values. -/
theorem component_eq_iff_projection {i : J.Obj} {d : Nat} (first next : (X.carrier i).At d) :
    component first = component next ↔ (projection.component i).apply first = (projection.component i).apply next := by
  constructor
  · intro agrees
    obtain ⟨path⟩ := component_eq_iff.mp agrees
    exact zigzag_projection projection geometry path
  · intro agrees
    let pair : ((DiagramPullback.diagram projection projection).carrier i).At d := ⟨(first,next),agrees.symm⟩
    exact component_eq_iff.mpr ⟨.forward ⟨geometry.assemble pair,geometry.reads pair false,geometry.reads pair true⟩⟩

end Geometry

section AdmittedRows

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open DeclarativeRaw.Named (Names)
open RoofLocalization (Model Strict)
open GuardedRoofComposition (Denominator)
open ComponentRoofNerves (CoversRows)
open GuardedCarrierReflection (sortwise strictCarrier localize guardedLocalization localizedInverse_reflects_weak)
open GeneralizedCubes (component componentMap componentMap_injective)
open BrownDenominators (UniformLeg)

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} {header : Table.Checked sorts table}
  {body : Body (J := J) table} {I : Type m} {parts : I → Prefix (C := C) header body}
  (covers : Cover header body parts) {sortEq : DecidableEq J.Obj}

set_option hygiene false in
local notation "Models" => Model covers sortEq
set_option hygiene false in
local notation "ModelCat" => RoofLocalization.strictCategory covers sortEq
set_option hygiene false in
local notation "Args(" op ")" => (header.signature.head op).inputs.scope

open GeneralizedCubes

def tupleComponents (model : Models) (op : header.signature.Operation) :=
  ∀ slot : (Args(op)).Variable,
    Components (model.carrier.carrier ((Args(op)).sort slot)) ((Args(op)).cube slot)

def rowTuple (model : Models) {op : header.signature.Operation} (row : model.rows.Row op) :
    tupleComponents covers model op :=
  fun slot => component (model.rows.input row slot)

/-- Closed under all ambient component comparisons, but inhabited
only by the input tuple of an actual admitted row. -/
def admittedComponents (model : Models) (op : header.signature.Operation) :=
  {inputs : tupleComponents covers model op // ∃ row : model.rows.Row op, rowTuple covers model row = inputs}

variable {A B D : Models}

def admittedMap (arrow : (ModelCat).Hom A B) (op : header.signature.Operation) :
    admittedComponents covers A op → admittedComponents covers B op :=
  fun input => ⟨fun slot => componentMap (arrow.carrier.component ((Args(op)).sort slot)) (input.val slot), by
    obtain ⟨row,exact⟩ := input.property
    refine ⟨arrow.rows.row row, funext fun slot => ?_⟩
    exact (congrArg component (arrow.rows.input row slot)).trans
      (congrArg (componentMap (arrow.carrier.component ((Args(op)).sort slot))) (congrFun exact slot))⟩

def sets : SortCategory.{m+1,m} where
  Obj := Type m
  Hom A B := A → B
  id _ := id
  thenDo first next := next ∘ first
  id_then _ := rfl
  then_id _ := rfl
  assoc _ _ _ := rfl

def rowComponentsFunctor (op : header.signature.Operation) : Functor ModelCat sets where
  obj model := admittedComponents covers model op
  map arrow := admittedMap covers arrow op
  map_id _ := funext fun input => Subtype.ext (funext fun slot => componentMap_id (input.val slot))
  map_comp first next := funext fun input => Subtype.ext (funext fun slot =>
    componentMap_comp (first.carrier.component ((Args(op)).sort slot))
      (next.carrier.component ((Args(op)).sort slot)) (input.val slot))

theorem admittedMap_injective (arrow : (ModelCat).Hom A B)
    (weak : ∀ sort, Nonempty (WeakInverse (arrow.carrier.component sort))) (op : header.signature.Operation) :
    Function.Injective (admittedMap covers arrow op) := by
  intro first next equal
  apply Subtype.ext
  funext slot
  obtain ⟨inverse⟩ := weak ((Args(op)).sort slot)
  exact componentMap_injective (arrow.carrier.component ((Args(op)).sort slot)) inverse
    (congrFun (congrArg Subtype.val equal) slot)

theorem admittedMap_surjective_of_rows (arrow : (ModelCat).Hom A B)
    (coversRows : CoversRows covers arrow) (op : header.signature.Operation) :
    Function.Surjective (admittedMap covers arrow op) := by
  intro target
  obtain ⟨row,reads⟩ := target.property
  obtain ⟨original,inputs⟩ := coversRows row
  refine ⟨⟨rowTuple covers A original,original,rfl⟩,Subtype.ext (funext fun slot => ?_)⟩
  exact (congrArg component ((arrow.rows.input original slot).symm.trans (inputs slot))).trans (congrFun reads slot)

private noncomputable def setInverse {U V : Type m} {map : U → V}
    (injective : Function.Injective map) (surjective : Function.Surjective map) :
    Inverse (E := sets) map where
  inv point := Classical.choose (surjective point)
  forward_inv := funext fun point => injective (Classical.choose_spec (surjective (map point)))
  inv_forward := funext fun point => Classical.choose_spec (surjective point)

theorem set_inverse_surjective {U V : Type m} {map : U → V} (inverse : Inverse (E := sets) map) :
    Function.Surjective map := by
  intro point
  exact ⟨inverse.inv point,congrFun inverse.inv_forward point⟩

/-- Uniform carrier lifting gives ambient component injectivity.
Actual row coverage gives surjectivity onto the admitted components. -/
noncomputable def invertAdmitted (op : header.signature.Operation) (arrow : (ModelCat).Hom A B)
    (denominator : Denominator covers arrow) :
    Inverse ((rowComponentsFunctor covers op).map arrow) := by
  let lift := Classical.choice denominator.uniform
  have weak (sort : J.Obj) : Nonempty (WeakInverse (arrow.carrier.component sort)) :=
    (GuardedCarrierReflection.Carrier.inverse_iff_weak _).mp
      ⟨GuardedCarrierReflection.Carrier.inverseOfUniform _ (lift sort)⟩
  exact setInverse (admittedMap_injective covers arrow weak op)
    (admittedMap_surjective_of_rows covers arrow denominator.rows op)

section CategoryLaws

variable {P : SortCategory.{u,v}} {E : SortCategory.{m+1,m}} (F : Functor P E)
  {first middle last : P.Obj} (initial : P.Hom first middle) (next : P.Hom middle last)

private def invertMapComp (lower : Inverse (F.map initial)) (upper : Inverse (F.map next)) :
    Inverse (F.map (P.thenDo initial next)) :=
  (F.map_comp initial next).symm ▸ composeInverse lower upper

private def reverseInverse {a b : E.Obj} {arrow : E.Hom a b} (inverse : Inverse arrow) :
    Inverse inverse.inv :=
  ⟨arrow, inverse.inv_forward, inverse.forward_inv⟩

private def invertMapSecond (lower : Inverse (F.map initial)) (both : Inverse (F.map (P.thenDo initial next))) :
    Inverse (F.map next) := by
  have combined : Inverse (E.thenDo (F.map initial) (F.map next)) := F.map_comp initial next ▸ both
  have exactMap : E.thenDo lower.inv (E.thenDo (F.map initial) (F.map next)) = F.map next :=
    (E.assoc lower.inv (F.map initial) (F.map next)).symm.trans
      ((congrArg (fun map => E.thenDo map (F.map next)) lower.inv_forward).trans (E.id_then _))
  exact exactMap ▸ composeInverse (reverseInverse lower) combined

private def invertMapFirst (upper : Inverse (F.map next)) (both : Inverse (F.map (P.thenDo initial next))) :
    Inverse (F.map initial) := by
  have combined : Inverse (E.thenDo (F.map initial) (F.map next)) := F.map_comp initial next ▸ both
  have exactMap : E.thenDo (E.thenDo (F.map initial) (F.map next)) upper.inv = F.map initial :=
    (E.assoc (F.map initial) (F.map next) upper.inv).trans
      ((congrArg (E.thenDo (F.map initial)) upper.forward_inv).trans (E.then_id _))
  exact exactMap ▸ composeInverse combined (reverseInverse upper)

end CategoryLaws

section Saturated

variable (sortEq)

private theorem carrierInverse_iff (arrow : (ModelCat).Hom A B) :
    Nonempty (Inverse ((strictCarrier covers sortEq).map arrow)) ↔
      ∀ sort, Nonempty (WeakInverse (arrow.carrier.component sort)) := by
  constructor
  · rintro ⟨inverse⟩ sort
    exact (GuardedCarrierReflection.Carrier.inverse_iff_weak _).mp
      ⟨⟨inverse.inv sort, congrFun inverse.forward_inv sort, congrFun inverse.inv_forward sort⟩⟩
  · intro weak
    let lifts sort := Classical.choice ((GuardedCarrierReflection.Carrier.inverse_iff_weak _).mpr (weak sort))
    exact ⟨⟨fun sort => (lifts sort).inv, funext fun sort => (lifts sort).forward_inv,
      funext fun sort => (lifts sort).inv_forward⟩⟩

/-- The invariant measured by both the carrier homotopy functor and
the actual admitted input components of all written constructors. -/
structure Saturated (arrow : (ModelCat).Hom A B) : Prop where
  carrier : Nonempty (Inverse ((strictCarrier covers sortEq).map arrow))
  rows : ∀ op, Nonempty (Inverse ((rowComponentsFunctor covers op).map arrow))

theorem saturated_iff_weak_and_surjective (arrow : (ModelCat).Hom A B) :
    Saturated covers sortEq arrow ↔
      (∀ sort, Nonempty (WeakInverse (arrow.carrier.component sort))) ∧
        (∀ op, Function.Surjective (admittedMap covers arrow op)) := by
  constructor
  · intro saturated
    refine ⟨(carrierInverse_iff covers sortEq arrow).mp saturated.carrier,?_⟩
    intro op
    obtain ⟨inverse⟩ := saturated.rows op
    exact set_inverse_surjective inverse
  · rintro ⟨weak,rows⟩
    refine ⟨(carrierInverse_iff covers sortEq arrow).mpr weak,?_⟩
    intro op
    exact ⟨setInverse (admittedMap_injective covers arrow weak op) (rows op)⟩

namespace Saturated

variable {sortEq}

theorem ofDenominator (arrow : (ModelCat).Hom A B) (yes : Denominator covers arrow) :
    Saturated covers sortEq arrow :=
  ⟨⟨GuardedCarrierReflection.invertDenominator covers sortEq arrow yes⟩,
    fun op => ⟨invertAdmitted covers op arrow yes⟩⟩

theorem identity (model : Models) : Saturated covers sortEq ((ModelCat).id model) :=
  ofDenominator covers _ (Denominator.identity covers model)

variable {initial : (ModelCat).Hom A B} {next : (ModelCat).Hom B D}

theorem compose (first : Saturated covers sortEq initial) (second : Saturated covers sortEq next) :
    Saturated covers sortEq ((ModelCat).thenDo initial next) := by
  classical
  exact ⟨⟨invertMapComp (strictCarrier covers sortEq) initial next
      (Classical.choice first.carrier) (Classical.choice second.carrier)⟩,
    fun op => ⟨invertMapComp (rowComponentsFunctor covers op) initial next
      (Classical.choice (first.rows op)) (Classical.choice (second.rows op))⟩⟩

theorem right_of_comp (first : Saturated covers sortEq initial)
    (both : Saturated covers sortEq ((ModelCat).thenDo initial next)) :
    Saturated covers sortEq next := by
  exact ⟨⟨invertMapSecond (strictCarrier covers sortEq) initial next
      (Classical.choice first.carrier) (Classical.choice both.carrier)⟩,
    fun op => ⟨invertMapSecond (rowComponentsFunctor covers op) initial next
      (Classical.choice (first.rows op)) (Classical.choice (both.rows op))⟩⟩

theorem left_of_comp (second : Saturated covers sortEq next)
    (both : Saturated covers sortEq ((ModelCat).thenDo initial next)) :
    Saturated covers sortEq initial := by
  exact ⟨⟨invertMapFirst (strictCarrier covers sortEq) initial next
      (Classical.choice second.carrier) (Classical.choice both.carrier)⟩,
    fun op => ⟨invertMapFirst (rowComponentsFunctor covers op) initial next
      (Classical.choice (second.rows op)) (Classical.choice (both.rows op))⟩⟩

end Saturated

noncomputable def localizedAdmitted (op : header.signature.Operation) :
    Functor (guardedLocalization covers sortEq) sets :=
  GuardedCarrierReflection.Localization.descend (Denominator covers)
    (rowComponentsFunctor covers op) (invertAdmitted covers op)

theorem localizedAdmitted_graph (op : header.signature.Operation) :
    (localize covers sortEq).comp (localizedAdmitted covers sortEq op) = rowComponentsFunctor covers op :=
  GuardedCarrierReflection.Localization.descend_graph _ _ _

/-- The actual ordinary guarded localization cannot invert a strict
map detected by either the carrier or any admitted component. -/
theorem Saturated.ofLocalizedInverse (arrow : (ModelCat).Hom A B) (inverse : Inverse ((localize covers sortEq).map arrow)) :
    Saturated covers sortEq arrow :=
  ⟨⟨mapInverse (GuardedCarrierReflection.localizedCarrier covers sortEq) inverse⟩,
    fun op => ⟨mapInverse (localizedAdmitted covers sortEq op) inverse⟩⟩

end Saturated

section ProjectedCarriers

open BrownPathRows (EndpointPairs)
open BrownMappingPathDenominators (CarrierKan)
open BrownWellFoundedMatching (RootedChart matchingCone)

variable {Q : Diagram.{m,m,m} J} (projection : DiagramMap B.carrier Q)
  (geometry : EndpointPairs projection)

include geometry

/-- The invariant's surjectivity condition has exactly the original
projected coverage meaning in the paired-row path construction. -/
theorem admitted_surjective_iff_projected (arrow : (ModelCat).Hom A B) :
    (∀ op, Function.Surjective (admittedMap covers arrow op)) ↔
      KernelPathRows.ProjectedCoverage covers projection arrow := by
  constructor
  · intro surj op target
    let cls : admittedComponents covers B op := ⟨rowTuple covers B target,target,rfl⟩
    obtain ⟨input,agreement⟩ := surj op cls
    obtain ⟨row,exactInput⟩ := input.property
    refine ⟨row, fun slot => (component_eq_iff_projection projection geometry _ _).mp ?_⟩
    exact (congrArg (componentMap (arrow.carrier.component ((Args(op)).sort slot)))
      (congrFun exactInput slot)).trans (congrFun (congrArg Subtype.val agreement) slot)
  · intro alle op input
    obtain ⟨target,exactInput⟩ := input.property
    obtain ⟨base,agreement⟩ := alle target
    refine ⟨⟨rowTuple covers A base,base,rfl⟩,Subtype.ext (funext fun slot => ?_)⟩
    exact ((component_eq_iff_projection projection geometry _ _).mpr (agreement slot)).trans
      (congrFun exactInput slot)

variable (sortEq)

/-- The actual guarded localization inverts precisely the saturated
maps in this class of checked endpoint-pair models. The row condition
uses admitted components before mapping-path factorization. -/
theorem localized_inverse_iff_saturated_of_kernel (arrow : (ModelCat).Hom A B)
    (aligned : KernelPathRows.KernelAligned projection B.rows)
    (sourceKan : ∀ sort, CarrierKan (A.carrier.carrier sort))
    (targetKan : ∀ sort, CarrierKan (B.carrier.carrier sort))
    (charts : ∀ sort, RootedChart J sort)
    (matchingKan : ∀ sort (node : (charts sort).shape.Node),
      Kan Cofibrations.original (matchingCone (charts sort).shape B.carrier node)) :
    Nonempty (Inverse ((localize covers sortEq).map arrow)) ↔ Saturated covers sortEq arrow := by
  constructor
  · rintro ⟨inverse⟩
    exact Saturated.ofLocalizedInverse covers sortEq arrow inverse
  · intro saturated
    obtain ⟨weak,rows⟩ := (saturated_iff_weak_and_surjective covers sortEq arrow).mp saturated
    exact ⟨KernelPathRows.inverseInOfProjectedWeakInverse covers projection geometry arrow aligned
      (localize covers sortEq) (fun map yes => GuardedCarrierReflection.Localization.inverts (Denominator covers) map yes)
      charts matchingKan sourceKan targetKan (fun sort => Classical.choice (weak sort))
      ((admitted_surjective_iff_projected covers projection geometry arrow).mp rows)⟩

end ProjectedCarriers

section CheckedPaths

open BrownMappingPaths (CheckedPathRows pathDiagram endpointDiagram)
open BrownMappingPathDenominators (CarrierKan strictRightUniform inverseInOfRightDenominator)
open BrownWellFoundedMatching (RootedChart matchingCone)

set_option hygiene false in
local notation "Written" => (stage (sortEq := sortEq) covers).written

set_option hygiene false in
local notation "Test(" op "," guard ")" => (((Written).domains.context op).test C guard)

variable (checked : CheckedPathRows covers B)

/-- The actual written guards of a checked path model may be tested
at the two endpoints. This is an additional semantic property of
the guards, and does not demand uniqueness of internal paths. -/
def CheckedEndpointGuards : Prop :=
  ∀ op (input : (Args(op)).Env (pathDiagram B.carrier)),
    (∀ side guard, (Test(op,guard)).Holds B.rows (input.map (endpointDiagram B.carrier side))) →
      ∀ guard, (Test(op,guard)).Holds checked.rows input

/-- The kernel-aligned construction supplies endpoint completeness
by its verified evaluation of each guard in both coordinates. -/
theorem checkedEndpointGuards_of_kernel {Core : Diagram.{m,m,m} J}
    (projection : DiagramMap B.carrier Core) (geometry : BrownPathRows.EndpointPairs projection)
    (aligned : KernelPathRows.KernelAligned projection B.rows) :
    CheckedEndpointGuards covers (KernelPathRows.checked_ofKernel covers projection geometry aligned) := by
  intro op input ends guard
  exact (KernelPathRows.path_guard_iff projection B.rows aligned geometry input (Test(op,guard))).mpr
    ⟨ends false guard,ends true guard⟩

/-- Equal ambient input components need one admitted path row
between the endpoint input tuples. Endpoint witnesses are compared
by their full inputs, as in the guarded denominator condition. -/
def AdmittedPathConnected : Prop :=
  ∀ {op : header.signature.Operation} (first next : B.rows.Row op),
    rowTuple covers B first = rowTuple covers B next →
      ∃ line : checked.rows.Row op,
        (∀ slot, B.rows.input ((checked.atEnd false).row line) slot = B.rows.input first slot) ∧
        (∀ slot, B.rows.input ((checked.atEnd true).row line) slot = B.rows.input next slot)

/-- When admitted component tuples determine the literal input tuples,
the checked constant row supplies the required path. No condition is
imposed on the admissibility of other paths between those inputs. -/
theorem admittedPathConnected_of_tuple_reflection
    (reflects : ∀ {op : header.signature.Operation} (first next : B.rows.Row op),
      rowTuple covers B first = rowTuple covers B next →
        ∀ slot, B.rows.input first slot = B.rows.input next slot) : AdmittedPathConnected covers checked := by
  intro op first next equal
  exact ⟨checked.reflexive.row first,
    fun slot => congrArg (fun row => B.rows.input row slot) (checked.constantEnds false op first),
    fun slot => (congrArg (fun row => B.rows.input row slot) (checked.constantEnds true op first)).trans
      (reflects first next equal slot)⟩

/-- Universal endpoint guard testing ensures the existence of an
admitted path row. It suffices to choose one line in each slot. -/
theorem admittedPathConnected_of_guards (guardCompatibility : CheckedEndpointGuards covers checked)
    (targetKan : ∀ sort, CarrierKan (B.carrier.carrier sort)) : AdmittedPathConnected covers checked := by
  intro op first next equal
  let point slot := Classical.choice (exists_path_of_component (targetKan ((Args(op)).sort slot)) (congrFun equal slot))
  let tuple : (Args(op)).Env (pathDiagram B.carrier) := fun slot => (point slot).line
  have low : tuple.map (endpointDiagram B.carrier false) = fun slot => B.rows.input first slot :=
    funext fun slot => (point slot).lower
  have high : tuple.map (endpointDiagram B.carrier true) = fun slot => B.rows.input next slot :=
    funext fun slot => (point slot).upper
  have ends : ∀ side guard, (Test(op,guard)).Holds B.rows (tuple.map (endpointDiagram B.carrier side)) := by
    intro side guard
    cases side
    · exact low.symm ▸ B.full.1.reverse first guard
    · exact high.symm ▸ B.full.1.reverse next guard
  obtain ⟨path,exactTuple⟩ := checked.full.1.eligible tuple (guardCompatibility op tuple ends)
  exact ⟨path, fun slot => ((checked.atEnd false).input path slot).trans
    ((congrArg (((endpointDiagram B.carrier false).component ((Args(op)).sort slot))).apply (exactTuple slot)).trans
      (point slot).lower),
    fun slot => ((checked.atEnd true).input path slot).trans
      ((congrArg (((endpointDiagram B.carrier true).component ((Args(op)).sort slot))).apply (exactTuple slot)).trans
        (point slot).upper)⟩

/-- Actual right row coverage always implies surjectivity of the
original map on admitted input components. Each covering row already
contains its full input paths. -/
theorem admitted_surjective_of_mappingPath_right_coverage (arrow : (ModelCat).Hom A B)
    (coverage : CoversRows covers (checked.value covers arrow)) :
    ∀ op, Function.Surjective (admittedMap covers arrow op) := by
  intro op cls
  obtain ⟨wanted,reads⟩ := cls.property
  obtain ⟨paired,agrees⟩ := coverage wanted
  refine ⟨⟨rowTuple covers A paired.left, paired.left, rfl⟩,Subtype.ext (funext fun slot => ?_)⟩
  have fromRow : component ((arrow.carrier.component ((Args(op)).sort slot)).apply (A.rows.input paired.left slot)) =
      component (B.rows.input wanted slot) :=
    component_eq_iff.mpr ⟨.forward ⟨checked.rows.input paired.right slot, (paired.agrees slot).symm,
      ((checked.atEnd true).input paired.right slot).symm.trans (agrees slot)⟩⟩
  exact fromRow.trans (congrFun reads slot)

/-- With the existence of admitted paths, component coverage is
exactly right row coverage on the actual paired mapping-path model. -/
theorem mappingPath_right_coverage_iff_admitted_surjective (arrow : (ModelCat).Hom A B)
    (connected : AdmittedPathConnected covers checked) :
    CoversRows covers (checked.value covers arrow) ↔
      ∀ op, Function.Surjective (admittedMap covers arrow op) := by
  refine ⟨admitted_surjective_of_mappingPath_right_coverage covers checked arrow, ?_⟩
  intro surjective op wanted
  let target : admittedComponents covers B op := ⟨rowTuple covers B wanted,wanted,rfl⟩
  obtain ⟨input,agrees⟩ := surjective op target
  obtain ⟨original,reads⟩ := input.property
  have equal : rowTuple covers B (arrow.rows.row original) = rowTuple covers B wanted := by
    funext slot
    exact (congrArg component (arrow.rows.input original slot)).trans
      ((congrArg (componentMap (arrow.carrier.component ((Args(op)).sort slot))) (congrFun reads slot)).trans
        (congrFun (congrArg Subtype.val agrees) slot))
  obtain ⟨path,low,high⟩ := connected (arrow.rows.row original) wanted equal
  let paired : (checked.mappingPath covers arrow).rows.Row op :=
    ⟨original,path,fun slot => (arrow.rows.input original slot).symm.trans
      ((low slot).symm.trans ((checked.atEnd false).input path slot))⟩
  exact ⟨paired,high⟩

variable (guardCompatibility : CheckedEndpointGuards covers checked)
  (targetKan : ∀ sort, CarrierKan (B.carrier.carrier sort))

include guardCompatibility targetKan in
/-- An adjoining row may be missing literally in the source. The
source row and its admitted path supply the actual right coverage. -/
theorem mappingPath_right_covers_admitted (arrow : (ModelCat).Hom A B)
    (surjective : ∀ op, Function.Surjective (admittedMap covers arrow op)) :
    CoversRows covers (checked.value covers arrow) :=
  (mappingPath_right_coverage_iff_admitted_surjective covers checked arrow
    (admittedPathConnected_of_guards covers checked guardCompatibility targetKan)).mpr surjective

variable (sortEq)

include targetKan in
/-- Existence of admitted paths for equal component tuples is enough
to classify the maps inverted by the actual guarded localization. -/
theorem localized_inverse_iff_saturated_of_admitted_paths (arrow : (ModelCat).Hom A B)
    (connected : AdmittedPathConnected covers checked)
    (sourceKan : ∀ sort, CarrierKan (A.carrier.carrier sort))
    (charts : ∀ sort, RootedChart J sort)
    (matchingKan : ∀ sort (node : (charts sort).shape.Node),
      Kan Cofibrations.original (matchingCone (charts sort).shape B.carrier node)) :
    Nonempty (Inverse ((localize covers sortEq).map arrow)) ↔ Saturated covers sortEq arrow := by
  constructor
  · rintro ⟨inverse⟩
    exact Saturated.ofLocalizedInverse covers sortEq arrow inverse
  · intro saturated
    obtain ⟨weak,rows⟩ := (saturated_iff_weak_and_surjective covers sortEq arrow).mp saturated
    let fibre := fun sort =>
      ((Classical.choice (weak sort)).compress (sourceKan sort) (targetKan sort)).extension (sourceKan sort) (targetKan sort)
    have right : Denominator covers (checked.value covers arrow) :=
      ⟨⟨strictRightUniform covers checked arrow fibre⟩,
        (mappingPath_right_coverage_iff_admitted_surjective covers checked arrow connected).mpr rows⟩
    exact ⟨inverseInOfRightDenominator covers checked arrow (localize covers sortEq)
      (fun arrow yes => GuardedCarrierReflection.Localization.inverts (Denominator covers) arrow yes) charts matchingKan right⟩

include guardCompatibility targetKan in
/-- Universal endpoint guard testing is a sufficient criterion on
checked higher path models. -/
theorem localized_inverse_iff_saturated_of_guards (arrow : (ModelCat).Hom A B)
    (sourceKan : ∀ sort, CarrierKan (A.carrier.carrier sort))
    (charts : ∀ sort, BrownWellFoundedMatching.RootedChart J sort)
    (matchingKan : ∀ sort (node : (charts sort).shape.Node),
      Kan Cofibrations.original (BrownWellFoundedMatching.matchingCone (charts sort).shape B.carrier node)) :
    Nonempty (Inverse ((localize covers sortEq).map arrow)) ↔ Saturated covers sortEq arrow :=
  localized_inverse_iff_saturated_of_admitted_paths covers sortEq checked targetKan arrow
    (admittedPathConnected_of_guards covers checked guardCompatibility targetKan) sourceKan charts matchingKan

end CheckedPaths

end AdmittedRows

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedSaturatedEquivalences
