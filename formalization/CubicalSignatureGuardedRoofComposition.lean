import CubicalSignatureGuardedRowCoverage
import CubicalSignatureAdaptiveBackwardNormalization

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedRoofComposition

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open DeclarativeRaw.Named (Names)
open RoofLocalization (Model Strict Functor)
open BrownDenominators (UniformLeg UniformRoof)
open ComponentRoofNerves (CoversRows ComponentChart coversRows_comp readRoof read_exact read_unique strict_eq_of_carrier)
open ReflectedEndpointRoofs (mixedPullback projectLeft projectRight mixedLift mixed_square mixed_lift_unique)
open RoofFillerIndependence (BareRoof)
open RoofNerves

universe m u v w z

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} {header : Table.Checked sorts table}
  {body : Body (J := J) table} {I : Type m} {parts : I → Prefix (C := C) header body}
  (covers : Cover header body parts)

set_option hygiene false in
local notation "Models" => Model covers sortEq
set_option hygiene false in
local notation "ModelCat" => RoofLocalization.strictCategory covers sortEq
set_option hygiene false in
local notation "Faces" => Cofibrations.original
set_option hygiene false in
local infixl:70 " ≫ₘ " => (ModelCat).thenDo

section Denominators

variable {A B D : Models}

/-- Uniform denominators used for guarded roof comparison must cover
    every admitted input tuple of the destination. -/
structure Denominator (map : (ModelCat).Hom A B) : Prop where
  uniform : Nonempty (UniformLeg map.carrier Faces)
  rows : CoversRows covers map

namespace Denominator

theorem identity (model : Models) : Denominator covers ((ModelCat).id model) :=
  ⟨⟨UniformLeg.identity model.carrier Faces⟩,fun row => ⟨row,fun _ => rfl⟩⟩

theorem compose {p : (ModelCat).Hom A B} {q : (ModelCat).Hom B D}
    (first : Denominator covers p) (next : Denominator covers q) :
    Denominator covers (p ≫ₘ q) := by
  obtain ⟨initial⟩ := first.uniform
  obtain ⟨last⟩ := next.uniform
  exact ⟨⟨UniformLeg.compose _ initial last⟩, coversRows_comp covers first.rows next.rows⟩

theorem rows_of_split {p : (ModelCat).Hom A B} (sectionMap : (ModelCat).Hom B A)
    (split : sectionMap ≫ₘ p = (ModelCat).id B) : CoversRows covers p := by
  intro op row
  exact ⟨sectionMap.rows.row row,fun slot =>
    congrArg (fun map : (ModelCat).Hom B B => B.rows.input (map.rows.row row) slot) split⟩

theorem rows_right_factor {p : (ModelCat).Hom A B} {q : (ModelCat).Hom B D}
    (all : CoversRows covers (p ≫ₘ q)) : CoversRows covers q := by
  intro op row
  obtain ⟨original,matching⟩ := all row
  exact ⟨p.rows.row original,matching⟩

theorem rows_left_factor {p : (ModelCat).Hom A B} {q : (ModelCat).Hom B D}
    (injective : ∀ sort n {x y : (B.carrier.carrier sort).At n},
      (q.carrier.component sort).apply x = (q.carrier.component sort).apply y → x = y)
    (all : CoversRows covers (p ≫ₘ q)) : CoversRows covers p := by
  intro op row
  obtain ⟨original,matching⟩ := all (q.rows.row row)
  refine ⟨original,fun slot => injective _ _ ?_⟩
  exact (q.rows.input (p.rows.row original) slot).symm.trans
    ((matching slot).trans (q.rows.input row slot))

/-- A uniform certificate descends to the right factor when the
    first factor has natural sections on its cube maps. The sections
    need not choose rows or commute with structural projections. -/
theorem right_factor {p : (ModelCat).Hom A B} {q : (ModelCat).Hom B D}
    (sectionMap : GuardedRowCoverage.InputSections covers p)
    (combined : Denominator covers (p ≫ₘ q)) : Denominator covers q := by
  obtain ⟨uniform⟩ := combined.uniform
  refine ⟨⟨fun sort => ?_⟩,fun row => rows_right_factor covers combined.rows row⟩
  let retract : BrownDenominators.UniformFillers.ArrowRetract
      (q.carrier.component sort) ((p ≫ₘ q).carrier.component sort) := {
    intoDomain := sectionMap.component sort
    backDomain := p.carrier.component sort
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare cube := congrArg (q.carrier.component sort).apply (sectionMap.split sort cube)
    backSquare _ := rfl
    domainCancel := sectionMap.split sort
    baseCancel _ := rfl }
  exact BrownDenominators.UniformFillers.retract retract (uniform sort)

/-- Strict isomorphisms are denominators for the guarded model
localization. Their inverse gives the required natural section. -/
theorem ofInverse {arrow : (ModelCat).Hom A B} (inverse : RoofLocalization.Inverse arrow) :
    Denominator covers arrow := by
  have sections : GuardedRowCoverage.InputSections covers inverse.inv := {
    component := arrow.carrier.component
    split := fun sort {_} value => congrArg (fun (map : (ModelCat).Hom A A) => (map.carrier.component sort).apply value)
      inverse.forward_inv }
  apply right_factor covers sections
  rw [inverse.inv_forward]
  exact identity covers B

/-- These are the actual paired rows of the full-model pullback.
    Every original row of the base has a pair projecting to that
    very row, even when the common model has duplicate witnesses. -/
theorem pullback_left_literal_rows (f : (ModelCat).Hom A D) (g : (ModelCat).Hom B D)
    (coverage : CoversRows covers g) {op : header.signature.Operation} (row : A.rows.Row op) :
    ∃ paired : (mixedPullback covers f g).rows.Row op, (projectLeft covers f g).rows.row paired = row := by
  obtain ⟨other,matching⟩ := coverage (f.rows.row row)
  exact ⟨⟨row,other,fun slot =>
    (f.rows.input row slot).symm.trans ((matching slot).symm.trans (g.rows.input other slot))⟩,rfl⟩

theorem pullback (f : (ModelCat).Hom A D) {g : (ModelCat).Hom B D} (witness : Denominator covers g) :
    Denominator covers (projectLeft covers f g) := by
  obtain ⟨fills⟩ := witness.uniform
  refine ⟨⟨UniformLeg.pullback g.carrier fills f.carrier⟩,?_⟩
  intro op row
  obtain ⟨lifted,exactly⟩ := pullback_left_literal_rows covers f g witness.rows row
  exact ⟨lifted,fun slot => congrArg (fun a => A.rows.input a slot) exactly⟩

/-- Exact commutation of the strict row maps cannot be imposed on
    every paired pullback. Disjoint witnesses above an admitted
    tuple forbid any exact cone with a row-covering left leg. -/
theorem no_exact_covered_cone (f : (ModelCat).Hom A D) (g : (ModelCat).Hom B D)
    {op : header.signature.Operation} (row : A.rows.Row op)
    (disjoint : ∀ (first : A.rows.Row op),
      (∀ slot, A.rows.input first slot = A.rows.input row slot) →
      ∀ next : B.rows.Row op, f.rows.row first ≠ g.rows.row next) :
    ¬ ∃ (apex : Models) (left : (ModelCat).Hom apex A) (right : (ModelCat).Hom apex B),
      left ≫ₘ f = right ≫ₘ g ∧ CoversRows covers left := by
  rintro ⟨apex,left,right,square,coverLeft⟩
  obtain ⟨previous,valid⟩ := coverLeft row
  exact disjoint (left.rows.row previous) valid (right.rows.row previous)
    (congrArg (fun map : (ModelCat).Hom apex D => map.rows.row previous) square)

end Denominator

/-- The denominator subcategory retains the original strict models
    and strict row maps. Certification is a proposition on its arrows. -/
def denominatorCategory (sortEq : DecidableEq J.Obj) : SortCategory.{m+1,m} where
  Obj := Models
  Hom a b := {map : (ModelCat).Hom a b // Denominator covers map}
  id model := ⟨(ModelCat).id model,Denominator.identity covers model⟩
  thenDo first next := ⟨first.val ≫ₘ next.val,Denominator.compose covers first.property next.property⟩
  id_then _ := rfl
  then_id _ := rfl
  assoc _ _ _ := rfl

def includeDenominators : Functor (denominatorCategory covers sortEq) (ModelCat) where
  obj := id
  map := Subtype.val
  map_id _ := rfl
  map_comp _ _ := rfl

end Denominators

section Separation

open FullModelRowReflection (reflect representative representative_project separatedCategory)

set_option hygiene false in
local notation "Reflected" => reflect covers sortEq
set_option hygiene false in
local notation "RowImage(" original ")" => ((Reflected).obj original).val
set_option hygiene false in
local notation "Collapse(" original ")" => RoofLocalization.collapse covers original

variable {A B : Models} (arrow : (ModelCat).Hom A B)

theorem collapse_coverage (model : Models) : CoversRows covers (Collapse(model)) :=
  Denominator.rows_of_split covers (representative model) (representative_project model)

theorem collapse_denominator (model : Models) : Denominator covers (Collapse(model)) :=
  ⟨⟨UniformLeg.identity model.carrier Faces⟩,collapse_coverage covers model⟩

theorem component_denominator (chart : ComponentChart covers A) :
    Denominator covers chart.reflected.projection :=
  ⟨⟨chart.reflected.uniform covers⟩,chart.coverage⟩

theorem row_coverage_reflects :
    CoversRows covers arrow ↔ CoversRows covers ((Reflected).map arrow) := by
  have natural : arrow ≫ₘ Collapse(B) = Collapse(A) ≫ₘ (Reflected).map arrow :=
    (FullModelRowReflection.unit covers sortEq).natural arrow
  constructor
  · intro previous
    have combined : CoversRows covers (arrow ≫ₘ Collapse(B)) :=
      coversRows_comp covers previous (collapse_coverage covers B)
    have through : CoversRows covers (Collapse(A) ≫ₘ (Reflected).map arrow) := natural ▸ combined
    intro op row
    exact Denominator.rows_right_factor covers through row
  · intro reflected
    have combined : CoversRows covers (Collapse(A) ≫ₘ (Reflected).map arrow) :=
      coversRows_comp covers (collapse_coverage covers A) reflected
    have through : CoversRows covers (arrow ≫ₘ Collapse(B)) := natural.symm ▸ combined
    intro op row
    exact Denominator.rows_left_factor covers (fun _ _ {_ _} same => same) through row

theorem denominator_reflects :
    Denominator covers arrow ↔ Denominator covers ((Reflected).map arrow) :=
  ⟨fun given => ⟨given.uniform,(row_coverage_reflects covers arrow).mp given.rows⟩,
    fun given => ⟨given.uniform,(row_coverage_reflects covers arrow).mpr given.rows⟩⟩

set_option hygiene false in
local notation "Separated" => separatedCategory covers sortEq

variable {source target middle : (Separated).Obj}
  (change : (Separated).Hom source middle) (denominator : (Separated).Hom target middle)

private noncomputable abbrev ExactPullback := BackwardNormalization.pullback covers change denominator

theorem separated_pullback_denominator (witness : Denominator covers denominator) :
    Denominator covers (BackwardNormalization.projectionLeft covers change denominator) :=
  Denominator.pullback covers change witness

/-- After separating row witnesses this model is the categorical
    pullback, and its projection has the original uniform and
    guarded-row certificates. -/
theorem separated_pullback_exact (witness : Denominator covers denominator) :
    let left := BackwardNormalization.projectionLeft covers change denominator
    let right := BackwardNormalization.projectionRight covers change denominator
    Denominator covers left ∧ left ≫ₘ change = right ≫ₘ denominator ∧
      ∀ {apex : (Separated).Obj} (start : (Separated).Hom apex source) (finish : (Separated).Hom apex target),
        start ≫ₘ change = finish ≫ₘ denominator →
        ∃ chosen : (Separated).Hom apex (ExactPullback covers change denominator),
          chosen ≫ₘ left = start ∧ chosen ≫ₘ right = finish ∧
          ∀ (other : (Separated).Hom apex (ExactPullback covers change denominator)),
            other ≫ₘ left = start → other ≫ₘ right = finish → other = chosen := by
  refine ⟨separated_pullback_denominator covers change denominator witness,
    BackwardNormalization.pullback_square covers change denominator,?_⟩
  intro apex start finish square
  exact ⟨BackwardNormalization.lift covers change denominator start finish square,rfl,rfl,
    fun other first next => BackwardNormalization.lift_unique covers change denominator start finish square other first next⟩

end Separation

section Horizontal

set_option hygiene false in
local notation "Roofs(" a "," b ")" => ComponentRoofNerves.roofCategory covers a b

variable {X Y Z : Models}

/-- The original graph is a uniform row-covering roof. -/
def graphRoof (arrow : (ModelCat).Hom X Y) : (Roofs(X,Y)).Obj :=
  ⟨UniformRoof.graph covers arrow,(Denominator.identity covers X).rows⟩

/-- The actual paired-row composition stays inside the guarded roof
    category, preserving the existence of all constructor witnesses. -/
noncomputable def composeRoof (first : (Roofs(X,Y)).Obj) (next : (Roofs(Y,Z)).Obj) : (Roofs(X,Z)).Obj := by
  refine ⟨UniformRoof.compose covers first.val next.val,?_⟩
  change CoversRows covers (projectLeft covers first.val.val.right next.val.val.left ≫ₘ first.val.val.left)
  exact coversRows_comp covers
    (Denominator.pullback covers first.val.val.right ⟨next.val.property,next.property⟩).rows first.property

private noncomputable def native {X Y : Models} (roof : (Roofs(X,Y)).Obj) :
    WholeRoof (sortEq := sortEq) covers Faces X.rows Y.rows :=
  RoofFillerIndependence.decorateRoof covers Faces X Y roof.val.val (Classical.choice roof.val.val.certified)

private noncomputable def nativeMove {X Y : Models} {first next : (Roofs(X,Y)).Obj}
    (move : (Roofs(X,Y)).Hom first next) : WholeHom covers Faces X.rows Y.rows (native covers first) (native covers next) :=
  RoofFillerIndependence.rememberArrow covers Faces X Y (first := native covers first) (next := native covers next) move

variable {first first' first'' : (Roofs(X,Y)).Obj} {next next' next'' : (Roofs(Y,Z)).Obj}

/-- Horizontal composition of genuine strict row refinements. The
    original horizontal comparison of decorated roofs is used before
    forgetting the filler choice. -/
noncomputable def composeMove (left : (Roofs(X,Y)).Hom first first') (right : (Roofs(Y,Z)).Hom next next') :
    (Roofs(X,Z)).Hom (composeRoof covers first next) (composeRoof covers first' next') :=
  RoofFillerIndependence.forgetArrow covers Faces X Z
    (composeMoves covers Faces X.rows Y.rows Z.rows Y.full.1.functional
      (nativeMove covers left) (nativeMove covers right))

theorem composeMove_id (first : (Roofs(X,Y)).Obj) (next : (Roofs(Y,Z)).Obj) :
    composeMove covers ((Roofs(X,Y)).id first) ((Roofs(Y,Z)).id next) =
      (Roofs(X,Z)).id (composeRoof covers first next) :=
  congrArg (RoofFillerIndependence.forgetArrow covers Faces X Z)
    (composeMoves_id covers Faces X.rows Y.rows Z.rows Y.full.1.functional (native covers first) (native covers next))

theorem composeMove_comp (left : (Roofs(X,Y)).Hom first first') (alongLeft : (Roofs(X,Y)).Hom first' first'')
    (right : (Roofs(Y,Z)).Hom next next') (alongRight : (Roofs(Y,Z)).Hom next' next'') :
    composeMove covers ((Roofs(X,Y)).thenDo left alongLeft) ((Roofs(Y,Z)).thenDo right alongRight) =
      (Roofs(X,Z)).thenDo (composeMove covers left right) (composeMove covers alongLeft alongRight) :=
  congrArg (RoofFillerIndependence.forgetArrow covers Faces X Z)
    (composeMoves_comp covers Faces X.rows Y.rows Z.rows Y.full.1.functional
      (nativeMove covers left) (nativeMove covers alongLeft) (nativeMove covers right) (nativeMove covers alongRight))

/-- Degreewise composition retains each pair of actual rows and is
    natural in the finite ordinal indexing the simplex. -/
noncomputable def composeSimplex {d : Nat} (first : Nerve.Simplex (Roofs(X,Y)) d)
    (next : Nerve.Simplex (Roofs(Y,Z)) d) : Nerve.Simplex (Roofs(X,Z)) d where
  obj vertex := composeRoof covers (first.obj vertex) (next.obj vertex)
  map arrow := composeMove covers (first.map arrow) (next.map arrow)
  map_id vertex := by
    simp only [first.map_id, next.map_id, composeMove_id]
  map_comp before after := by
    change composeMove covers (first.map ((Nerve.ordinal d).thenDo before after))
      (next.map ((Nerve.ordinal d).thenDo before after)) = _
    rw [first.map_comp, next.map_comp]
    exact composeMove_comp covers (first.map before) (first.map after) (next.map before) (next.map after)

theorem composeSimplex_natural {d e : Nat} (first : Nerve.Simplex (Roofs(X,Y)) d)
    (next : Nerve.Simplex (Roofs(Y,Z)) d) (shape : Nerve.OrdinalMap e d) :
    composeSimplex covers (Nerve.restrict first shape) (Nerve.restrict next shape) =
      Nerve.restrict (composeSimplex covers first next) shape := rfl

variable (src : ComponentChart covers X) (mid : ComponentChart covers Y) (tgt : ComponentChart covers Z)

theorem read_graph (arrow : (ModelCat).Hom X Y) :
    readRoof covers X Y src mid (graphRoof covers arrow) = ComponentRoofNerves.reflectArrow covers src mid arrow := by
  symm
  apply read_unique covers X Y src mid
  exact ComponentRoofNerves.reflect_exact covers src mid arrow

/-- Reading a pair of covered roofs gives the composite of their
    actual strict maps on the component models. Common-row separation
    is not needed before applying the right component projection. -/
theorem read_compose (first : (Roofs(X,Y)).Obj) (next : (Roofs(Y,Z)).Obj) :
    readRoof covers X Z src tgt (composeRoof covers first next) =
      readRoof covers X Y src mid first ≫ₘ readRoof covers Y Z mid tgt next := by
  symm
  apply read_unique covers X Z src tgt
  let L := projectLeft covers first.val.val.right next.val.val.left
  let R := projectRight covers first.val.val.right next.val.val.left
  let result := readRoof covers Y Z mid tgt next
  let midRead := mid.reflected.projection ≫ₘ result
  have carrierSquare := DiagramPullback.commutes first.val.val.right.carrier next.val.val.left.carrier
  have square : (L ≫ₘ first.val.val.right) ≫ₘ midRead = (R ≫ₘ next.val.val.left) ≫ₘ midRead :=
    strict_eq_of_carrier covers tgt.separation (congrArg (fun car => composeMap car midRead.carrier) carrierSquare)
  have initial := congrArg (fun q => (L ≫ₘ q) ≫ₘ result) (read_exact covers X Y src mid first)
  have final := congrArg ((ModelCat).thenDo R) (read_exact covers Y Z mid tgt next)
  exact initial.trans (square.trans final)

set_option hygiene false in
local notation "Components(" a "," b "," fc "," tc ")" => ComponentRoofNerves.componentHom covers a b fc tc

/-- Composition on the discrete strict component-hom simplices. -/
def composeComponentSimplex {d : Nat}
    (first : Nerve.Simplex (Components(X,Y,src,mid)) d)
    (next : Nerve.Simplex (Components(Y,Z,mid,tgt)) d) :
    Nerve.Simplex (Components(X,Z,src,tgt)) d where
  obj vertex := first.obj vertex ≫ₘ next.obj vertex
  map arrow := ⟨(congrArg (fun f => f ≫ₘ next.obj _) (first.map arrow).down).trans
    (congrArg ((ModelCat).thenDo (first.obj _)) (next.map arrow).down)⟩
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- Reading the horizontal composite commutes with every simplex map
    because its strict component arrows have the computed endpoints. -/
theorem read_composeSimplex {d : Nat} (first : Nerve.Simplex (Roofs(X,Y)) d)
    (next : Nerve.Simplex (Roofs(Y,Z)) d) :
    Nerve.map (ComponentRoofNerves.read covers X Z src tgt) (composeSimplex covers first next) =
      composeComponentSimplex covers src mid tgt
        (Nerve.map (ComponentRoofNerves.read covers X Y src mid) first)
        (Nerve.map (ComponentRoofNerves.read covers Y Z mid tgt) next) := by
  have sameObjects := funext fun vertex => read_compose covers src mid tgt (first.obj vertex) (next.obj vertex)
  let left := Nerve.map (ComponentRoofNerves.read covers X Z src tgt) (composeSimplex covers first next)
  let right := composeComponentSimplex covers src mid tgt
    (Nerve.map (ComponentRoofNerves.read covers X Y src mid) first)
    (Nerve.map (ComponentRoofNerves.read covers Y Z mid tgt) next)
  change left = right
  have agree {f g : Nerve.Simplex (Components(X,Z,src,tgt)) d} (equal : f.obj = g.obj) : f = g := by
    cases f
    cases g
    cases equal
    exact Functor.ext rfl (heq_of_eq (by funext a b arrow; exact Subsingleton.elim _ _))
  exact agree sameObjects

end Horizontal

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedRoofComposition
