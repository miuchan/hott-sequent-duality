import CubicalSignatureComponentRoofFactorization
import CubicalSignatureAdaptiveRoofRowImage

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.ComponentRoofNerves

open BoundSides (CubeSub)
open Signature LedgerIteration ConstructorCharts ScheduledTarget
open DeclarativeRaw.Named (Names)
open RoofLocalization (Model Strict Functor Transformation)
open RoofFillerIndependence (BareRoof)
open BrownDenominators (UniformLeg UniformRoof)
open ComponentRoofFactorization (ComponentProjection)
open CoherentTableSeedComparison (discrete space)
open CubicalMaps (Iso)
open RoofNerves
open ReflectedEndpointRoofs (mixedPullback projectLeft projectRight mixedLift mixed_lift_unique)

universe m

section Carriers

variable {A B D : Presheaf.{m}}

private theorem discrete_endpoints {labels : Type m} (asTable : Iso D (space (discrete labels)))
    (line : D.At (d+1)) :
    D.restrict line (CubeSub.close false) = D.restrict line (CubeSub.close true) := by
  let first := D.restrict line (CubeSub.close false)
  let next := D.restrict line (CubeSub.close true)
  have same : asTable.forward.apply first = asTable.forward.apply next :=
    (asTable.forward.natural line (CubeSub.close false)).symm.trans
      ((Prod.ext rfl (funext fun _ => Subsingleton.elim (α := PUnit.{m+1}) _ _)).trans
        (asTable.forward.natural line (CubeSub.close true)))
  exact (asTable.backward_forward first).symm.trans
    ((congrArg asTable.backward.apply same).trans (asTable.backward_forward next))

private theorem same_on_fibre (p : Map A B) (q : Map A D)
    (fill : BrownDenominators.UniformFillers (over := p) Cofibrations.original)
    {comp : Type m} (asTable : Iso D (space (discrete comp))) (value : A.At d) :
    q.apply (fill.contractedFibres.centre.apply (p.apply value)) = q.apply value :=
  ((q.natural (fill.contractedFibres.line value) (CubeSub.close false)).trans
    (congrArg q.apply (fill.contractedFibres.lower value))).symm.trans
    ((discrete_endpoints asTable (q.apply (fill.contractedFibres.line value))).trans
      ((q.natural (fill.contractedFibres.line value) (CubeSub.close true)).trans
        (congrArg q.apply (fill.contractedFibres.upper value))))

end Carriers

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

variable {A B D : Models}

/-- Cover all admitted input tuples. The intermediate model may have
    multiple witnesses at one tuple: the definition only asks to
    cover the tuple, and functionality then covers its output. -/
def CoversRows (map : (ModelCat).Hom A B) : Prop :=
  ∀ {op} (row : B.rows.Row op), ∃ previous : A.rows.Row op,
    ∀ slot, B.rows.input (map.rows.row previous) slot = B.rows.input row slot

theorem coversRows_of_noGuards
    (guardFree : ∀ op, ((stage (sortEq := sortEq) covers).written.domains.templates C).Index op → False)
    (arrow : (ModelCat).Hom A B) (uniform : UniformLeg arrow.carrier Faces) :
    CoversRows covers arrow := by
  intro op row
  let inputs : ((header.signature.head op).inputs.scope).Env A.carrier :=
    fun slot => (uniform _).contractedFibres.centre.apply (B.rows.input row slot)
  obtain ⟨found, exactInputs⟩ := A.full.1.eligible inputs (fun check => (guardFree op check).elim)
  exact ⟨found,fun slot => (arrow.rows.input found slot).trans
    ((congrArg (arrow.carrier.component _).apply (exactInputs slot)).trans
      ((uniform _).contractedFibres.sectionAt (B.rows.input row slot)))⟩

/-- Strict maps into input-separated rows are determined by their
    actual cubical carrier components. -/
theorem strict_eq_of_carrier (separated : RowSeparated D.rows)
    {first next : (ModelCat).Hom B D} (same : first.carrier = next.carrier) : first = next := by
  apply Strict.ext covers same
  intro op row
  apply separated
  intro slot
  have point := congrArg (fun map : DiagramMap B.carrier D.carrier => (map.component _).apply (B.rows.input row slot)) same
  exact (first.rows.input row slot).trans (point.trans (next.rows.input row slot).symm)

section Descend

variable (p : (ModelCat).Hom A B) (q : (ModelCat).Hom A D)
  (denominator : UniformLeg p.carrier Faces)
  {componentNames : J.Obj → Type m}
  (discreteTarget : ∀ sort, Iso (D.carrier.carrier sort) (space (discrete (componentNames sort))))

private def descendedCarrier : DiagramMap B.carrier D.carrier where
  component sort := (denominator sort).contractedFibres.centre.thenMap (q.carrier.component sort)
  commutes {a b d} move point := by
    let lift := (denominator a).contractedFibres.centre.apply point
    let transferred := (A.carrier.arrow move).apply lift
    change (D.carrier.arrow move).apply ((q.carrier.component a).apply lift) =
      (q.carrier.component b).apply ((denominator b).contractedFibres.centre.apply ((B.carrier.arrow move).apply point))
    have atTarget : (p.carrier.component b).apply transferred = (B.carrier.arrow move).apply point :=
      (p.carrier.commutes move lift).symm.trans
        (congrArg (B.carrier.arrow move).apply ((denominator a).contractedFibres.sectionAt point))
    rw [q.carrier.commutes move lift, ← atTarget]
    exact (same_on_fibre (p.carrier.component b) (q.carrier.component b) (denominator b) (discreteTarget b) transferred).symm

private theorem readsCarrier :
    composeMap p.carrier (descendedCarrier covers p q denominator discreteTarget) = q.carrier :=
  DiagramMap.ext_components fun sort _ value =>
    same_on_fibre (p.carrier.component sort) (q.carrier.component sort) (denominator sort) (discreteTarget sort) value

private theorem compare_input (coverage : CoversRows covers p) {op : header.signature.Operation}
    (row : B.rows.Row op) (slot : (header.signature.head op).inputs.scope.Variable) :
    B.rows.input (p.rows.row (Classical.choose (coverage row))) slot = B.rows.input row slot :=
  Classical.choose_spec (coverage row) slot

/-- A map to a discrete component model descends through a uniform
    denominator that covers admitted input tuples. Cubical fibre
    contraction gives the carrier map and coverage supplies its
    original row map. -/
noncomputable def descend (coverage : CoversRows covers p) : (ModelCat).Hom B D where
  carrier := descendedCarrier covers p q denominator discreteTarget
  rows := {
    row row := q.rows.row (Classical.choose (coverage row))
    input row slot := by
      rw [q.rows.input]
      let c := descendedCarrier covers p q denominator discreteTarget
      have reads := congrArg (fun map : DiagramMap A.carrier D.carrier => (map.component _).apply
        (A.rows.input (Classical.choose (coverage row)) slot)) (readsCarrier covers p q denominator discreteTarget)
      exact reads.symm.trans (congrArg (c.component _).apply
        ((p.rows.input _ slot).symm.trans (compare_input covers p coverage row slot)))
    output row := by
      rw [q.rows.output]
      let c := descendedCarrier covers p q denominator discreteTarget
      have reads := congrArg (fun map : DiagramMap A.carrier D.carrier => (map.component _).apply
        (A.rows.output (Classical.choose (coverage row)))) (readsCarrier covers p q denominator discreteTarget)
      have same := B.full.1.functional (p.rows.row (Classical.choose (coverage row))) row
        (compare_input covers p coverage row)
      exact reads.symm.trans (congrArg (c.component _).apply ((p.rows.output _).symm.trans same)) }

theorem reads (coverage : CoversRows covers p) (separated : RowSeparated D.rows) :
    p ≫ₘ descend covers p q denominator discreteTarget coverage = q :=
  strict_eq_of_carrier covers separated (readsCarrier covers p q denominator discreteTarget)

end Descend

theorem cancel_uniform {p : (ModelCat).Hom A B} {first next : (ModelCat).Hom B D}
    (fill : UniformLeg p.carrier Faces) (separated : RowSeparated D.rows)
    (same : p ≫ₘ first = p ≫ₘ next) : first = next := by
  apply strict_eq_of_carrier covers separated
  apply DiagramMap.ext_components
  intro sort d point
  let back := (fill sort).contractedFibres.centre.apply point
  have over := (fill sort).contractedFibres.sectionAt point
  have before := congrArg (fun map : (ModelCat).Hom A D => (map.carrier.component sort).apply back) same
  exact (congrArg (first.carrier.component sort).apply over).symm.trans
    (before.trans (congrArg (next.carrier.component sort).apply over))

section Comparison

/-- All of the chart data concern the actual checked signature.
    The component projection must cover admitted input tuples, and
    the discrete model must have at most one row at any given tuple. -/
structure ComponentChart (model : Models) where
  reflected : ComponentProjection covers model
  coverage : CoversRows covers reflected.projection
  separation : RowSeparated reflected.quotient.rows

variable (source target : Models)

private abbrev Uniform := BrownDenominators.uniformRoofCategory covers source target

/-- The uniform roofs whose left legs also cover admitted
    constructor input tuples. -/
def roofCategory : SortCategory.{m+1,m} where
  Obj := {roof : (Uniform covers source target).Obj // CoversRows covers roof.val.left}
  Hom first next := (Uniform covers source target).Hom first.val next.val
  id roof := (Uniform covers source target).id roof.val
  thenDo := (Uniform covers source target).thenDo
  id_then := (Uniform covers source target).id_then
  then_id := (Uniform covers source target).then_id
  assoc := (Uniform covers source target).assoc

set_option hygiene false in
local notation "Roofs" => roofCategory covers source target

variable (src : ComponentChart covers source) (tgt : ComponentChart covers target)

set_option hygiene false in
local notation "Src" => src.reflected.projection
set_option hygiene false in
local notation "Tgt" => tgt.reflected.projection
set_option hygiene false in
local notation "StrictMaps" => (ModelCat).Hom src.reflected.quotient tgt.reflected.quotient

private noncomputable def liftsOf (roof : (Roofs).Obj) : UniformLeg roof.val.val.left.carrier Faces :=
  Classical.choice roof.val.property

/-- Read the actual map between component models of the endpoints by
    descending first along the left leg, then along the source projection. -/
noncomputable def readRoof (roof : (Roofs).Obj) : StrictMaps :=
  descend covers Src
    (descend covers roof.val.val.left (roof.val.val.right ≫ₘ Tgt) (liftsOf covers source target roof)
      tgt.reflected.discreteCoordinates roof.property)
    (src.reflected.uniform covers) tgt.reflected.discreteCoordinates src.coverage

theorem read_exact (roof : (Roofs).Obj) :
    roof.val.val.left ≫ₘ (Src ≫ₘ readRoof covers source target src tgt roof) =
      roof.val.val.right ≫ₘ Tgt := by
  let first := descend covers roof.val.val.left (roof.val.val.right ≫ₘ Tgt) (liftsOf covers source target roof)
    tgt.reflected.discreteCoordinates roof.property
  have second : Src ≫ₘ readRoof covers source target src tgt roof = first :=
    reads covers Src first (src.reflected.uniform covers) tgt.reflected.discreteCoordinates src.coverage tgt.separation
  rw [second]
  exact reads covers roof.val.val.left (roof.val.val.right ≫ₘ Tgt) (liftsOf covers source target roof)
    tgt.reflected.discreteCoordinates roof.property tgt.separation

theorem read_unique (roof : (Roofs).Obj) (candidate : StrictMaps)
    (reads : roof.val.val.left ≫ₘ (Src ≫ₘ candidate) = roof.val.val.right ≫ₘ Tgt) :
    candidate = readRoof covers source target src tgt roof :=
  cancel_uniform covers (src.reflected.uniform covers) tgt.separation
    (cancel_uniform covers (liftsOf covers source target roof) tgt.separation
      (reads.trans (read_exact covers source target src tgt roof).symm))

private theorem reads_next {first next : (Roofs).Obj} (move : (Roofs).Hom first next) :
    first.val.val.left ≫ₘ (Src ≫ₘ readRoof covers source target src tgt next) =
      first.val.val.right ≫ₘ Tgt := by
  have left := congrArg (fun leg => leg ≫ₘ (Src ≫ₘ readRoof covers source target src tgt next)) move.left.symm
  have right := congrArg (fun leg => leg ≫ₘ Tgt) move.right
  exact left.trans ((congrArg ((ModelCat).thenDo move.value)
    (read_exact covers source target src tgt next)).trans right)

theorem read_refinement {first next : (Roofs).Obj} (move : (Roofs).Hom first next) :
    readRoof covers source target src tgt first = readRoof covers source target src tgt next :=
  (read_unique covers source target src tgt first _ (reads_next covers source target src tgt move)).symm

section Canonical

variable (componentMap : StrictMaps)

set_option hygiene false in
local notation "Through" => Src ≫ₘ componentMap

private noncomputable def apex : Models := mixedPullback covers (Through) Tgt

private noncomputable def leftLeg : (ModelCat).Hom (apex covers source target src tgt componentMap) source :=
  projectLeft covers (Through) Tgt

private noncomputable def rightLeg : (ModelCat).Hom (apex covers source target src tgt componentMap) target :=
  projectRight covers (Through) Tgt

private noncomputable def leftFill : UniformLeg (leftLeg covers source target src tgt componentMap).carrier Faces :=
  BrownDenominators.UniformLeg.pullback (Tgt).carrier (tgt.reflected.uniform covers) (Through).carrier

private theorem left_covers :
    CoversRows covers (leftLeg covers source target src tgt componentMap) := by
  intro op row
  obtain ⟨other,coverOther⟩ := tgt.coverage ((Through).rows.row row)
  let paired : (apex covers source target src tgt componentMap).rows.Row op :=
    ⟨row,other,fun slot => ((Through).rows.input row slot).symm.trans ((coverOther slot).symm.trans ((Tgt).rows.input other slot))⟩
  exact ⟨paired,fun _ => rfl⟩

/-- The canonical roof is the actual paired-row pullback over the
    discrete target. Its left leg is uniformly filled and covers
    every original admitted tuple. -/
noncomputable def realizeRoof : (Roofs).Obj :=
  let uniform := leftFill covers source target src tgt componentMap
  ⟨⟨⟨apex covers source target src tgt componentMap,leftLeg covers source target src tgt componentMap,
      rightLeg covers source target src tgt componentMap,⟨fun sort => (uniform sort).lifts⟩⟩,⟨uniform⟩⟩,
    left_covers covers source target src tgt componentMap⟩

theorem read_realize :
    readRoof covers source target src tgt (realizeRoof covers source target src tgt componentMap) = componentMap := by
  symm
  apply read_unique covers source target src tgt
  exact ReflectedEndpointRoofs.mixed_square covers (Through) Tgt tgt.separation

variable (roof : (Roofs).Obj)
  (exactRead : roof.val.val.left ≫ₘ (Through) = roof.val.val.right ≫ₘ Tgt)

/-- The comparison into the canonical roof uses literally the two
    projections of the original roof. -/
noncomputable def toCanonical : (Roofs).Hom roof (realizeRoof covers source target src tgt componentMap) :=
  ⟨mixedLift covers (Through) Tgt roof.val.val.left roof.val.val.right exactRead,rfl,rfl⟩

include exactRead in
theorem toCanonical_unique (other : (Roofs).Hom roof (realizeRoof covers source target src tgt componentMap)) :
    other = toCanonical covers source target src tgt componentMap roof exactRead :=
  BareRoof.Arrow.ext covers Faces
    (mixed_lift_unique covers (Through) Tgt roof.val.val.left roof.val.val.right
      exactRead other.value other.left other.right)

end Canonical

/-- The discrete category of strict maps, with the complete original
    row maps on the discrete models retained. -/
abbrev componentHom : SortCategory.{m,0} where
  Obj := StrictMaps
  Hom a b := PLift (a = b)
  id _ := ⟨rfl⟩
  thenDo first next := ⟨first.down.trans next.down⟩
  id_then _ := Subsingleton.elim _ _
  then_id _ := Subsingleton.elim _ _
  assoc _ _ _ := Subsingleton.elim _ _

set_option hygiene false in
local notation "Maps" => componentHom covers source target src tgt

noncomputable def read : Functor (Roofs) (Maps) where
  obj := readRoof covers source target src tgt
  map move := ⟨read_refinement covers source target src tgt move⟩
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private noncomputable def realizeMove {first next : (Maps).Obj} (same : first = next) :
    (Roofs).Hom (realizeRoof covers source target src tgt first) (realizeRoof covers source target src tgt next) := by
  cases same
  exact (Roofs).id _

noncomputable def realize : Functor (Maps) (Roofs) where
  obj := realizeRoof covers source target src tgt
  map move := realizeMove covers source target src tgt move.down
  map_id _ := rfl
  map_comp first next := by
    obtain ⟨same⟩ := first
    obtain ⟨later⟩ := next
    cases same
    cases later
    rfl

set_option hygiene false in
local notation "Read" => read covers source target src tgt
set_option hygiene false in
local notation "Realize" => realize covers source target src tgt

noncomputable def normalizes : Transformation (Nerve.identity (Roofs)) ((Read).comp (Realize)) where
  component roof := toCanonical covers source target src tgt ((Read).obj roof) roof
    (read_exact covers source target src tgt roof)
  natural {_ next} move :=
    (toCanonical_unique covers source target src tgt ((Read).obj next) _
      (reads_next covers source target src tgt move)
      ((Roofs).thenDo move (toCanonical covers source target src tgt ((Read).obj next) next
        (read_exact covers source target src tgt next)))).trans
      (toCanonical_unique covers source target src tgt ((Read).obj next) _ _
        ((Roofs).thenDo (toCanonical covers source target src tgt _ _ (read_exact covers source target src tgt _))
          ((Realize).map ((Read).map move)))).symm

noncomputable def recovered : Transformation ((Realize).comp (Read)) (Nerve.identity (Maps)) where
  component componentMap := ⟨read_realize covers source target src tgt componentMap⟩
  natural _ := Subsingleton.elim _ _

/-- The comparison reaches every simplicial dimension. Each roof
    is canonically refined into the pullback representing its read map. -/
noncomputable def roofHomotopy :
    Nerve.SimplicialHomotopy (Nerve.identity (Roofs)) ((Read).comp (Realize)) :=
  Nerve.transformationHomotopy (normalizes covers source target src tgt)

noncomputable def componentHomotopy :
    Nerve.SimplicialHomotopy ((Realize).comp (Read)) (Nerve.identity (Maps)) :=
  Nerve.transformationHomotopy (recovered covers source target src tgt)

end Comparison

section FunctorialChart

variable {source target : Models}
  (src : ComponentChart covers source) (tgt : ComponentChart covers target)
  (arrow : (ModelCat).Hom source target)

/-- Reflect every actual strict arrow of the chart by descending the
    target projection through the source projection. -/
noncomputable def reflectArrow : (ModelCat).Hom src.reflected.quotient tgt.reflected.quotient :=
  descend covers src.reflected.projection (arrow ≫ₘ tgt.reflected.projection)
    (src.reflected.uniform covers) tgt.reflected.discreteCoordinates src.coverage

theorem reflect_exact :
    src.reflected.projection ≫ₘ reflectArrow covers src tgt arrow = arrow ≫ₘ tgt.reflected.projection :=
  reads covers src.reflected.projection (arrow ≫ₘ tgt.reflected.projection)
    (src.reflected.uniform covers) tgt.reflected.discreteCoordinates src.coverage tgt.separation

/-- Use a face-lifting structure on a composite and a section of the
    first leg to lift the second leg as an actual arrow retract. -/
private def rightUniform {A B D : Diagram.{m,m,m} J} (first : DiagramMap A B) (next : DiagramMap B D)
    (firstFill : UniformLeg first Faces) (combined : UniformLeg (composeMap first next) Faces) :
    UniformLeg next Faces :=
  fun sort =>
    let centre := (firstFill sort).contractedFibres
    let retract : BrownDenominators.UniformFillers.ArrowRetract
        (next.component sort) (composeMap first next |>.component sort) := {
      intoDomain := centre.centre
      backDomain := first.component sort
      intoBase := Map.identityMap _
      backBase := Map.identityMap _
      intoSquare point := congrArg (next.component sort).apply (centre.sectionAt point)
      backSquare _ := rfl
      domainCancel := centre.sectionAt
      baseCancel _ := rfl }
    BrownDenominators.UniformFillers.retract retract (combined sort)

noncomputable def reflect_uniform (certified : UniformLeg arrow.carrier Faces) :
    UniformLeg (reflectArrow covers src tgt arrow).carrier Faces := by
  let first := src.reflected.projection
  let last := reflectArrow covers src tgt arrow
  have combined : UniformLeg (arrow ≫ₘ tgt.reflected.projection).carrier Faces :=
    BrownDenominators.UniformLeg.compose _ certified (tgt.reflected.uniform covers)
  have snake : composeMap first.carrier last.carrier = (arrow ≫ₘ tgt.reflected.projection).carrier :=
    congrArg Strict.carrier (reflect_exact covers src tgt arrow)
  exact rightUniform first.carrier last.carrier (src.reflected.uniform covers) (snake.symm ▸ combined)

/-- Component bijectivity suffices for the reflected map to be
    uniformly filled, even if the original strict map fails Kan. -/
noncomputable def reflect_componentBijection_uniform
    (bijective : ∀ sort, RoofLocalization.Inverse
      (CoherentTableSeedComparison.componentFunctor.map
        (tgt.reflected.readArrow covers arrow src.reflected.coordinates sort))) :
    UniformLeg (reflectArrow covers src tgt arrow).carrier Faces := by
  let first := src.reflected.projection
  let last := reflectArrow covers src tgt arrow
  have combined : UniformLeg (arrow ≫ₘ tgt.reflected.projection).carrier Faces :=
    tgt.reflected.compositeUniform covers arrow src.reflected.coordinates bijective
  have snake : composeMap first.carrier last.carrier = (arrow ≫ₘ tgt.reflected.projection).carrier :=
    congrArg Strict.carrier (reflect_exact covers src tgt arrow)
  exact rightUniform first.carrier last.carrier (src.reflected.uniform covers) (snake.symm ▸ combined)

theorem coversRows_comp {A B D : Models} {p : (ModelCat).Hom A B} {q : (ModelCat).Hom B D}
    (first : CoversRows covers p) (next : CoversRows covers q) : CoversRows covers (p ≫ₘ q) := by
  intro op row
  obtain ⟨previous,atNext⟩ := next row
  obtain ⟨initial,atFirst⟩ := first previous
  refine ⟨initial,fun slot => ?_⟩
  change D.rows.input (q.rows.row (p.rows.row initial)) slot = D.rows.input row slot
  exact (q.rows.input _ _).trans
    ((congrArg (q.carrier.component _).apply (atFirst slot)).trans ((q.rows.input _ _).symm.trans (atNext slot)))

theorem reflect_covers (coverage : CoversRows covers arrow) :
    CoversRows covers (reflectArrow covers src tgt arrow) := by
  intro op row
  have composed : CoversRows covers (arrow ≫ₘ tgt.reflected.projection) := coversRows_comp covers coverage tgt.coverage
  rw [← reflect_exact covers src tgt arrow] at composed
  obtain ⟨initial,there⟩ := composed row
  exact ⟨src.reflected.projection.rows.row initial,there⟩

/-- On the discrete quotient, a uniformly filled map covering rows
    is a strict isomorphism, including its exact row map. -/
noncomputable def reflectedInverse
    (certified : UniformLeg (reflectArrow covers src tgt arrow).carrier Faces)
    (coverage : CoversRows covers (reflectArrow covers src tgt arrow)) :
    RoofLocalization.Inverse (reflectArrow covers src tgt arrow) := by
  let forward := reflectArrow covers src tgt arrow
  let backward := descend covers forward ((ModelCat).id _)
    certified src.reflected.discreteCoordinates coverage
  have sectionEq : forward ≫ₘ backward = (ModelCat).id _ :=
    reads covers forward ((ModelCat).id _) certified src.reflected.discreteCoordinates coverage src.separation
  refine ⟨backward,sectionEq,?_⟩
  apply cancel_uniform covers certified tgt.separation
  exact congrArg (fun map => map ≫ₘ forward) sectionEq

noncomputable def reflectedComponentInverse
    (guardFree : ∀ op, ((stage (sortEq := sortEq) covers).written.domains.templates C).Index op → False)
    (bijective : ∀ sort, RoofLocalization.Inverse
      (CoherentTableSeedComparison.componentFunctor.map
        (tgt.reflected.readArrow covers arrow src.reflected.coordinates sort))) :
    RoofLocalization.Inverse (reflectArrow covers src tgt arrow) :=
  let uniform := reflect_componentBijection_uniform covers src tgt arrow bijective
  reflectedInverse covers src tgt arrow uniform (coversRows_of_noGuards covers guardFree _ uniform)

end FunctorialChart

section ChartCategory

/-- The chart contains all actual strict arrows between its selected
    full-model objects. The reflection is functorial on those arrows. -/
def chartCategory : SortCategory.{m+1,m} where
  Obj := (model : Models) × ComponentChart covers model
  Hom first next := (ModelCat).Hom first.1 next.1
  id point := (ModelCat).id point.1
  thenDo := (ModelCat).thenDo
  id_then := (ModelCat).id_then
  then_id := (ModelCat).then_id
  assoc := (ModelCat).assoc

set_option hygiene false in
local notation "Chart" => chartCategory (sortEq := sortEq) covers

def forget : Functor (Chart) (ModelCat) where
  obj := Sigma.fst
  map := id
  map_id _ := rfl
  map_comp _ _ := rfl

noncomputable def reflect : Functor (Chart) (ModelCat) where
  obj point := point.2.reflected.quotient
  map {a b} move := reflectArrow covers a.2 b.2 move
  map_id point := by
    apply cancel_uniform covers (point.2.reflected.uniform covers) point.2.separation
    exact reflect_exact covers point.2 point.2 ((ModelCat).id point.1)
  map_comp {a b c} first next := by
    apply cancel_uniform covers (a.2.reflected.uniform covers) c.2.separation
    refine (reflect_exact covers a.2 c.2 ((ModelCat).thenDo first next)).trans ?_
    change first ≫ₘ (next ≫ₘ c.2.reflected.projection) =
      (a.2.reflected.projection ≫ₘ reflectArrow covers a.2 b.2 first) ≫ₘ reflectArrow covers b.2 c.2 next
    rw [reflect_exact covers a.2 b.2 first]
    exact congrArg ((ModelCat).thenDo first) (reflect_exact covers b.2 c.2 next).symm

noncomputable def projection : Transformation (forget (sortEq := sortEq) covers) (reflect (sortEq := sortEq) covers) where
  component point := point.2.reflected.projection
  natural {a b} move := (reflect_exact covers a.2 b.2 move).symm

end ChartCategory

section GuardFree

variable (guardFree : ∀ op, ((stage (sortEq := sortEq) covers).written.domains.templates C).Index op → False)

/-- On guard-free signatures a component projection needs only its
    given strict realization and input-separated discrete model. -/
def ComponentChart.ofNoGuards {model : Models} (reflection : ComponentProjection covers model)
    (separated : RowSeparated reflection.quotient.rows) : ComponentChart covers model :=
  ⟨reflection,coversRows_of_noGuards covers guardFree reflection.projection (reflection.uniform covers),separated⟩

variable (source target : Models)

set_option hygiene false in
local notation "PlainUniform" => BrownDenominators.uniformRoofCategory covers source target
set_option hygiene false in
local notation "Covered" => roofCategory covers source target

def getCoverage : Functor (PlainUniform) (Covered) where
  obj roof := ⟨roof,coversRows_of_noGuards covers guardFree roof.val.left (Classical.choice roof.property)⟩
  map arrow := arrow
  map_id _ := rfl
  map_comp _ _ := rfl

def dropCoverage : Functor (Covered) (PlainUniform) where
  obj := Subtype.val
  map arrow := arrow
  map_id _ := rfl
  map_comp _ _ := rfl

/-- There is no restriction on the class of uniform roofs when the
    written domain check has no guards. The comparison retains the
    actual apex and row refinements. -/
theorem get_drop_coverage :
    (dropCoverage covers source target).comp (getCoverage covers guardFree source target) =
      Nerve.identity (Covered) := rfl

theorem drop_get_coverage :
    (getCoverage covers guardFree source target).comp (dropCoverage covers source target) =
      Nerve.identity (PlainUniform) := rfl

end GuardFree

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.ComponentRoofNerves
