import CubicalSignatureOperationalHypercovers
import CubicalSignatureRawInitialModel

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedDerivedInitiality

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open DeclarativeRaw.Named (Names)
open RoofLocalization (Model Strict Inverse Functor Transformation)
open RawPrefixRecovery.Models (Full)
open GuardedRoofComposition (Denominator)
open OperationalHypercovers (Pullback HypercoverSystem Cocycle)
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
local notation "FullCat" => RoofLocalization.strictCategory covers sortEq
set_option hygiene false in
local notation "Sep" => FullModelRowReflection.separatedCategory covers sortEq

variable (seed : Diagram.{m,m,m} J)

/-- Strict realizations over an arbitrary actual geometric seed.
Input separation concerns only the witnesses, leaving all admitted
constructor tuples and higher equations intact. -/
structure Seeded where
  model : (Sep).Obj
  unit : DiagramMap seed model.val.carrier

def category : SortCategory.{m+1,m} where
  Obj := Seeded covers (sortEq := sortEq) seed
  Hom first next := {arrow : (Sep).Hom first.model next.model // composeMap first.unit arrow.carrier = next.unit}
  id first := ⟨(Sep).id first.model,rfl⟩
  thenDo first next := ⟨(Sep).thenDo first.val next.val,
    (congrArg (fun map => composeMap map next.val.carrier) first.property).trans next.property⟩
  id_then move := Subtype.ext ((Sep).id_then move.val)
  then_id move := Subtype.ext ((Sep).then_id move.val)
  assoc first next last := Subtype.ext ((Sep).assoc first.val next.val last.val)

set_option hygiene false in
local notation "SeedCat" => category covers (sortEq := sortEq) seed

section Initial

variable (typed : ConsequentLaws.Typed (C := C) (Written))

set_option hygiene false in
local notation "EmptySeed" => Signature.Domains.seed C (Written).domains seed
set_option hygiene false in
local notation "Compiled" => MultiSortedBoundaries.canonicalTheory (Signature.Presentation.lower C (Written)) (EmptySeed)
set_option hygiene false in
local notation "Canonical" => CanonicalDisplayed.canonical (Compiled) (EmptySeed)

private noncomputable def freeRaw : Model covers sortEq where
  carrier := Canonical
  rows := (Written).model C seed
  full := ⟨(Compiled).canonical_full (EmptySeed), ConsequentLaws.canonical_computes (Written) seed typed⟩

/-- The free interpretation retains the original seed and all
written laws, with only duplicate row witnesses separated. -/
noncomputable def free : (SeedCat).Obj :=
  ⟨(FullModelRowReflection.reflect covers sortEq).obj (freeRaw covers seed typed), ((Compiled).canonicalSeed (EmptySeed)).map⟩

include typed in
theorem strict_initial (target : (SeedCat).Obj) :
    ∃ map : (SeedCat).Hom (free covers seed typed) target,
      ∀ other : (SeedCat).Hom (free covers seed typed) target, other = map := by
  let actual := freeRaw covers seed typed
  let rows := target.model.val.rows
  have theoryModel : (Compiled).withDefinedPremises.Models rows := (ConsequentLaws.rows_compute_iff (Written) rows target.model.val.full.1 typed).mp
    target.model.val.full.2
  obtain ⟨map, sends, atSeed, unique⟩ := (Compiled).initial_over_seed (EmptySeed) rows
    target.model.val.full.1 ((Written).domains.liftSeed rows target.unit) theoryModel
  obtain ⟨recorded⟩ := sends
  let interpretRaw : (FullCat).Hom actual target.model.val := ⟨map,recorded⟩
  let strict := (FullCat).thenDo (FullModelRowReflection.representative actual) interpretRaw
  refine ⟨⟨strict,atSeed⟩, ?_⟩
  intro other
  let candidate := (FullCat).thenDo (RoofLocalization.collapse covers actual) other.val
  have reads := unique candidate.carrier candidate.rows other.property
  apply Subtype.ext
  exact ComponentRoofNerves.strict_eq_of_carrier covers target.model.property reads

noncomputable def initialMap (target : (SeedCat).Obj) : (SeedCat).Hom (free covers seed typed) target :=
  Classical.choose (strict_initial covers seed typed target)

theorem initialMap_unique (target : (SeedCat).Obj) (other : (SeedCat).Hom (free covers seed typed) target) :
    other = initialMap covers seed typed target :=
  (Classical.choose_spec (strict_initial covers seed typed target)) other

end Initial

section Stability

open OperationalHypercovers (Pullback HypercoverSystem)
open GuardedRoofComposition (Denominator)
open BackwardNormalization (projectionLeft projectionRight)

variable {X Y Z : (SeedCat).Obj}

def cover (arrow : (SeedCat).Hom X Y) : Prop := Denominator covers arrow.val

set_option hygiene false in
local notation "W" => cover covers (sortEq := sortEq) seed

/-- The separated strict pullback has the exact common seed map
obtained by pairing the two given seed triangles. -/
noncomputable def seededPullback (first : (SeedCat).Hom X Z) (next : (SeedCat).Hom Y Z) :
    Pullback (D := SeedCat) first next := by
  let common := BackwardNormalization.pullback covers first.val next.val
  let unit := DiagramPullback.lift first.val.carrier next.val.carrier X.unit Y.unit
    (first.property.trans next.property.symm)
  let object : (SeedCat).Obj := ⟨common,unit⟩
  let left : (SeedCat).Hom object X := ⟨projectionLeft covers first.val next.val,rfl⟩
  let right : (SeedCat).Hom object Y := ⟨projectionRight covers first.val next.val,rfl⟩
  let lift {A : (SeedCat).Obj} (f : (SeedCat).Hom A X) (g : (SeedCat).Hom A Y)
      (square : (SeedCat).thenDo f first = (SeedCat).thenDo g next) : (SeedCat).Hom A object := by
    let agree : (Sep).thenDo f.val first.val = (Sep).thenDo g.val next.val := congrArg Subtype.val square
    let value := BackwardNormalization.lift covers first.val next.val f.val g.val agree
    refine ⟨value,?_⟩
    apply DiagramMap.ext_components
    intro sort d point
    apply Subtype.ext
    exact Prod.ext
      (congrArg (fun map => (map.component sort).apply point) f.property)
      (congrArg (fun map => (map.component sort).apply point) g.property)
  exact ⟨object,left,right,Subtype.ext (BackwardNormalization.pullback_square covers first.val next.val),
    lift,fun _ _ _ => rfl,fun _ _ _ => rfl,fun f g agrees candidate atLeft atRight =>
      Subtype.ext (BackwardNormalization.lift_unique covers first.val next.val f.val g.val (congrArg Subtype.val agrees)
        candidate.val (congrArg Subtype.val atLeft) (congrArg Subtype.val atRight))⟩

/-- Hypercover stability on the actual category of seed-preserving
input-separated strict models. No fibrant replacement of rows is
needed to check the categorical pullback. -/
noncomputable def seededHypercoverSystem : HypercoverSystem (D := SeedCat) W where
  identities model := Denominator.identity covers model.model.val
  composition first next := Denominator.compose covers first next
  isomorphisms inverse := inverse.elim fun data =>
    Denominator.ofInverse covers ⟨data.inv.val,congrArg Subtype.val data.forward_inv,congrArg Subtype.val data.inv_forward⟩
  baseChange first next covered :=
    ⟨seededPullback covers seed first next, GuardedRoofComposition.separated_pullback_denominator covers first.val next.val covered⟩

end Stability

section CocycleContraction

variable {D : SortCategory.{u,v}}

structure Initial (start : D.Obj) where
  arrow : ∀ target, D.Hom start target
  unique : ∀ target (other : D.Hom start target), other = arrow target

variable {start : D.Obj} (point : Initial start)
  (marked : ∀ {A B : D.Obj}, D.Hom A B → Prop) (markedIdentity : marked (D.id start))
  (target : D.Obj)

set_option hygiene false in
local notation "Cocycles" => Cocycle.category (D := D) marked start target

/-- The graph of the unique strict map is the initial cocycle. -/
def centerCocycle : (Cocycles).Obj :=
  ⟨start,D.id start,point.arrow target,markedIdentity⟩

def centerRefinement (roof : (Cocycles).Obj) :
    (Cocycles).Hom (centerCocycle point marked markedIdentity target) roof :=
  ⟨point.arrow roof.apex,
    (point.unique start _).trans (point.unique start (D.id start)).symm,
    point.unique target _⟩

theorem centerRefinement_unique (roof : (Cocycles).Obj)
    (other : (Cocycles).Hom (centerCocycle point marked markedIdentity target) roof) :
    other = centerRefinement point marked markedIdentity target roof :=
  Cocycle.Refinement.ext marked (point.unique roof.apex other.value)

def constantCocycle : Functor Cocycles Cocycles where
  obj _ := centerCocycle point marked markedIdentity target
  map _ := (Cocycles).id (centerCocycle point marked markedIdentity target)
  map_id _ := rfl
  map_comp _ _ := ((Cocycles).id_then _).symm

/-- The contraction is a genuine natural transformation of strict
refinements. Its simplicial extension holds in every nerve degree. -/
def contractCocycles :
    Transformation (constantCocycle point marked markedIdentity target) (Nerve.identity Cocycles) where
  component := centerRefinement point marked markedIdentity target
  natural {_ b} _ :=
    (centerRefinement_unique point marked markedIdentity target b _).trans
      (centerRefinement_unique point marked markedIdentity target b _).symm

theorem contract_at_center :
    (contractCocycles point marked markedIdentity target).component (centerCocycle point marked markedIdentity target) =
      (Cocycles).id (centerCocycle point marked markedIdentity target) :=
  (centerRefinement_unique point marked markedIdentity target _ _).symm

def nerveContraction :
    Nerve.SimplicialHomotopy (constantCocycle point marked markedIdentity target) (Nerve.identity Cocycles) :=
  Nerve.transformationHomotopy (contractCocycles point marked markedIdentity target)

end CocycleContraction

section StrictSlices

variable {D : SortCategory.{u,v}} (base : D.Obj)

/-- Objects of the actual strict slice retain their projection. -/
structure Over where
  object : D.Obj
  projection : D.Hom object base

def overCategory : SortCategory.{max u v,v} where
  Obj := Over base
  Hom first next := {arrow : D.Hom first.object next.object // D.thenDo arrow next.projection = first.projection}
  id first := ⟨D.id first.object,D.id_then first.projection⟩
  thenDo first next := ⟨D.thenDo first.val next.val,
    (D.assoc first.val next.val _).trans ((congrArg (D.thenDo first.val) next.property).trans first.property)⟩
  id_then move := Subtype.ext (D.id_then move.val)
  then_id move := Subtype.ext (D.then_id move.val)
  assoc first next last := Subtype.ext (D.assoc first.val next.val last.val)

variable {base}

private def forgetSlice : Functor (overCategory base) D where
  obj first := first.object
  map move := move.val
  map_id _ := rfl
  map_comp _ _ := rfl

variable {W : ∀ {A B : D.Obj}, D.Hom A B → Prop}

def overCover {first next : (overCategory base).Obj} (move : (overCategory base).Hom first next) : Prop :=
  W move.val

private def overPullback {X Y Z : (overCategory base).Obj}
    (first : (overCategory base).Hom X Z) (next : (overCategory base).Hom Y Z)
    (pull : Pullback first.val next.val) : Pullback (D := overCategory base) first next := by
  let object : (overCategory base).Obj := ⟨pull.apex,D.thenDo pull.left X.projection⟩
  let left : (overCategory base).Hom object X := ⟨pull.left,rfl⟩
  let right : (overCategory base).Hom object Y := ⟨pull.right,by
    exact (congrArg (D.thenDo pull.right) next.property.symm).trans
      ((D.assoc pull.right next.val Z.projection).symm.trans
        ((congrArg (fun move => D.thenDo move Z.projection) pull.square.symm).trans
          ((D.assoc pull.left first.val Z.projection).trans
            (congrArg (D.thenDo pull.left) first.property))))⟩
  let lift {T : (overCategory base).Obj} (l : (overCategory base).Hom T X) (r : (overCategory base).Hom T Y)
      (agrees : (overCategory base).thenDo l first = (overCategory base).thenDo r next) :
      (overCategory base).Hom T object := by
    let equation := congrArg Subtype.val agrees
    refine ⟨pull.lift l.val r.val equation,?_⟩
    exact (D.assoc _ pull.left X.projection).symm.trans
      ((congrArg (fun map => D.thenDo map X.projection) (pull.lift_left l.val r.val equation)).trans l.property)
  exact ⟨object,left,right,Subtype.ext pull.square,lift,
    fun l r agrees => Subtype.ext (pull.lift_left l.val r.val (congrArg Subtype.val agrees)),
    fun l r agrees => Subtype.ext (pull.lift_right l.val r.val (congrArg Subtype.val agrees)),
    fun l r agrees other one two => Subtype.ext (pull.unique l.val r.val (congrArg Subtype.val agrees)
      other.val (congrArg Subtype.val one) (congrArg Subtype.val two))⟩

/-- Hypercover pullbacks in the slice preserve the chosen projection
as well as the guarded left leg. -/
def sliceSystem (system : HypercoverSystem W) :
    HypercoverSystem (D := overCategory base) (overCover (W := W)) where
  identities model := system.identities model.object
  composition one two := system.composition one two
  isomorphisms maybe := maybe.elim fun inverse =>
    system.isomorphisms ⟨GuardedCarrierReflection.mapInverse forgetSlice inverse⟩
  baseChange first next marked :=
    let pulled := system.baseChange first.val next.val marked
    ⟨overPullback first next pulled.val,pulled.property⟩

def overIdentity (point : D.Obj) : (overCategory point).Obj := ⟨point,D.id point⟩

def overInitial (point : Initial base) : Initial (D := overCategory base) (overIdentity base) where
  arrow target := ⟨point.arrow target.object,
    (point.unique base _).trans (point.unique base (D.id base)).symm⟩
  unique target move := Subtype.ext (point.unique target.object move.val)

end StrictSlices

section SeededDerived

set_option hygiene false in
local notation "SeedMarked" => cover covers (sortEq := sortEq) seed

variable (typed : ConsequentLaws.Typed (C := C) (Written))

noncomputable def freeInitial : Initial (D := SeedCat) (free covers seed typed) :=
  ⟨initialMap covers seed typed,initialMap_unique covers seed typed⟩

set_option hygiene false in
local notation "Free" => free covers seed typed

/-- Every actual guarded cocycle from the free interpretation has a
unique refinement from its graph. This contracts its full nerve. -/
noncomputable def freeMappingContraction (target : (SeedCat).Obj) :
    Nerve.SimplicialHomotopy
      (constantCocycle (freeInitial covers seed typed) SeedMarked ((seededHypercoverSystem covers seed).identities (Free)) target)
      (Nerve.identity (Cocycle.category (D := SeedCat) SeedMarked (Free) target)) :=
  nerveContraction (freeInitial covers seed typed) SeedMarked ((seededHypercoverSystem covers seed).identities (Free)) target

variable {target : (SeedCat).Obj} (projection : (SeedCat).Hom target (Free))

noncomputable def strictSection : (SeedCat).Hom (Free) target :=
  initialMap covers seed typed target

theorem strictSection_over :
    (SeedCat).thenDo (strictSection covers seed typed (target := target)) projection = (SeedCat).id (Free) :=
  (initialMap_unique covers seed typed _ _).trans
    (initialMap_unique covers seed typed _ ((SeedCat).id (Free))).symm

set_option hygiene false in
local notation "Sections" => overCategory (D := SeedCat) (Free)

noncomputable def sectionHypercoverSystem :
    HypercoverSystem (D := Sections) (overCover (W := SeedMarked)) :=
  sliceSystem (seededHypercoverSystem covers seed)

def displayed (projection : (SeedCat).Hom target (Free)) : (Sections).Obj :=
  ⟨target,projection⟩

/-- In the actual slice over the free interpretation, the full nerve
of derived section cocycles contracts to the strict section. -/
noncomputable def sectionContraction :
    Nerve.SimplicialHomotopy
      (constantCocycle (overInitial (freeInitial covers seed typed)) (overCover (W := SeedMarked))
        ((sectionHypercoverSystem covers seed typed).identities (overIdentity (Free))) (displayed covers seed typed projection))
      (Nerve.identity (Cocycle.category (D := Sections) (overCover (W := SeedMarked)) (overIdentity (Free))
        (displayed covers seed typed projection))) :=
  nerveContraction (overInitial (freeInitial covers seed typed)) (overCover (W := SeedMarked))
    ((sectionHypercoverSystem covers seed typed).identities (overIdentity (Free))) (displayed covers seed typed projection)

end SeededDerived

section WrittenDisplayed

variable (typed : ConsequentLaws.Typed (C := C) (Written))
  (rules : Signature.Presentation.DisplayedRules C (Written) seed)

private noncomputable def displayedRaw : Model covers sortEq :=
  ⟨rules.motive.total,rules.methods.totalRows,⟨rules.full,rules.equations⟩⟩

/-- The displayed point and higher methods give the actual seeded
model of total elements. Reflection retains their full input and
output data and all original written law evaluations. -/
noncomputable def displayedModel : (SeedCat).Obj :=
  ⟨(FullModelRowReflection.reflect covers sortEq).obj (displayedRaw covers seed rules),rules.seedLift⟩

noncomputable def displayedProjection : (SeedCat).Hom (displayedModel covers seed rules) (free covers seed typed) :=
  let raw : (FullCat).Hom (displayedRaw covers seed rules) (freeRaw covers seed typed) :=
    ⟨rules.motive.projection,rules.methods.projectRows⟩
  ⟨(FullModelRowReflection.reflect covers sortEq).map raw,
    DiagramMap.ext_components fun sort d cube => rules.seedOver sort d cube⟩

private noncomputable def originalDisplayedMap :
    (FullCat).Hom (freeRaw covers seed typed) (displayedRaw covers seed rules) :=
  ⟨(rules.eliminate typed).graph,rules.methods.graphRows (rules.eliminate_computes typed)⟩

private noncomputable def writtenSection : (SeedCat).Hom (free covers seed typed) (displayedModel covers seed rules) :=
  ⟨(FullModelRowReflection.reflect covers sortEq).map (originalDisplayedMap covers seed typed rules),
    rules.eliminate_seed typed⟩

/-- The centre of the derived section contraction has exactly the
carrier map of the original dependent eliminator. -/
theorem section_agrees_with_elimination :
    (strictSection covers seed typed (target := displayedModel covers seed rules)).val.carrier =
      (rules.eliminate typed).graph :=
  congrArg (fun map => map.val.carrier)
    ((initialMap_unique covers seed typed (displayedModel covers seed rules) (writtenSection covers seed typed rules)).symm)

noncomputable def writtenSectionContraction :=
  sectionContraction covers seed typed (displayedProjection covers seed typed rules)

/-- The centre interprets each original index or higher face law
after simultaneous substitution of the actual arguments, in the
same displayed model used for the derived section nerve. -/
theorem derived_section_written_law {i d} (law : (Written).Law i d)
    (row : (freeRaw covers seed typed).rows.Row ((Written).equation law).op)
    {scope : DemandScope.{m,m,m} J} (env : scope.Env (freeRaw covers seed typed).carrier)
    (entries : Code.Substitution header.signature
      (header.signature.head ((Written).equation law).op).inputs.scope scope)
    (argumentsEvaluate : ∀ slot, DemandTerm.Eval (freeRaw covers seed typed).rows env ((entries slot).lower C)
      ((freeRaw covers seed typed).rows.input row slot)) :
    let eq := (Written).equation law
    let sectionMap := (strictSection covers seed typed (target := displayedModel covers seed rules)).val
    let separatedRow := (RoofLocalization.collapse covers (freeRaw covers seed typed)).rows.row row
    DemandTerm.Eval (displayedModel covers seed rules).model.val.rows (env.map sectionMap.carrier)
      ((eq.result.substitute entries).lower C)
      ((eq.lower C).observe ((displayedModel covers seed rules).model.val.rows.output (sectionMap.rows.row separatedRow))) := by
  let eq := (Written).equation law
  let sectionMap := (strictSection covers seed typed (target := displayedModel covers seed rules)).val
  let separatedRow := (RoofLocalization.collapse covers (freeRaw covers seed typed)).rows.row row
  let preserve := (RoofLocalization.collapse covers (displayedRaw covers seed rules)).rows
  let original := originalDisplayedMap covers seed typed rules
  have read := (rules.eliminate_written_law typed law row env entries argumentsEvaluate).map preserve
  have carrierEq : sectionMap.carrier = original.carrier :=
    section_agrees_with_elimination covers seed typed rules
  have output : (displayedModel covers seed rules).model.val.rows.output (sectionMap.rows.row separatedRow) =
      (displayedRaw covers seed rules).rows.output (original.rows.row row) :=
    (sectionMap.rows.output separatedRow).trans
      ((congrArg (fun map => (map.component _).apply ((freeRaw covers seed typed).rows.output row)) carrierEq).trans
        (original.rows.output row).symm)
  change DemandTerm.Eval (displayedModel covers seed rules).model.val.rows (env.map original.carrier)
    ((eq.result.substitute entries).lower C)
    ((eq.lower C).observe ((displayedRaw covers seed rules).rows.output (original.rows.row row))) at read
  change DemandTerm.Eval (displayedModel covers seed rules).model.val.rows (env.map sectionMap.carrier)
    ((eq.result.substitute entries).lower C)
    ((eq.lower C).observe ((displayedModel covers seed rules).model.val.rows.output (sectionMap.rows.row separatedRow)))
  exact (congrArg ((eq.lower C).observe) output).symm ▸ (carrierEq.symm ▸ read)

end WrittenDisplayed

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedDerivedInitiality
