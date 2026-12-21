import CubicalSignatureOperationalClosureLocalization
import CubicalSignatureOperationalIteratedBaseChange

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.LocallyFullPathComparison

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open DeclarativeRaw.Named (Names)
open OperationalPathModels (Program records rowMap derives_natural full_domains_iff)
open RawPrefixRecovery.Models (Full)
open StructuralPathModels (fixedLowerUniform)
open OperationalClosureLocalization (Carrier carriers generatedMap generatedFunctor realizations readCarrier writeCarrier)
open OperationalIteratedBaseChange (OverDiagram OverMap OverIso CoordinateMap iteratedBaseChange iteratedKan)
open OperationalHypercovers (Cocycle Pullback HypercoverSystem IsHypercover)
open RoofLocalization (Inverse Functor Transformation)
open RoofNerves

universe m u v w x

section Fullness

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {sig : Signature J} (written : Presentation sig) (program : Program sig C)

variable {X Y : Diagram.{m,m,m} J} (into : DiagramMap X Y) (out : DiagramMap Y X)
  (roundtrip : composeMap out into = CoverModels.identity Y)

include roundtrip in
/-- The actual operational rows are full after transport along a
split diagram retraction. The dependent guard, evaluation and written
law witnesses are sent as their original typed derivations. -/
theorem full_of_retract (source : Full written (records written program X)) :
    Full written (records written program Y) := by
  have restored {i : J.Obj} {d : Nat} (point : (Y.carrier i).At d) :
      (into.component i).apply ((out.component i).apply point) = point :=
    congrArg (fun (map : DiagramMap Y Y) => (map.component i).apply point) roundtrip
  refine ⟨(full_domains_iff written program).mpr ?_,?_⟩
  · intro op input admitted
    obtain ⟨output,computed⟩ := ((full_domains_iff written program).mp source.1) op (input.map out)
      (derives_natural written program out admitted)
    have domain : (input.map out).map into = input := funext fun slot => restored (input slot)
    exact ⟨(into.component _).apply output,domain ▸ (derives_natural written program into computed)⟩
  · intro i d law
    dsimp only
    intro row
    let equation := (written.equation law).lower C
    let read := (rowMap written program out).row row
    have evaluated := (source.2 law read).map (rowMap written program into)
    have domain : (row.input.map out).map into = row.input :=
      funext fun slot => restored (row.input slot)
    have outcome : (into.component i).apply (equation.observe ((out.component _).apply row.output)) =
        equation.observe row.output :=
      (equation.observe_map into ((out.component _).apply row.output)).symm.trans
        (congrArg equation.observe (restored row.output))
    change DemandTerm.Eval (records written program Y) ((row.input.map out).map into)
      ((written.equation law).result.lower C)
      ((into.component i).apply (equation.observe ((out.component _).apply row.output))) at evaluated
    change DemandTerm.Eval (records written program Y) row.input ((written.equation law).result.lower C)
      (equation.observe row.output)
    exact outcome ▸ (domain ▸ evaluated)

end Fullness

section MarkedCocycles

variable {D : SortCategory.{u,v}} {E : SortCategory.{w,x}}
  {W : ∀ {a b : D.Obj}, D.Hom a b → Prop}
  {V : ∀ {a b : E.Obj}, E.Hom a b → Prop}
  (F : Functor D E) (marked : ∀ {a b : D.Obj} (arrow : D.Hom a b), W arrow → V (F.map arrow))

private def mapCocycles (A B : D.Obj) :
    Functor (Cocycle.category W A B) (Cocycle.category V (F.obj A) (F.obj B)) where
  obj roof := ⟨F.obj roof.apex,F.map roof.left,F.map roof.right,marked roof.left roof.cover⟩
  map {_ next} move := ⟨F.map move.value,
    (F.map_comp move.value next.left).symm.trans (congrArg F.map move.left),
    (F.map_comp move.value next.right).symm.trans (congrArg F.map move.right)⟩
  map_id _ := Cocycle.Refinement.ext V (F.map_id _)
  map_comp _ _ := Cocycle.Refinement.ext V (F.map_comp _ _)

end MarkedCocycles

section LocalSlice

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} {header : Table.Checked sorts table}
  {body : Body (J := J) table} {I : Type m} {parts : I → Prefix (C := C) header body}
  (covers : Cover header body parts) {sortEq : DecidableEq J.Obj}

set_option hygiene false in
local notation "Written" => (stage (sortEq := sortEq) covers).written

variable (program : Program header.signature C)

set_option hygiene false in
local notation "Carriers" => carriers covers (sortEq := sortEq) program
set_option hygiene false in
local notation "W" => IsHypercover covers (sortEq := sortEq) program

/-- A locally full diagram over a fixed geometric base. The base
itself can be arbitrary, even when it does not interpret the laws. -/
structure LocalOver (base : Diagram.{m,m,m} J) where
  carrier : (Carriers).Obj
  projection : DiagramMap carrier.val base

namespace LocalOver

variable {B : Diagram.{m,m,m} J}

def geometry (over : LocalOver covers (sortEq := sortEq) program B) : OverDiagram B :=
  ⟨over.carrier.val,over.projection⟩

end LocalOver

def slice (base : Diagram.{m,m,m} J) : SortCategory.{m+1,m} where
  Obj := LocalOver covers (sortEq := sortEq) program base
  Hom first next := OverMap (first.geometry covers program) (next.geometry covers program)
  id first := OverMap.identity (first.geometry covers program)
  thenDo first next := first.compose next
  id_then _ := OverMap.ext rfl
  then_id _ := OverMap.ext rfl
  assoc _ _ _ := OverMap.ext rfl

set_option hygiene false in
local notation "Slice(" b ")" => slice covers (sortEq := sortEq) program b

variable {B : Diagram.{m,m,m} J} {X Y Z : (Slice(B)).Obj}

def SliceCover (map : (Slice(B)).Hom X Y) : Prop := W map.value

set_option hygiene false in
local notation "SliceW" => SliceCover covers (sortEq := sortEq) program

/-- The real chosen pullback of locally full carriers is again an
object over the fixed base. Every triangle commutes literally. -/
def slicePullback (first : (Slice(B)).Hom X Z) (next : (Slice(B)).Hom Y Z) :
    Pullback (D := Slice(B)) first next := by
  let carrier := OperationalClosureLocalization.carrierPullback covers program first.value next.value
  let apex : (Slice(B)).Obj := ⟨carrier.apex,composeMap carrier.left X.projection⟩
  let left : (Slice(B)).Hom apex X := ⟨carrier.left, rfl⟩
  let right : (Slice(B)).Hom apex Y := ⟨carrier.right, by
    calc
      composeMap carrier.right Y.projection = composeMap carrier.right (composeMap next.value Z.projection) :=
        congrArg (composeMap carrier.right) next.triangle.symm
      _ = composeMap (composeMap carrier.right next.value) Z.projection := rfl
      _ = composeMap (composeMap carrier.left first.value) Z.projection :=
        congrArg (fun map => composeMap map Z.projection) carrier.square.symm
      _ = composeMap carrier.left X.projection := congrArg (composeMap carrier.left) first.triangle⟩
  let lift {U : (Slice(B)).Obj} (p : (Slice(B)).Hom U X) (q : (Slice(B)).Hom U Y)
      (eq : (Slice(B)).thenDo p first = (Slice(B)).thenDo q next) : (Slice(B)).Hom U apex := by
    let agreement := congrArg OverMap.value eq
    refine ⟨carrier.lift p.value q.value agreement, ?_⟩
    exact (congrArg (fun map => composeMap map X.projection) (carrier.lift_left p.value q.value agreement)).trans p.triangle
  exact ⟨apex,left,right,OverMap.ext carrier.square,lift,
    fun p q eq => OverMap.ext (carrier.lift_left p.value q.value (congrArg OverMap.value eq)),
    fun p q eq => OverMap.ext (carrier.lift_right p.value q.value (congrArg OverMap.value eq)),
    fun p q eq map one two => OverMap.ext (carrier.unique p.value q.value (congrArg OverMap.value eq)
      map.value (congrArg OverMap.value one) (congrArg OverMap.value two))⟩

private def sliceForget (base : Diagram.{m,m,m} J) : Functor (Slice(base)) Carriers where
  obj object := object.carrier
  map arrow := arrow.value
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The locally full slice has actual hypercover pullbacks without
a global output totality or law assumption. -/
def sliceHypercoverSystem (base : Diagram.{m,m,m} J) : HypercoverSystem (D := Slice(base)) SliceW where
  identities object := (OperationalClosureLocalization.carrierHypercoverSystem covers program).identities object.carrier
  composition one two := (OperationalClosureLocalization.carrierHypercoverSystem covers program).composition one two
  isomorphisms iso := iso.elim fun data =>
    (OperationalClosureLocalization.carrierHypercoverSystem covers program).isomorphisms
      ⟨GuardedCarrierReflection.mapInverse (sliceForget covers program base) data⟩
  baseChange first next coversNext :=
    ⟨slicePullback covers program first next,OperationalHypercovers.hypercover_pullback covers program first.value
      next.value coversNext⟩

section LocalTower

variable {Z : Diagram.{m,m,m} J} (change : DiagramMap Z B) (over : OverDiagram B)
  (fullBase : Full (Written) (records (Written) program Z))

set_option hygiene false in
local notation "AtDepth(" n ")" => Full (Written) (records (Written) program (over.iterate n).object)

/-- Only the fullness certificate at the old requested depth is
needed for the base-changed target. The common carrier may remain
an arbitrary diagram. -/
def after (n : Nat) (localFull : AtDepth(n)) : (Slice(Z)).Obj :=
  ⟨⟨((over.iterate n).pull change).object,
    OperationalClosureLocalization.pullback_full (Written) program change (over.iterate n).projection fullBase localFull⟩,
    ((over.iterate n).pull change).projection⟩

/-- No independent fullness check on the changed path tower is
needed. Both operational domains and all law proofs are transported
through the literal strict carrier isomorphism. -/
def before (n : Nat) (localFull : AtDepth(n)) : (Slice(Z)).Obj :=
  let iso := iteratedBaseChange change over n
  ⟨⟨((over.pull change).iterate n).object,
    full_of_retract (Written) program iso.backward.value iso.forward.value
      (congrArg OverMap.value iso.forward_backward) (after covers program change over fullBase n localFull).carrier.property⟩,
    ((over.pull change).iterate n).projection⟩

def compare (n : Nat) (localFull : AtDepth(n)) :
    (Slice(Z)).Hom (before covers program change over fullBase n localFull)
      (after covers program change over fullBase n localFull) :=
  (iteratedBaseChange change over n).forward

def compareInverse (n : Nat) (localFull : AtDepth(n)) :
    Inverse (E := Slice(Z)) (compare covers program change over fullBase n localFull) :=
  let iso := iteratedBaseChange change over n
  ⟨iso.backward,iso.forward_backward,iso.backward_forward⟩

/-- A coordinate operation requires fullness only at its domain and
codomain levels. The carrier equation retains its entire nested
endpoint and constant-path word. -/
theorem compareCoordinate {a b : Nat} (word : CoordinateMap a b)
    (fullA : AtDepth(a)) (fullB : AtDepth(b)) :
    (Slice(Z)).thenDo (compare covers program change over fullBase a fullA)
      (show (Slice(Z)).Hom (after covers program change over fullBase a fullA)
        (after covers program change over fullBase b fullB) from (CoordinateMap.map over word).pull change) =
      (Slice(Z)).thenDo
        (show (Slice(Z)).Hom (before covers program change over fullBase a fullA)
          (before covers program change over fullBase b fullB) from CoordinateMap.map (over.pull change) word)
        (compare covers program change over fullBase b fullB) :=
  CoordinateMap.baseChange over change word

end LocalTower

section SectionCocycles

variable {Z : Diagram.{m,m,m} J} (fullBase : Full (Written) (records (Written) program Z))

def identityOver : (Slice(Z)).Obj :=
  ⟨⟨Z,fullBase⟩,CoverModels.identity Z⟩

/-- Actual section cocycles with identity source over the fixed
base, in the locally full category over that base. -/
def sectionCocycles (target : (Slice(Z)).Obj) : SortCategory.{m+1,m} :=
  Cocycle.category (D := Slice(Z)) SliceW (identityOver covers program fullBase) target

set_option hygiene false in
local notation "Sections(" target ")" => sectionCocycles covers program fullBase target

variable {X Y T : (Slice(Z)).Obj}

def postSection (arrow : (Slice(Z)).Hom X Y) : Functor (Sections(X)) (Sections(Y)) where
  obj roof := ⟨roof.apex,roof.left,(Slice(Z)).thenDo roof.right arrow,roof.cover⟩
  map change := ⟨change.value,change.left,congrArg (fun map => (Slice(Z)).thenDo map arrow) change.right⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem postSection_id : postSection covers program fullBase ((Slice(Z)).id X) =
    Nerve.identity (Sections(X)) := rfl

theorem postSection_comp (first : (Slice(Z)).Hom X Y) (next : (Slice(Z)).Hom Y T) :
    (postSection covers program fullBase first).comp (postSection covers program fullBase next) =
      postSection covers program fullBase ((Slice(Z)).thenDo first next) := rfl

variable {B : Diagram.{m,m,m} J} (change : DiagramMap Z B) (over : OverDiagram B)

set_option hygiene false in
local notation "DepthFull(" n ")" => Full (Written) (records (Written) program (over.iterate n).object)
set_option hygiene false in
local notation "Before(" n "," check ")" => before covers program change over fullBase n check
set_option hygiene false in
local notation "After(" n "," check ")" => after covers program change over fullBase n check

def compareSections (n : Nat) (localFull : DepthFull(n)) :
    Functor (Sections(Before(n,localFull))) (Sections(After(n,localFull))) :=
  postSection covers program fullBase (compare covers program change over fullBase n localFull)

def restoreSections (n : Nat) (localFull : DepthFull(n)) :
    Functor (Sections(After(n,localFull))) (Sections(Before(n,localFull))) :=
  postSection covers program fullBase (compareInverse covers program change over fullBase n localFull).inv

theorem section_compare_inverse (n : Nat) (localFull : DepthFull(n)) :
    (compareSections covers program fullBase change over n localFull).comp
      (restoreSections covers program fullBase change over n localFull) =
    Nerve.identity (Sections(Before(n,localFull))) :=
  (postSection_comp covers program fullBase _ _).trans
    ((congrArg (postSection covers program fullBase) (compareInverse covers program change over fullBase n localFull).forward_inv).trans
      (postSection_id covers program fullBase))

theorem section_restore_inverse (n : Nat) (localFull : DepthFull(n)) :
    (restoreSections covers program fullBase change over n localFull).comp
      (compareSections covers program fullBase change over n localFull) =
    Nerve.identity (Sections(After(n,localFull))) :=
  (postSection_comp covers program fullBase _ _).trans
    ((congrArg (postSection covers program fullBase) (compareInverse covers program change over fullBase n localFull).inv_forward).trans
      (postSection_id covers program fullBase))

/-- Every finite ladder in the actual section cocycle category is
transported and recovered, without changing the fixed base. -/
theorem recoverSection {d : Nat} (n : Nat) (localFull : DepthFull(n))
    (simplex : Nerve.Simplex (Sections(Before(n,localFull))) d) :
    Nerve.map (restoreSections covers program fullBase change over n localFull)
      (Nerve.map (compareSections covers program fullBase change over n localFull) simplex) = simplex :=
  congrArg (fun functor => Nerve.map functor simplex)
    (section_compare_inverse covers program fullBase change over n localFull)

theorem compareSections_restrict {d e : Nat} (n : Nat) (localFull : DepthFull(n))
    (simplex : Nerve.Simplex (Sections(Before(n,localFull))) d) (shape : Nerve.OrdinalMap e d) :
    Nerve.map (compareSections covers program fullBase change over n localFull) (Nerve.restrict simplex shape) =
      Nerve.restrict (Nerve.map (compareSections covers program fullBase change over n localFull) simplex) shape :=
  rfl

theorem compareSections_coordinate {a b : Nat} (word : CoordinateMap a b)
    (fullA : DepthFull(a)) (fullB : DepthFull(b)) :
    (compareSections covers program fullBase change over a fullA).comp
      (postSection covers program fullBase
        (show (Slice(Z)).Hom (After(a,fullA)) (After(b,fullB)) from (CoordinateMap.map over word).pull change)) =
    (postSection covers program fullBase
        (show (Slice(Z)).Hom (Before(a,fullA)) (Before(b,fullB)) from CoordinateMap.map (over.pull change) word)).comp
      (compareSections covers program fullBase change over b fullB) :=
  (postSection_comp covers program fullBase _ _).trans
    ((congrArg (postSection covers program fullBase) (compareCoordinate covers program change over fullBase word fullA fullB)).trans
      (postSection_comp covers program fullBase _ _).symm)

end SectionCocycles

section EndpointMarking

open BrownDenominators (UniformFillers)
open BoundSides (CubeSub)

variable (over : OverDiagram B)
    (kan : ∀ sort, Kan Cofibrations.original (over.projection.component sort))

include kan in
/-- Each adjacent face of the relative path tower is marked directly
by its cubical lifts and the actual constant-path admission witnesses.
No ordering on the program's calls is used. -/
theorem endpoint_hypercover (n : Nat) (side : Bool) :
    W (OverMap.endpoint (over.iterate n) side).value := by
  let atLevel := over.iterate n
  have readEnd (bit : Bool) : composeMap (OverMap.reverse atLevel).value (OverMap.endpoint atLevel bit).value =
      (OverMap.endpoint atLevel (!bit)).value :=
    congrArg OverMap.value (OverMap.reverse_endpoint atLevel bit)
  have reversal : composeMap (OverMap.reverse atLevel).value (OverMap.reverse atLevel).value =
      CoverModels.identity atLevel.paths.object :=
    congrArg OverMap.value (OverMap.reverse_involutive atLevel)
  have fills (sort : J.Obj) : UniformFillers
      (over := ((OverMap.endpoint atLevel side).value.component sort)) Cofibrations.original := by
    let lower := fixedLowerUniform (atLevel.projection.component sort) (iteratedKan over kan n sort)
    cases side
    · exact lower
    · let invert := (OverMap.reverse atLevel).value.component sort
      exact UniformFillers.retract
        ⟨invert,invert,Map.identityMap _,Map.identityMap _,
          fun cube => congrArg (fun arrow => (arrow.component sort).apply cube) (readEnd false),
          fun cube => congrArg (fun arrow => (arrow.component sort).apply cube) (readEnd true),
          fun cube => congrArg (fun arrow => (arrow.component sort).apply cube) reversal,
          fun _ => rfl⟩ lower
  refine ⟨⟨fills⟩,?_⟩
  intro op input admitted
  let entry := (OverMap.constant atLevel).value
  exact ⟨input.map entry,derives_natural (Written) program entry admitted,funext fun slot =>
    congrArg (fun map => (map.component _).apply (input slot))
      (StructuralPathModels.relativeConstant_end atLevel.projection side)⟩

end EndpointMarking

section ReplaySlices

open OperationalClosureLocalization (readback readback_marked readCarrier_marked writeCarrier_marked)
open GuardedRoofComposition (Denominator)
open RoofLocalization (Strict)

set_option hygiene false in
local notation "Realized" => realizations covers (sortEq := sortEq) program
set_option hygiene false in
local notation "ModelCat" => RoofLocalization.strictCategory covers sortEq

/-- An original realization over the same fixed geometric base.
Strict row proofs are retained by its morphisms. -/
structure ReplayOver (base : Diagram.{m,m,m} J) where
  original : (Realized).Obj
  projection : DiagramMap original.model.carrier base

def replaySlice (base : Diagram.{m,m,m} J) : SortCategory.{m+1,m} where
  Obj := ReplayOver covers (sortEq := sortEq) program base
  Hom first next := {arrow : (Realized).Hom first.original next.original //
    composeMap arrow.carrier next.projection = first.projection}
  id first := ⟨(Realized).id first.original,rfl⟩
  thenDo first next := ⟨(Realized).thenDo first.val next.val,
    (congrArg (composeMap first.val.carrier) next.property).trans first.property⟩
  id_then arrow := Subtype.ext ((Realized).id_then arrow.val)
  then_id arrow := Subtype.ext ((Realized).then_id arrow.val)
  assoc first next last := Subtype.ext ((Realized).assoc first.val next.val last.val)

set_option hygiene false in
local notation "Replay(" b ")" => replaySlice covers (sortEq := sortEq) program b

variable {Z : Diagram.{m,m,m} J}

def readOver : Functor (Replay(Z)) (Slice(Z)) where
  obj old := ⟨(readCarrier covers program).obj old.original,old.projection⟩
  map arrow := ⟨arrow.val.carrier,arrow.property⟩
  map_id _ := rfl
  map_comp _ _ := rfl

noncomputable def writeOver : Functor (Slice(Z)) (Replay(Z)) where
  obj object := ⟨(writeCarrier covers program).obj object.carrier,object.projection⟩
  map arrow := ⟨(writeCarrier covers program).map arrow.value,arrow.triangle⟩
  map_id _ := Subtype.ext ((writeCarrier covers program).map_id _)
  map_comp _ _ := Subtype.ext ((writeCarrier covers program).map_comp _ _)

theorem read_after_writeOver :
    (writeOver (Z := Z) covers program).comp (readOver covers program) = Nerve.identity (Slice(Z)) :=
  rfl

def ReplayCover {A B : (Replay(Z)).Obj} (arrow : (Replay(Z)).Hom A B) : Prop :=
  Denominator covers arrow.val

set_option hygiene false in
local notation "ReplayW" => ReplayCover covers (sortEq := sortEq) program

theorem readOver_marked {A B : (Replay(Z)).Obj} (arrow : (Replay(Z)).Hom A B) :
    SliceW ((readOver covers program).map arrow) ↔ ReplayW arrow :=
  readCarrier_marked covers program arrow.val

theorem writeOver_marked {A B : (Slice(Z)).Obj} (arrow : (Slice(Z)).Hom A B) :
    SliceW arrow ↔ ReplayW ((writeOver covers program).map arrow) :=
  writeCarrier_marked covers program arrow.value

/-- Marked readback over the fixed base uses the identical carrier
and the actual regenerated row on each original witness. -/
noncomputable def readbackOver :
    Transformation (Nerve.identity (Replay(Z))) ((readOver covers program).comp (writeOver covers program)) where
  component object := ⟨(readback covers program).component object.original,rfl⟩
  natural arrow := Subtype.ext ((readback covers program).natural arrow.val)

theorem readbackOver_marked (object : (Replay(Z)).Obj) :
    ReplayW ((readbackOver covers program).component object) :=
  readback_marked covers program object.original

private theorem readback_written (object : (Slice(Z)).Obj) :
    (readbackOver covers program).component ((writeOver covers program).obj object) =
      (Replay(Z)).id ((writeOver covers program).obj object) := by
  apply Subtype.ext
  exact ComponentRoofNerves.strict_eq_of_carrier covers
    (OperationalInitiality.generated_rowSeparated (Written) program) rfl

set_option hygiene false in
local notation "CanonicalCoc(" a "," b ")" => Cocycle.category (D := Slice(Z)) SliceW a b
set_option hygiene false in
local notation "ReplayCoc(" a "," b ")" => Cocycle.category (D := Replay(Z)) ReplayW
  ((writeOver covers program).obj a) ((writeOver covers program).obj b)

variable (A B : (Slice(Z)).Obj)

/-- The original replayed rows remain in the strict cocycle ladders.
Only the comparison functor forgets their duplicate witnesses. -/
noncomputable def readCocycles : Functor (ReplayCoc(A,B)) (CanonicalCoc(A,B)) :=
  mapCocycles (readOver covers program) (fun arrow => (readOver_marked covers program arrow).mpr)
    ((writeOver covers program).obj A) ((writeOver covers program).obj B)

noncomputable def writeCocycles : Functor (CanonicalCoc(A,B)) (ReplayCoc(A,B)) :=
  mapCocycles (writeOver covers program) (fun arrow => (writeOver_marked covers program arrow).mp) A B

theorem read_after_writeCocycles :
    (writeCocycles covers program A B).comp (readCocycles covers program A B) =
      Nerve.identity (CanonicalCoc(A,B)) :=
  rfl

/-- The natural comparison of replayed cocycles takes the actual
marked row readback on their apexes. Both strict endpoint triangles
are retained because the written endpoints are input-separated. -/
noncomputable def readbackCocycles :
    Transformation (Nerve.identity (ReplayCoc(A,B)))
      ((readCocycles covers program A B).comp (writeCocycles covers program A B)) where
  component roof := ⟨(readbackOver covers program).component roof.apex,
    ((readbackOver covers program).natural roof.left).symm.trans
      ((congrArg ((Replay(Z)).thenDo roof.left) (readback_written covers program A)).trans ((Replay(Z)).then_id roof.left)),
    ((readbackOver covers program).natural roof.right).symm.trans
      ((congrArg ((Replay(Z)).thenDo roof.right) (readback_written covers program B)).trans ((Replay(Z)).then_id roof.right))⟩
  natural move := Cocycle.Refinement.ext ReplayW ((readbackOver covers program).natural move.value)

noncomputable def readbackCocycleHomotopy :
    Nerve.SimplicialHomotopy (Nerve.identity (ReplayCoc(A,B)))
      ((readCocycles covers program A B).comp (writeCocycles covers program A B)) :=
  Nerve.transformationHomotopy (readbackCocycles covers program A B)

theorem cocycle_readback_marked (roof : (ReplayCoc(A,B)).Obj) :
    ReplayW ((readbackCocycles covers program A B).component roof).value :=
  readbackOver_marked covers program roof.apex

end ReplaySlices

section ActualReplaySections

open OperationalClosureLocalization (readback)
open GuardedRoofComposition (Denominator)

variable {LocalA LocalB ReplayA ReplayB : SortCategory.{m+1,m}}

private theorem transport_roundtrip
    (readA : Functor ReplayA LocalA) (writeA : Functor LocalA ReplayA)
    (readB : Functor ReplayB LocalB) (writeB : Functor LocalB ReplayB)
    (across : Functor LocalA LocalB) (back : Functor LocalB LocalA)
    (canonical : writeB.comp readB = Nerve.identity LocalB)
    (comparison : across.comp back = Nerve.identity LocalA) :
    ((readA.comp across).comp writeB).comp ((readB.comp back).comp writeA) = readA.comp writeA :=
  (congrArg (fun middle => (readA.comp (across.comp middle)).comp (back.comp writeA)) canonical).trans
    (congrArg (fun pair => (readA.comp pair).comp writeA) comparison)

variable {B Z : Diagram.{m,m,m} J} (change : DiagramMap Z B) (over : OverDiagram B)
    (fullBase : Full (Written) (records (Written) program Z))

set_option hygiene false in
local notation "Replay(" b ")" => replaySlice covers (sortEq := sortEq) program b
set_option hygiene false in
local notation "ReplayW" => ReplayCover covers (sortEq := sortEq) program
set_option hygiene false in
local notation "DepthFull(" n ")" => Full (Written) (records (Written) program (over.iterate n).object)
set_option hygiene false in
local notation "Before(" n "," check ")" => before covers program change over fullBase n check
set_option hygiene false in
local notation "After(" n "," check ")" => after covers program change over fullBase n check
set_option hygiene false in
local notation "Seed" => identityOver covers program fullBase
set_option hygiene false in
local notation "ReplaySections(" target ")" => Cocycle.category (D := Replay(Z)) ReplayW
  ((writeOver covers program).obj (Seed)) ((writeOver covers program).obj target)

noncomputable def postReplaySection {X Y : (Slice(Z)).Obj} (arrow : (Slice(Z)).Hom X Y) :
    Functor (ReplaySections(X)) (ReplaySections(Y)) :=
  ((readCocycles covers program (Seed) X).comp (postSection covers program fullBase arrow)).comp
    (writeCocycles covers program (Seed) Y)

theorem postReplaySection_comp {X Y T : (Slice(Z)).Obj}
    (first : (Slice(Z)).Hom X Y) (next : (Slice(Z)).Hom Y T) :
    (postReplaySection covers program fullBase first).comp (postReplaySection covers program fullBase next) =
      postReplaySection covers program fullBase ((Slice(Z)).thenDo first next) := by
  let read := readCocycles covers program (Seed) X
  let write := writeCocycles covers program (Seed) T
  let start := postSection covers program fullBase first
  let finish := postSection covers program fullBase next
  exact (congrArg (fun middle => (read.comp (start.comp middle)).comp (finish.comp write))
    (read_after_writeCocycles covers program (Seed) Y)).trans
    (congrArg (fun middle => (read.comp middle).comp write) (postSection_comp covers program fullBase first next))

noncomputable def compareReplaySections (n : Nat) (localFull : DepthFull(n)) :
    Functor (ReplaySections(Before(n,localFull))) (ReplaySections(After(n,localFull))) :=
  postReplaySection covers program fullBase (compare covers program change over fullBase n localFull)

noncomputable def restoreReplaySections (n : Nat) (localFull : DepthFull(n)) :
    Functor (ReplaySections(After(n,localFull))) (ReplaySections(Before(n,localFull))) :=
  postReplaySection covers program fullBase (compareInverse covers program change over fullBase n localFull).inv

theorem compareReplaySections_coordinate {a b : Nat} (word : CoordinateMap a b)
    (fullA : DepthFull(a)) (fullB : DepthFull(b)) :
    (compareReplaySections covers program change over fullBase a fullA).comp
      (postReplaySection covers program fullBase
        (show (Slice(Z)).Hom (After(a,fullA)) (After(b,fullB)) from (CoordinateMap.map over word).pull change)) =
    (postReplaySection covers program fullBase
        (show (Slice(Z)).Hom (Before(a,fullA)) (Before(b,fullB)) from CoordinateMap.map (over.pull change) word)).comp
      (compareReplaySections covers program change over fullBase b fullB) :=
  (postReplaySection_comp covers program fullBase _ _).trans
    ((congrArg (postReplaySection covers program fullBase)
      (compareCoordinate covers program change over fullBase word fullA fullB)).trans
        (postReplaySection_comp covers program fullBase _ _).symm)

/-- On the replayed section nerves, the inverse comparison is
witnessed in every degree by the original row readback on apexes. -/
noncomputable def compare_restore_homotopy (n : Nat) (localFull : DepthFull(n)) :
    Nerve.SimplicialHomotopy (Nerve.identity (ReplaySections(Before(n,localFull))))
      ((compareReplaySections covers program change over fullBase n localFull).comp
        (restoreReplaySections covers program change over fullBase n localFull)) := by
  have roundtrip := transport_roundtrip
    (readCocycles covers program (Seed) (Before(n,localFull)))
    (writeCocycles covers program (Seed) (Before(n,localFull)))
    (readCocycles covers program (Seed) (After(n,localFull)))
    (writeCocycles covers program (Seed) (After(n,localFull)))
    (compareSections covers program fullBase change over n localFull)
    (restoreSections covers program fullBase change over n localFull)
    (read_after_writeCocycles covers program (Seed) (After(n,localFull)))
    (section_compare_inverse covers program fullBase change over n localFull)
  exact roundtrip.symm ▸ readbackCocycleHomotopy covers program (Seed) (Before(n,localFull))

noncomputable def restore_compare_homotopy (n : Nat) (localFull : DepthFull(n)) :
    Nerve.SimplicialHomotopy (Nerve.identity (ReplaySections(After(n,localFull))))
      ((restoreReplaySections covers program change over fullBase n localFull).comp
        (compareReplaySections covers program change over fullBase n localFull)) := by
  have roundtrip := transport_roundtrip
    (readCocycles covers program (Seed) (After(n,localFull)))
    (writeCocycles covers program (Seed) (After(n,localFull)))
    (readCocycles covers program (Seed) (Before(n,localFull)))
    (writeCocycles covers program (Seed) (Before(n,localFull)))
    (restoreSections covers program fullBase change over n localFull)
    (compareSections covers program fullBase change over n localFull)
    (read_after_writeCocycles covers program (Seed) (Before(n,localFull)))
    (section_restore_inverse covers program fullBase change over n localFull)
  exact roundtrip.symm ▸ readbackCocycleHomotopy covers program (Seed) (After(n,localFull))

end ActualReplaySections


end LocalSlice

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.LocallyFullPathComparison
