import CubicalSignatureOperationalHypercovers

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalIteratedBaseChange

open BoundSides (CubeSub)
open Signature LedgerIteration ConstructorCharts ScheduledTarget
open BrownMappingPaths (pathDiagram endpointDiagram constantDiagram)
open OperationalPullbacks (pathMap)
open StructuralPathModels (relativeDiagram relativeBase relativeEnd relativeConstant)

universe m

section Diagrams

variable {J : SortCategory.{m,m}}

structure OverDiagram (base : Diagram.{m,m,m} J) where
  object : Diagram.{m,m,m} J
  projection : DiagramMap object base

namespace OverDiagram

variable {B Z : Diagram.{m,m,m} J}

def paths (over : OverDiagram B) : OverDiagram B :=
  ⟨relativeDiagram over.projection,relativeBase over.projection⟩

def pull (change : DiagramMap Z B) (over : OverDiagram B) : OverDiagram Z :=
  ⟨DiagramPullback.diagram change over.projection, DiagramPullback.left change over.projection⟩

def iterate (over : OverDiagram B) : Nat → OverDiagram B
  | 0 => over
  | n + 1 => (iterate over n).paths

end OverDiagram

structure OverMap {B : Diagram.{m,m,m} J} (source target : OverDiagram B) where
  value : DiagramMap source.object target.object
  triangle : composeMap value target.projection = source.projection

namespace OverMap

variable {B Z : Diagram.{m,m,m} J} {A X Y : OverDiagram B}

def identity (object : OverDiagram B) : OverMap object object :=
  ⟨CoverModels.identity _,rfl⟩

def compose (first : OverMap A X) (next : OverMap X Y) : OverMap A Y :=
  ⟨composeMap first.value next.value, (congrArg (composeMap first.value) next.triangle).trans first.triangle⟩

theorem ext {one two : OverMap X Y} (same : one.value = two.value) : one = two := by
  cases one
  cases two
  cases same
  rfl

def endpoint (over : OverDiagram B) (side : Bool) : OverMap over.paths over :=
  ⟨relativeEnd over.projection side,StructuralPathModels.relativeEnd_over over.projection side⟩

def constant (over : OverDiagram B) : OverMap over over.paths :=
  ⟨relativeConstant over.projection,rfl⟩

/-- A strict map over the fixed base sends the entire chosen path
coordinate, keeping the exact original base cube. -/
def paths (arrow : OverMap X Y) : OverMap X.paths Y.paths where
  value := {
    component sort := {
      apply point := ⟨((arrow.value.component sort).apply point.val.1,point.val.2),
        point.property.trans (congrArg (fun map : DiagramMap X.object B => (map.component sort).apply point.val.1)
          arrow.triangle).symm⟩
      natural point sub := Subtype.ext (Prod.ext ((arrow.value.component sort).natural point.val.1 sub.lift) rfl) }
    commutes move point := Subtype.ext (Prod.ext (arrow.value.commutes move point.val.1) rfl) }
  triangle := rfl

def pull (change : DiagramMap Z B) (arrow : OverMap X Y) :
    OverMap (X.pull change) (Y.pull change) where
  value := {
    component sort := {
      apply point := ⟨(point.val.1,(arrow.value.component sort).apply point.val.2),
        (congrArg (fun map : DiagramMap X.object B => (map.component sort).apply point.val.2) arrow.triangle).trans
          point.property⟩
      natural point sub := Subtype.ext (Prod.ext rfl ((arrow.value.component sort).natural point.val.2 sub)) }
    commutes move point := Subtype.ext (Prod.ext rfl (arrow.value.commutes move point.val.2)) }
  triangle := rfl

theorem paths_id (over : OverDiagram B) : (identity over).paths = identity over.paths :=
  ext (DiagramMap.ext_components fun _ _ _ => Subtype.ext rfl)

theorem paths_comp (first : OverMap A X) (next : OverMap X Y) :
    (first.compose next).paths = first.paths.compose next.paths :=
  ext (DiagramMap.ext_components fun _ _ _ => Subtype.ext rfl)

theorem paths_endpoint (arrow : OverMap X Y) (side : Bool) :
    arrow.paths.compose (endpoint Y side) = (endpoint X side).compose arrow :=
  ext (DiagramMap.ext_components fun sort _ point => (arrow.value.component sort).natural point.val.1 (CubeSub.close side))

theorem paths_constant (arrow : OverMap X Y) :
    (constant X).compose arrow.paths = arrow.compose (constant Y) :=
  ext (DiagramMap.ext_components fun sort _ point =>
    Subtype.ext (Prod.ext ((arrow.value.component sort).natural point CubeSub.weaken).symm
      (congrArg (fun map : DiagramMap X.object B => (map.component sort).apply point) arrow.triangle).symm))

theorem pull_comp (change : DiagramMap Z B) (first : OverMap A X) (next : OverMap X Y) :
    (first.compose next).pull change = (first.pull change).compose (next.pull change) :=
  ext (DiagramMap.ext_components fun _ _ _ => Subtype.ext rfl)

def reverse (over : OverDiagram B) : OverMap over.paths over.paths where
  value := {
    component sort := {
      apply {d} point := ⟨((over.object.carrier sort).restrict point.val.1 (reverseLineSub d),point.val.2),by
        let base := B.carrier sort
        have constant := ((base.compose point.val.2 CubeSub.weaken (reverseLineSub d)).trans
          (congrArg (base.restrict point.val.2) (reverseLine_weaken d)))
        exact constant.symm.trans
          ((congrArg (fun value => base.restrict value (reverseLineSub d)) point.property).trans
            ((over.projection.component sort).natural point.val.1 (reverseLineSub d)))⟩
      natural point sub := Subtype.ext (Prod.ext (restrict_reverseLine_lift _ point.val.1 sub) rfl) }
    commutes move point := Subtype.ext (Prod.ext (((over.object.arrow move).natural point.val.1 (reverseLineSub _)).symm) rfl) }
  triangle := rfl

theorem reverse_involutive (over : OverDiagram B) :
    (reverse over).compose (reverse over) = identity over.paths :=
  ext (DiagramMap.ext_components fun sort _ point =>
    Subtype.ext (Prod.ext (restrict_reverseLine_twice (over.object.carrier sort) point.val.1) rfl))

theorem reverse_endpoint (over : OverDiagram B) (side : Bool) :
    (reverse over).compose (endpoint over side) = endpoint over (!side) :=
  ext (DiagramMap.ext_components fun sort _ point => restrict_reverseLine_close (over.object.carrier sort) point.val.1 side)

end OverMap

structure OverIso {B : Diagram.{m,m,m} J} (first next : OverDiagram B) where
  forward : OverMap first next
  backward : OverMap next first
  backward_forward : backward.compose forward = OverMap.identity next
  forward_backward : forward.compose backward = OverMap.identity first

namespace OverIso

variable {B : Diagram.{m,m,m} J} {A X Y : OverDiagram B}

def paths (iso : OverIso X Y) : OverIso X.paths Y.paths where
  forward := iso.forward.paths
  backward := iso.backward.paths
  backward_forward := by
    rw [← OverMap.paths_comp,iso.backward_forward,OverMap.paths_id]
  forward_backward := by
    rw [← OverMap.paths_comp,iso.forward_backward,OverMap.paths_id]

def compose (first : OverIso A X) (next : OverIso X Y) : OverIso A Y where
  forward := first.forward.compose next.forward
  backward := next.backward.compose first.backward
  backward_forward := by
    change (next.backward.compose (first.backward.compose first.forward)).compose next.forward = OverMap.identity Y
    rw [first.backward_forward]
    exact next.backward_forward
  forward_backward := by
    change (first.forward.compose (next.forward.compose next.backward)).compose first.backward = OverMap.identity A
    rw [next.forward_backward]
    exact first.forward_backward

end OverIso

section Pullback

variable {B Z : Diagram.{m,m,m} J} (change : DiagramMap Z B) (over : OverDiagram B)

private def forwardChange : OverMap (over.pull change).paths (over.paths.pull change) where
  value := {
    component sort := {
      apply value := ⟨(value.val.2,⟨(value.val.1.val.2,(change.component sort).apply value.val.2),
        ((change.component sort).natural value.val.2 CubeSub.weaken).trans
          ((congrArg (change.component sort).apply value.property).trans value.val.1.property.symm)⟩),rfl⟩
      natural value sub := Subtype.ext (Prod.ext rfl
        (Subtype.ext (Prod.ext rfl ((change.component sort).natural value.val.2 sub)))) }
    commutes move value := Subtype.ext (Prod.ext rfl
      (Subtype.ext (Prod.ext rfl (change.commutes move value.val.2)))) }
  triangle := rfl

private def backwardChange : OverMap (over.paths.pull change) (over.pull change).paths where
  value := {
    component sort := {
      apply value := ⟨(⟨((Z.carrier sort).restrict value.val.1 CubeSub.weaken,value.val.2.val.1),
        value.val.2.property.symm.trans
          ((congrArg (fun point => (B.carrier sort).restrict point CubeSub.weaken) value.property).trans
            ((change.component sort).natural value.val.1 CubeSub.weaken))⟩,value.val.1),rfl⟩
      natural value sub := Subtype.ext (Prod.ext
        (Subtype.ext (Prod.ext (restrict_weaken_lift (Z.carrier sort) value.val.1 sub) rfl)) rfl) }
    commutes move value := Subtype.ext (Prod.ext
      (Subtype.ext (Prod.ext ((Z.arrow move).natural value.val.1 CubeSub.weaken).symm rfl)) rfl) }
  triangle := rfl

/-- Fixed-base paths commute strictly with carrier base change up to
the literal isomorphism retaining the same section and entire line. -/
def baseChangePaths : OverIso (over.pull change).paths (over.paths.pull change) where
  forward := forwardChange change over
  backward := backwardChange change over
  backward_forward := OverMap.ext (DiagramMap.ext_components fun _ _ point =>
    Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext rfl point.property.symm))))
  forward_backward := OverMap.ext (DiagramMap.ext_components fun _ _ point =>
    Subtype.ext (Prod.ext (Subtype.ext (Prod.ext point.property rfl)) rfl))

theorem baseChange_endpoint (side : Bool) :
    (baseChangePaths change over).forward.compose ((OverMap.endpoint over side).pull change) =
      OverMap.endpoint (over.pull change) side := by
  apply OverMap.ext
  apply DiagramMap.ext_components
  intro sort d point
  apply Subtype.ext
  apply Prod.ext
  · exact ((congrArg (fun line : (Z.carrier sort).At (d+1) => (Z.carrier sort).restrict line (CubeSub.close side))
        point.property).symm.trans (restrict_weaken_close (Z.carrier sort) point.val.2 side)).symm
  · rfl

theorem baseChange_constant :
    (OverMap.constant (over.pull change)).compose (baseChangePaths change over).forward =
      (OverMap.constant over).pull change :=
  OverMap.ext (DiagramMap.ext_components fun _ _ point =>
    Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext rfl point.property.symm))))

theorem baseChangePaths_natural {next : OverDiagram B} (arrow : OverMap over next) :
    (baseChangePaths change over).forward.compose (arrow.paths.pull change) =
      (arrow.pull change).paths.compose (baseChangePaths change next).forward :=
  OverMap.ext (DiagramMap.ext_components fun _ _ _ => Subtype.ext rfl)

/-- Iterated relative path diagrams commute with the original
dependent pullback, retaining the whole path object at each depth. -/
def iteratedBaseChange : ∀ n, OverIso ((over.pull change).iterate n) ((over.iterate n).pull change)
  | 0 => ⟨OverMap.identity _,OverMap.identity _,rfl,rfl⟩
  | n + 1 => (iteratedBaseChange n).paths.compose (baseChangePaths change (over.iterate n))

theorem iterated_endpoint (n : Nat) (side : Bool) :
    (iteratedBaseChange change over (n+1)).forward.compose ((OverMap.endpoint (over.iterate n) side).pull change) =
      (OverMap.endpoint ((over.pull change).iterate n) side).compose (iteratedBaseChange change over n).forward := by
  let previous := (iteratedBaseChange change over n).forward
  let changeAt := (baseChangePaths change (over.iterate n)).forward
  let ends := (OverMap.endpoint (over.iterate n) side).pull change
  change previous.paths.compose (changeAt.compose ends) =
    (OverMap.endpoint ((over.pull change).iterate n) side).compose previous
  exact (congrArg (OverMap.compose previous.paths) (baseChange_endpoint change (over.iterate n) side)).trans
    (OverMap.paths_endpoint previous side)

theorem iterated_constant (n : Nat) :
    (OverMap.constant ((over.pull change).iterate n)).compose (iteratedBaseChange change over (n+1)).forward =
      (iteratedBaseChange change over n).forward.compose ((OverMap.constant (over.iterate n)).pull change) := by
  let previous := (iteratedBaseChange change over n).forward
  let changeAt := (baseChangePaths change (over.iterate n)).forward
  let old := OverMap.constant ((over.pull change).iterate n)
  let next := OverMap.constant ((over.iterate n).pull change)
  change (old.compose previous.paths).compose changeAt =
    previous.compose ((OverMap.constant (over.iterate n)).pull change)
  exact (congrArg (fun arrow => arrow.compose changeAt) (OverMap.paths_constant previous)).trans
    (congrArg (OverMap.compose previous) (baseChange_constant change (over.iterate n)))

end Pullback

/-- Endpoint and constant maps can act at any nested position,
and the resulting boundary maps can be composed. -/
inductive CoordinateMap : Nat → Nat → Type
  | identity (n : Nat) : CoordinateMap n n
  | endpoint (n : Nat) (side : Bool) : CoordinateMap (n+1) n
  | constant (n : Nat) : CoordinateMap n (n+1)
  | under {a b : Nat} : CoordinateMap a b → CoordinateMap (a+1) (b+1)
  | compose {a b c : Nat} : CoordinateMap a b → CoordinateMap b c → CoordinateMap a c

namespace CoordinateMap

variable {B Z : Diagram.{m,m,m} J} (over : OverDiagram B)

def map : ∀ {a b}, CoordinateMap a b → OverMap (over.iterate a) (over.iterate b)
  | _, _, .identity n => OverMap.identity (over.iterate n)
  | _, _, .endpoint n side => OverMap.endpoint (over.iterate n) side
  | _, _, .constant n => OverMap.constant (over.iterate n)
  | _, _, .under word => (map word).paths
  | _, _, .compose first next => (map first).compose (map next)

/-- Every boundary or constant operation on the relative equality
tower commutes with dependent base change, including operations
inside the outer path coordinate. -/
theorem baseChange (change : DiagramMap Z B) {a b : Nat} (word : CoordinateMap a b) :
    (iteratedBaseChange change over a).forward.compose ((map over word).pull change) =
      (map (over.pull change) word).compose (iteratedBaseChange change over b).forward := by
  induction word with
  | identity n => exact OverMap.ext (DiagramMap.ext_components fun _ _ _ => Subtype.ext rfl)
  | endpoint n side => exact iterated_endpoint change over n side
  | constant n => exact (iterated_constant change over n).symm
  | @under a b word earlier =>
    let i := (iteratedBaseChange change over a).forward
    let j := (iteratedBaseChange change over b).forward
    let first := (baseChangePaths change (over.iterate a)).forward
    let next := (baseChangePaths change (over.iterate b)).forward
    let top := map over word
    let bottom := map (over.pull change) word
    have lifted : i.paths.compose (top.pull change).paths = bottom.paths.compose j.paths :=
      (OverMap.paths_comp i (top.pull change)).symm.trans
        ((congrArg OverMap.paths earlier).trans (OverMap.paths_comp bottom j))
    change i.paths.compose (first.compose (top.paths.pull change)) = (bottom.paths.compose j.paths).compose next
    exact (congrArg (OverMap.compose i.paths) (baseChangePaths_natural change (over.iterate a) top)).trans
      (congrArg (fun arrow => arrow.compose next) lifted)
  | @compose a b c first next initial later =>
    let i := (iteratedBaseChange change over a).forward
    let j := (iteratedBaseChange change over b).forward
    let k := (iteratedBaseChange change over c).forward
    let one := map over first
    let two := map over next
    let before := map (over.pull change) first
    let after := map (over.pull change) next
    calc
      i.compose ((one.compose two).pull change) = i.compose ((one.pull change).compose (two.pull change)) :=
        congrArg (OverMap.compose i) (OverMap.pull_comp change one two)
      _ = (i.compose (one.pull change)).compose (two.pull change) := rfl
      _ = (before.compose j).compose (two.pull change) :=
        congrArg (fun arrow => arrow.compose (two.pull change)) initial
      _ = before.compose (j.compose (two.pull change)) := rfl
      _ = before.compose (after.compose k) := congrArg (OverMap.compose before) later
      _ = (before.compose after).compose k := rfl

end CoordinateMap

section TowerFibrancy

open StructuralPathModels (fixedLowerUniform)

variable {B : Diagram.{m,m,m} J} (over : OverDiagram B)
  (kan : ∀ sort, Kan Cofibrations.original (over.projection.component sort))

/-- Each higher relative path carrier remains uniformly fibrant over
the same base. Its lower endpoint and the preceding dependent
projection supply the two actual compositions. -/
def iteratedKan : ∀ n sort, Kan Cofibrations.original (((over.iterate n).projection).component sort)
  | 0, sort => kan sort
  | n+1, sort => by
    let prev := over.iterate n
    let chosen := iteratedKan n sort
    let lower := (fixedLowerUniform (prev.projection.component sort) chosen).kan
    have equation := congrArg (fun (map : DiagramMap prev.paths.object B) => map.component sort)
      (StructuralPathModels.relativeEnd_over prev.projection false)
    exact equation ▸ DependentSum.composedKan chosen lower

end TowerFibrancy

end Diagrams

section OperationalModels

open DeclarativeRaw.Named (Names)
open OperationalPathModels (Program Laws OutputComplete)
open OperationalPullbacks (generated generatedMap generated_ext diagrams)
open OperationalHypercovers (IsHypercover Cocycle readCocycle writeCocycle)
open RoofLocalization (Model Strict Functor Inverse)
open RoofNerves

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} {header : Table.Checked sorts table}
  {body : Body (J := J) table} {I : Type m} {parts : I → Prefix (C := C) header body}
  (covers : Cover header body parts) {sortEq : DecidableEq J.Obj}

set_option hygiene false in
local notation "Written" => (stage (sortEq := sortEq) covers).written

variable (program : Program header.signature C) (laws : Laws (Written) program)
  (complete : ∀ carrier : Diagram.{m,m,m} J, OutputComplete (Written) program carrier)

set_option hygiene false in
local notation "Gen(" diagram ")" => generated covers program laws complete diagram
set_option hygiene false in
local notation "Map(" arrow ")" => generatedMap covers program laws complete arrow
set_option hygiene false in
local notation "ModelCat" => RoofLocalization.strictCategory covers sortEq

variable {B Z : Diagram.{m,m,m} J} (change : DiagramMap Z B) (over : OverDiagram B)

/-- The exact iterated base-change maps are strict isomorphisms of
generated operational models, carrying the whole guard and result
witness at each depth. -/
noncomputable def strictIteratedIso (n : Nat) :
    Inverse (E := ModelCat) (Map((iteratedBaseChange change over n).forward.value)) :=
  let compare := iteratedBaseChange change over n
  ⟨Map(compare.backward.value),
    generated_ext covers program laws complete (congrArg OverMap.value compare.forward_backward),
    generated_ext covers program laws complete (congrArg OverMap.value compare.backward_forward)⟩

theorem strict_coordinate_baseChange {a b : Nat} (word : CoordinateMap a b) :
    (ModelCat).thenDo (Map((iteratedBaseChange change over a).forward.value))
      (Map(((CoordinateMap.map over word).pull change).value)) =
      (ModelCat).thenDo (Map((CoordinateMap.map (over.pull change) word).value))
        (Map((iteratedBaseChange change over b).forward.value)) :=
  generated_ext covers program laws complete
    (congrArg OverMap.value (CoordinateMap.baseChange over change word))

set_option hygiene false in
local notation "W" => IsHypercover covers (sortEq := sortEq) program
set_option hygiene false in
local notation "Cocycles(" a "," b ")" => Cocycle.category (D := diagrams J) W a b
set_option hygiene false in
local notation "Operational(" a "," b ")" => OperationalRoofNerves.operationalCategory covers program laws complete a b

section Postcomposition

variable {A X Y T : Diagram.{m,m,m} J}

private def postCocycle (arrow : DiagramMap X Y) : Functor (Cocycles(A,X)) (Cocycles(A,Y)) where
  obj roof := ⟨roof.apex,roof.left,composeMap roof.right arrow,roof.cover⟩
  map move := ⟨move.value,move.left,congrArg (fun map => composeMap map arrow) move.right⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Postcomposition on actual guarded operational roofs via the exact
cocycle comparison, including every strict refinement. -/
noncomputable def post (arrow : DiagramMap X Y) : Functor (Operational(A,X)) (Operational(A,Y)) :=
  ((readCocycle covers program laws complete).comp (postCocycle covers program arrow)).comp
    (writeCocycle covers program laws complete)

theorem post_id :
    post (A := A) covers program laws complete (CoverModels.identity X) = Nerve.identity (Operational(A,X)) :=
  OperationalHypercovers.read_write_cocycle covers program laws complete

theorem post_comp (first : DiagramMap X Y) (next : DiagramMap Y T) :
    (post (A := A) covers program laws complete first).comp (post covers program laws complete next) =
      post covers program laws complete (composeMap first next) := by
  let initial := (readCocycle (X := A) (Y := X) covers program laws complete).comp (postCocycle covers program first)
  let final := (postCocycle (A := A) covers program next).comp (writeCocycle covers program laws complete)
  exact congrArg (fun middle => (initial.comp middle).comp final)
    (OperationalHypercovers.write_read_cocycle (X := A) (Y := Y) covers program laws complete)

end Postcomposition

section EveryDegree

variable (source : Diagram.{m,m,m} J) (n : Nat)

set_option hygiene false in
local notation "Before" => ((over.pull change).iterate n).object

set_option hygiene false in
local notation "After" => ((over.iterate n).pull change).object

noncomputable def compareRoofs : Functor (Operational(source,Before)) (Operational(source,After)) :=
  post covers program laws complete (iteratedBaseChange change over n).forward.value

noncomputable def restoreRoofs : Functor (Operational(source,After)) (Operational(source,Before)) :=
  post covers program laws complete (iteratedBaseChange change over n).backward.value

theorem comparison_inverse :
    (compareRoofs covers program laws complete change over source n).comp
      (restoreRoofs covers program laws complete change over source n) =
      Nerve.identity (Operational(source,Before)) :=
  (post_comp covers program laws complete _ _).trans
    ((congrArg (post covers program laws complete) (congrArg OverMap.value
      (iteratedBaseChange change over n).forward_backward)).trans (post_id covers program laws complete))

theorem restoration_inverse :
    (restoreRoofs covers program laws complete change over source n).comp
      (compareRoofs covers program laws complete change over source n) =
      Nerve.identity (Operational(source,After)) :=
  (post_comp covers program laws complete _ _).trans
    ((congrArg (post covers program laws complete) (congrArg OverMap.value
      (iteratedBaseChange change over n).backward_forward)).trans (post_id covers program laws complete))

/-- Every finite strict ladder of guarded operational roofs is
recovered after base change of the iterated relative path target. -/
theorem compareRoofs_recover {d : Nat} (simplex : Nerve.Simplex (Operational(source,Before)) d) :
    Nerve.map (restoreRoofs covers program laws complete change over source n)
      (Nerve.map (compareRoofs covers program laws complete change over source n) simplex) = simplex :=
  congrArg (fun functor => Nerve.map functor simplex) (comparison_inverse covers program laws complete change over source n)

theorem compareRoofs_restrict {d e : Nat} (simplex : Nerve.Simplex (Operational(source,Before)) d)
    (shape : Nerve.OrdinalMap e d) :
    Nerve.map (compareRoofs covers program laws complete change over source n) (Nerve.restrict simplex shape) =
      Nerve.restrict (Nerve.map (compareRoofs covers program laws complete change over source n) simplex) shape :=
  rfl

theorem compareRoofs_coordinate {a b : Nat} (word : CoordinateMap a b) :
    (compareRoofs covers program laws complete change over source a).comp
      (post covers program laws complete ((CoordinateMap.map over word).pull change).value) =
    (post covers program laws complete (CoordinateMap.map (over.pull change) word).value).comp
      (compareRoofs covers program laws complete change over source b) :=
  (post_comp covers program laws complete _ _).trans
    ((congrArg (post covers program laws complete) (congrArg OverMap.value (CoordinateMap.baseChange over change word))).trans
      (post_comp covers program laws complete _ _).symm)

end EveryDegree

section TowerHypercovers

open OperationalHypercovers (hypercover_of_inverse hypercover_iff_denominator hypercover_comp)

include laws complete in
/-- Each adjacent endpoint of the genuine operational relative path
tower is a guarded hypercover. Reversal carries the lower fill to
the other endpoint and preserves the full guard derivation. -/
theorem iteratedEndpoint_hypercover (n : Nat) (side : Bool)
    (kan : ∀ sort, Kan Cofibrations.original (over.projection.component sort)) :
    W ((OverMap.endpoint (over.iterate n) side).value) := by
  let prev := over.iterate n
  have lower : W ((OverMap.endpoint prev false).value) :=
    (hypercover_iff_denominator covers program laws complete _).mpr
      (OperationalPullbacks.relativeLower_denominator covers program laws complete prev.projection
        (iteratedKan over kan n))
  cases side
  · exact lower
  · let reverse := (OverMap.reverse prev).value
    have inverse : Inverse (E := diagrams J) reverse := by
      have square := congrArg OverMap.value (OverMap.reverse_involutive prev)
      exact ⟨reverse,square,square⟩
    have cover : W reverse := hypercover_of_inverse covers program laws complete reverse inverse
    have equation : composeMap reverse (OverMap.endpoint prev false).value = (OverMap.endpoint prev true).value :=
      congrArg OverMap.value (OverMap.reverse_endpoint prev false)
    exact equation ▸ hypercover_comp covers program _ _ cover lower

end TowerHypercovers

end OperationalModels

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalIteratedBaseChange
