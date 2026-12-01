import CubicalSignaturePrintedPrefixRoofs
import CubicalSignatureAdaptiveRoofPathComparison

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrintedRawCompiler.PrintedDependentChains.PrintedPrefixLimits.PrintedRoofPaths

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open OrderedUnion
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels (Span Roof LeftLeg)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves

universe m

section LocalCategory

variable {K : SortCategory.{m,m}} {S : DirectedStages.{m}}
  {C : DiagramChain.{m,m,m,m} S K}
  {sig : Signature K} (presentation : Presentation sig) (cof : Cofibrations)
  {X Y : Diagram.{m,m,m} K}
  (source : DemandInterpretation (sig.profile C) X) (target : DemandInterpretation (sig.profile C) Y)

abbrev RoofAt := (spine : Span cof X Y) × Roof spine presentation source target

structure MoveAt (first next : RoofAt presentation cof source target) where
  value : DiagramMap first.1.carrier next.1.carrier
  carries : DemandInterpretation.Map first.2.rows next.2.rows value
  left : composeMap value next.1.left = first.1.left
  right : composeMap value next.1.right = first.1.right
  leftRows : ∀ op row, next.2.left.row (op := op) (carries.row (op := op) row) = first.2.left.row (op := op) row
  rightRows : ∀ op row, next.2.right.row (op := op) (carries.row (op := op) row) = first.2.right.row (op := op) row

private def identity (X : Diagram.{m,m,m} K) : DiagramMap X X :=
  ⟨fun i => Map.identityMap (X.carrier i), fun _ _ => rfl⟩

def categoryAt : SortCategory.{m+1,m} where
  Obj := RoofAt presentation cof source target
  Hom := MoveAt presentation cof source target
  id roof := ⟨identity roof.1.carrier, ⟨id, fun _ _ => rfl, fun _ => rfl⟩, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  thenDo first next :=
    ⟨composeMap first.value next.value, composeRows first.carries next.carries,
      (congrArg (composeMap first.value) next.left).trans first.left,
      (congrArg (composeMap first.value) next.right).trans first.right,
      fun op row => (next.leftRows op (first.carries.row row)).trans (first.leftRows op row),
      fun op row => (next.rightRows op (first.carries.row row)).trans (first.rightRows op row)⟩
  id_then _ := rfl
  then_id _ := rfl
  assoc _ _ _ := rfl

end LocalCategory

section Ordered

variable {K : SortCategory.{m,m}} {S : DirectedStages.{m}}
  {C : DiagramChain.{m,m,m,m} S K} {book : Catalogue.{m,0} Nat K}
  (written : OrderedUnion.Written book) (cof : Cofibrations) {X Y : Diagram.{m,m,m} K}
  (source : book.UnionRows C X) (target : book.UnionRows C Y)

set_option hygiene false in
local notation "Global" => PrintedPrefixRoofs.wholeCategory written cof source target
set_option hygiene false in
local notation "Coherent" => PrintedPrefixRoofs.prefixCategory written cof source target
set_option hygiene false in
local notation "At(" n ")" => categoryAt (written.presentationAt n) cof
  (Catalogue.restrict n source) (Catalogue.restrict n target)

def select (depth : Nat) : Functor (Global) (At(depth)) where
  obj roof := ⟨roof.1,
    ⟨Catalogue.restrict depth roof.2.rows, (written.models_iff roof.2.rows).mp roof.2.full depth,
      Catalogue.restrictMap depth roof.2.left, Catalogue.restrictMap depth roof.2.right⟩⟩
  map arrow :=
    ⟨arrow.value, Catalogue.restrictMap depth arrow.carries, arrow.left, arrow.right,
      fun op row => arrow.leftRows (book.intoUnion op) row,
      fun op row => arrow.rightRows (book.intoUnion op) row⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def smaller {n k : Nat} (le : n ≤ k) : Functor (At(k)) (At(n)) where
  obj roof := ⟨roof.1,
    ⟨Catalogue.restrictAlong le roof.2.rows,
      ⟨written.full_along le roof.2.rows roof.2.full.1, written.rows_along le roof.2.rows roof.2.full.2⟩,
      Catalogue.restrictMapAlong le roof.2.left, Catalogue.restrictMapAlong le roof.2.right⟩⟩
  map arrow :=
    ⟨arrow.value, Catalogue.restrictMapAlong le arrow.carries, arrow.left, arrow.right,
      fun op row => arrow.leftRows (book.includeOperation le op) row,
      fun op row => arrow.rightRows (book.includeOperation le op) row⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem selects_coherent {n k : Nat} (le : n ≤ k) :
    (select written cof source target k).comp (smaller written cof source target le) =
      select written cof source target n := rfl

set_option hygiene false in
local notation "Read" => PrintedPrefixRoofs.restrictFunctor written cof source target
set_option hygiene false in
local notation "Glue" => PrintedPrefixRoofs.assembleFunctor written cof source target

def forgetCoherence (n : Nat) : Functor (Coherent) (At(n)) :=
  (Glue).comp (select written cof source target n)

theorem forget_coherent {n k : Nat} (le : n ≤ k) :
    (forgetCoherence written cof source target k).comp (smaller written cof source target le) =
      forgetCoherence written cof source target n :=
  congrArg ((Glue).comp) (selects_coherent written cof source target le)

/-- The compatible prefix path represents exactly a global path class,
    with its original two fixed endpoints, including the simplicial
    path relations and composition. -/
def readPath {first next : (Global).Obj} (path : Nerve.PathClass (Global) first next) :
    Nerve.PathClass (Coherent) ((Read).obj first) ((Read).obj next) :=
  Nerve.PathClass.map (Read) path

def gluePath {first next : (Global).Obj}
    (path : Nerve.PathClass (Coherent) ((Read).obj first) ((Read).obj next)) :
    Nerve.PathClass (Global) first next :=
  Nerve.PathClass.retag (PrintedPrefixRoofs.assemble_read written cof source target first)
    (PrintedPrefixRoofs.assemble_read written cof source target next) (Nerve.PathClass.map (Glue) path)

theorem glue_read_path {first next : (Global).Obj} (path : Nerve.PathClass (Global) first next) :
    gluePath written cof source target (readPath written cof source target path) = path :=
  Nerve.PathClass.map_inverse (Read) (Glue) (PrintedPrefixRoofs.assemble_restrict_functor written cof source target) path

theorem read_glue_path {first next : (Global).Obj}
    (path : Nerve.PathClass (Coherent) ((Read).obj first) ((Read).obj next)) :
    readPath written cof source target (gluePath written cof source target path) = path := by
  induction path using Quot.ind with
  | mk path =>
    change Quot.mk _ ((path.map (Glue)).retag _ _ |>.map (Read)) = Quot.mk _ path
    exact congrArg (Quot.mk _) ((Nerve.EdgePath.map_retag (Read)
      (PrintedPrefixRoofs.assemble_read written cof source target first)
      (PrintedPrefixRoofs.assemble_read written cof source target next) (path.map (Glue))).trans
      (Nerve.EdgePath.map_inverse (Glue) (Read)
        (PrintedPrefixRoofs.restrict_assemble_functor written cof source target) path))

/-- An assembled coherent path class restricts to exactly its
    compatible prefix class, with the actual finite endpoint roofs. -/
theorem stage_of_gluePath {first next : (Global).Obj}
    (path : Nerve.PathClass (Coherent) ((Read).obj first) ((Read).obj next)) (depth : Nat) :
    Nerve.PathClass.map (select written cof source target depth) (gluePath written cof source target path) =
    Nerve.PathClass.retag
      (congrArg (select written cof source target depth).obj
        (PrintedPrefixRoofs.assemble_read written cof source target first))
      (congrArg (select written cof source target depth).obj
        (PrintedPrefixRoofs.assemble_read written cof source target next))
      (Nerve.PathClass.map (forgetCoherence written cof source target depth) path) := by
  induction path using Quot.ind with
  | mk path =>
    refine congrArg (Quot.mk _) ?_
    exact (Nerve.EdgePath.map_retag _ _ _ _).trans
      (congrArg (Nerve.EdgePath.retag _ _) (Nerve.EdgePath.map_comp _ _ path))


/-- All literal finite restrictions together detect a strict
    refinement, including its selected rows and its underlying map. -/
theorem refinements_detected {a b : (Global).Obj} {first next : (Global).Hom a b}
    (same : ∀ n : Nat, (select written cof source target n).map first = (select written cof source target n).map next) :
    first = next := by
  rcases first with ⟨f, fRows, fLeft, fRight, fLeftRows, fRightRows⟩
  rcases next with ⟨g, gRows, gLeft, gRight, gLeftRows, gRightRows⟩
  have shared : f = g := congrArg MoveAt.value (same 0)
  subst g
  suffices agreed : fRows = gRows by
    cases agreed
    rfl
  cases fRows with
  | mk first firstInputs firstOutputs =>
    cases gRows with
    | mk next nextInputs nextOutputs =>
      have copied : @first = @next := by
        funext op row
        exact congrArg (fun move => move.carries.row (op := book.atBirth op) row) (same (book.birth op))
      cases copied
      rfl

end Ordered


namespace IndependentEquivalenceObstruction

open BoundSides (CubeSub Dimension)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

private def sort : SortCategory.{0,0} where
  Obj := Unit
  Hom _ _ := Unit
  id _ := ()
  thenDo _ _ := ()
  id_then _ := rfl
  then_id _ := rfl
  assoc _ _ _ := rfl

private def discrete : Presheaf.{0} where
  At _ := Nat
  restrict value _ := value
  identity _ := rfl
  compose _ _ _ := rfl
  congruent := by intros; rfl

private def points : Diagram.{0,0,0} sort where
  carrier _ := discrete
  arrow _ := Map.identityMap discrete
  identity _ := rfl
  compose _ _ _ := rfl

private def chain : DiagramChain.{0,0,0,0} DirectedStages.natural sort where
  stage _ := points
  advance _ := identity points
  identity _ := rfl
  compose _ _ _ := rfl

/-- The constructor born at depth (n) names a point, with no
    operands, guards or higher law obligations. -/
def namedPoints : Catalogue Nat sort where
  Root _ := PUnit
  declare _ _ := .decoded ⟨.empty, (), 0⟩

def presentation : OrderedUnion.Written namedPoints where
  domains _ := .empty
  introduced _ :=
    { IndexLaw := fun _ _ => PEmpty
      index := fun impossible => impossible.elim
      Cell := PEmpty
      cell := PEmpty.elim
      dimension := PEmpty.elim
      path := fun impossible => impossible.elim }

def namedRows (shift : Bool) : namedPoints.UnionRows chain points where
  Row _ := PUnit
  input _ no := no.elim
  output {op} _ := if shift then op.1.1+1 else op.1.1

theorem named_full (shift : Bool) :
    FullTarget (namedRows shift) (presentation.unionDomains.templates chain) ∧
      presentation.union.RowsCompute (namedRows shift) := by
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · intro _ _ _ _
      rfl
    · intro _ _ _
      exact ⟨PUnit.unit, fun no => no.elim⟩
    · intro _ _ none
      exact none.elim
  · intro i d rule
    cases rule with
    | index address => exact address.2.elim
    | endpoint address _ => exact address.2.elim

private def up (last point : Nat) : Nat :=
  if point ≤ last then point+1 else if point = last+1 then 0 else point

private def down (last point : Nat) : Nat :=
  if point = 0 then last+1 else if point ≤ last+1 then point-1 else point

private theorem down_up (last point : Nat) : down last (up last point) = point := by
  by_cases small : point ≤ last
  · have bound : point+1 ≤ last+1 := Nat.succ_le_succ small
    simp [up, down, small, bound]
  · by_cases equal : point = last+1
    · subst point
      simp [up, down]
    · have big : ¬ point ≤ last+1 := by omega
      have positive : point ≠ 0 := by omega
      simp [up, down, small, equal, big, positive]

private theorem up_down (last point : Nat) : up last (down last point) = point := by
  by_cases zero : point = 0
  · subst point
    simp [up, down]
  · by_cases small : point ≤ last+1
    · have prior : point-1 ≤ last := by omega
      simp [up, down, zero, small, prior]
      omega
    · have beyond : ¬ point ≤ last := by omega
      have different : point ≠ last+1 := by omega
      simp [up, down, zero, small, beyond, different]

private def rearrange (perm : Nat → Nat) : DiagramMap points points :=
  ⟨fun _ => ⟨perm, fun _ _ => rfl⟩, fun _ _ => rfl⟩

/-- Every finite restriction admits strict inverse maps preserving
    *all* its named points. The chosen cycle depends on the depth. -/
theorem finite_restrictions_iso (last : Nat) :
    ∃ forward backward : DiagramMap points points,
      Nonempty (DemandInterpretation.Map (Catalogue.restrict last (namedRows false))
        (Catalogue.restrict last (namedRows true)) forward) ∧
      Nonempty (DemandInterpretation.Map (Catalogue.restrict last (namedRows true))
        (Catalogue.restrict last (namedRows false)) backward) ∧
      composeMap forward backward = identity points ∧ composeMap backward forward = identity points := by
  refine ⟨rearrange (up last), rearrange (down last), ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨fun _ => PUnit.unit, fun _ no => no.elim, ?_⟩⟩
    intro op _
    exact (ite_eq_left op.1.property).symm
  · refine ⟨⟨fun _ => PUnit.unit, fun _ no => no.elim, ?_⟩⟩
    intro op _
    have small : op.1.val.1+1 ≤ last+1 := Nat.succ_le_succ op.1.property
    change op.1.val.1 = down last (op.1.val.1+1)
    simp [down, small]
  · apply DiagramMap.ext_components
    intro i d value
    exact down_up last value
  · apply DiagramMap.ext_components
    intro i d value
    exact up_down last value


local instance faceDecision (side : Bool) {d : Nat} (sub : CubeSub 1 d) :
    Decidable ((Extent.newest 0 side).holds sub) := Extent.newestDecidable side sub

private abbrev endFaces : Extent 1 := (Extent.newest 0 false).union (Extent.newest 0 true)

private def zeroSub (d : Nat) : CubeSub 0 d := Fin.elim0

private theorem unique_zero {d : Nat} (first next : CubeSub 0 d) : first = next :=
  funext fun name => name.elim0

private def endpoints {A : Presheaf.{0}} (first next : A.At 0) : Partial A endFaces := by
  refine ⟨fun {d} sub _ => if (Extent.newest 0 false).holds sub then A.restrict first (zeroSub d)
    else A.restrict next (zeroSub d), ?_, ?_⟩
  · intro d e sub further present _
    rcases present with zero | one
    · have late := (Extent.newest 0 false).stable zero further
      rw [ite_eq_left zero, ite_eq_left late, A.compose, unique_zero ((zeroSub d).thenDo further) (zeroSub e)]
    · have late := (Extent.newest 0 true).stable one further
      rw [ite_eq_right (fun zero => Extent.newest_disjoint sub zero one),
          ite_eq_right (fun zero => Extent.newest_disjoint (sub.thenDo further) zero late),
          A.compose, unique_zero ((zeroSub d).thenDo further) (zeroSub e)]
  · intro d sub further same _ _
    have agree := (Extent.newest 0 false).congruent same
    by_cases zero : (Extent.newest 0 false).holds sub
    · rw [ite_eq_left zero, ite_eq_left (agree.mp zero)]
    · rw [ite_eq_right zero, ite_eq_right (fun there => zero (agree.mpr there))]

private theorem endpoints_known {A : Presheaf.{0}} (first next : A.At 0) (side : Bool)
    (active : endFaces.holds (CubeSub.close (d := 0) side)) :
    (endpoints first next).value (CubeSub.close (d := 0) side) active = if side then next else first := by
  cases side
  · have firstSide : (Extent.newest 0 false).holds (CubeSub.close (d := 0) false) := by decide
    change (if (Extent.newest 0 false).holds (CubeSub.close (d := 0) false) then A.restrict first (zeroSub 0)
      else A.restrict next (zeroSub 0)) = first
    rw [ite_eq_left firstSide, unique_zero (zeroSub 0) CubeSub.identity, A.identity]
  · have lastSide : (Extent.newest 0 true).holds (CubeSub.close (d := 0) true) := by decide
    change (if (Extent.newest 0 false).holds (CubeSub.close (d := 0) true) then A.restrict first (zeroSub 0)
      else A.restrict next (zeroSub 0)) = next
    rw [ite_eq_right (fun zero => Extent.newest_disjoint _ zero lastSide),
      unique_zero (zeroSub 0) CubeSub.identity, A.identity]

/-- A discrete right value is constant on the vertices over a point
    of the certified left leg. Fill both actual endpoint faces. -/
private theorem fibreValue {A : Presheaf.{0}} {p : Map A discrete}
    (lifts : CubeLifting.HasFillers p Cofibrations.original) (q : Map A discrete)
    {first next : A.At 0} (same : p.apply first = p.apply next) :
    q.apply first = q.apply next := by
  let parameter : discrete.At 1 := p.apply (d := 0) first
  let boundary := endpoints first next
  have over : CubeLifting.OnCube p parameter boundary := by
    intro d sub active
    change p.apply (if (Extent.newest 0 false).holds sub then A.restrict first (zeroSub d)
      else A.restrict next (zeroSub d)) = p.apply (d := 0) first
    by_cases firstSide : (Extent.newest 0 false).holds sub
    · rw [ite_eq_left firstSide]
      exact (p.natural first _).symm
    · rw [ite_eq_right firstSide]
      exact (p.natural next _).symm.trans same.symm
  let allowed := Cofibrations.original.union (Extent.newest_allowed 0 false) (Extent.newest_allowed 0 true)
  let line := lifts endFaces allowed parameter boundary over
  have firstFace : endFaces.holds (CubeSub.close (d := 0) false) := Or.inl (by decide)
  have nextFace : endFaces.holds (CubeSub.close (d := 0) true) := Or.inr (by decide)
  have firstRead := congrArg q.apply ((line.agrees _ firstFace).trans (endpoints_known first next false firstFace))
  have nextRead := congrArg q.apply ((line.agrees _ nextFace).trans (endpoints_known first next true nextFace))
  exact firstRead.symm.trans (((q.natural line.value (CubeSub.close false)).symm.trans
    (q.natural line.value (CubeSub.close true))).trans nextRead)

private theorem emptyAbsent {d : Nat} (sub : CubeSub 0 d) :
    ¬ (Extent.formula (.bottom : Dimension 0)).holds sub := by
  intro visible
  have impossible := (Extent.formula_holds (.bottom : Dimension 0) sub).mp visible
  cases impossible

private def vacant (A : Presheaf.{0}) : Partial A (Extent.formula (.bottom : Dimension 0)) :=
  ⟨fun sub visible => (emptyAbsent sub visible).elim, fun sub _ visible _ => (emptyAbsent sub visible).elim,
    fun {_} {sub} {_} _ visible _ => (emptyAbsent sub visible).elim⟩

private def liftPoint {A : Presheaf.{0}} (p : Map A discrete)
    (lifts : CubeLifting.HasFillers p Cofibrations.original) (point : Nat) :
    {vertex : A.At 0 // p.apply vertex = point} :=
  let fill := lifts _ ⟨.bottom,rfl⟩ point (vacant A) (fun sub visible => (emptyAbsent sub visible).elim)
  ⟨fill.value,fill.over⟩



set_option hygiene false in
local notation "Roofs(" s "," t ")" => PrintedPrefixRoofs.Whole presentation Cofibrations.original
  (namedRows s) (namedRows t)
set_option hygiene false in
local notation "Category(" s "," t ")" => PrintedPrefixRoofs.wholeCategory presentation Cofibrations.original
  (namedRows s) (namedRows t)

private def readZero (roof : Roofs(true,true)) : Nat :=
  let lifted := liftPoint (roof.1.left.component ()) (roof.1.lifting ()) 0
  (roof.1.right.component ()).apply (d := 0) lifted.val

private theorem zero_invariant {first next : Roofs(true,true)}
    (move : (Category(true,true)).Hom first next) : readZero first = readZero next := by
  let earlier := liftPoint (first.1.left.component ()) (first.1.lifting ()) 0
  let later := liftPoint (next.1.left.component ()) (next.1.lifting ()) 0
  let landed := (move.value.component ()).apply earlier.val
  have passesLeft := congrArg (fun map : DiagramMap first.1.carrier points =>
    (map.component ()).apply earlier.val) move.left
  have passesRight := congrArg (fun map : DiagramMap first.1.carrier points =>
    (map.component ()).apply earlier.val) move.right
  have good : (next.1.left.component ()).apply landed = (next.1.left.component ()).apply later.val :=
    passesLeft.trans (earlier.property.trans later.property.symm)
  exact passesRight.symm.trans (fibreValue (next.1.lifting ()) (next.1.right.component ()) good)

private theorem zero_along : ∀ {first next : (Category(true,true)).Obj},
    Nerve.EdgePath (Category(true,true)) first next → readZero first = readZero next
  | _, _, .constant _ => rfl
  | _, _, .edge step => zero_invariant step
  | _, _, .backward step => (zero_invariant step).symm
  | _, _, .thenPath before after => (zero_along before).trans (zero_along after)

private theorem right_positive (roof : Roofs(false,true))
    (vertex : (roof.1.carrier.carrier ()).At 0) :
    0 < (show Nat from (roof.1.right.component ()).apply (d := 0) vertex) := by
  let n : Nat := (roof.1.left.component ()).apply (d := 0) vertex
  let op : namedPoints.signature.Operation := ⟨⟨n,PUnit.unit⟩,PUnit.unit⟩
  obtain ⟨row, _⟩ := roof.2.full.1.eligible (op := op) (fun no => no.elim) (fun no => no.elim)
  have left := roof.2.left.output row
  have right := roof.2.right.output row
  have eqLeft : (roof.1.left.component ()).apply vertex =
      (roof.1.left.component ()).apply (roof.2.rows.output row) := left
  have observed := (fibreValue (roof.1.lifting ()) (roof.1.right.component ()) eqLeft).trans right.symm
  exact Eq.mpr (congrArg (fun value : Nat => 0 < value) observed) (Nat.succ_pos n)

def successorComposite (back : Roofs(true,false)) (forward : Roofs(false,true)) : Roofs(true,true) :=
  ⟨_, Roof.compose back.2 forward.2 (named_full false).1.functional⟩

def shiftedIdentity : Roofs(true,true) :=
  ⟨⟨points,identity points,identity points,LeftLeg.identity points Cofibrations.original⟩,
    ⟨namedRows true,named_full true,
      ⟨id,fun _ _ => rfl,fun _ => rfl⟩,⟨id,fun _ _ => rfl,fun _ => rfl⟩⟩⟩

private theorem identity_zero : readZero shiftedIdentity = 0 :=
  (liftPoint (shiftedIdentity.1.left.component ()) (shiftedIdentity.1.lifting ()) 0).property

private theorem composite_positive (back : Roofs(true,false)) (forward : Roofs(false,true)) :
    0 < readZero (successorComposite back forward) :=
  let composite := successorComposite back forward
  let lifted := liftPoint (composite.1.left.component ()) (composite.1.lifting ()) 0
  right_positive forward
    (((DiagramPullback.right back.1.right forward.1.left).component ()).apply lifted.val)

/-- Even allowing arbitrary full apex models and arbitrary strict
    refinement zigzags, no pair of global roofs is inverse. Every
    finite prefix of these same two models has strict inverse maps. -/
theorem no_global_roof_inverse (forward : Roofs(false,true)) (back : Roofs(true,false)) :
    ¬ Nonempty (Nerve.EdgePath (Category(true,true)) (successorComposite back forward) shiftedIdentity) := by
  rintro ⟨path⟩
  have reads := (zero_along path).trans identity_zero
  exact (Nat.ne_of_gt (composite_positive back forward)) reads


private def readComponentZero : Nerve.Components (Category(true,true)) → Nat :=
  Quot.lift readZero (fun _ _ agreement =>
    match agreement with | ⟨path⟩ => zero_along path)

/-- The component quotient itself separates the attempted composite
    from the identity at the infinite union. -/
theorem no_global_component_inverse (forward : Roofs(false,true)) (back : Roofs(true,false)) :
    (Quot.mk _ (successorComposite back forward) : Nerve.Components (Category(true,true))) ≠
      Quot.mk _ shiftedIdentity := by
  intro same
  have observed := congrArg readComponentZero same
  exact (Nat.ne_of_gt (composite_positive back forward)) (observed.trans identity_zero)

end IndependentEquivalenceObstruction

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrintedRawCompiler.PrintedDependentChains.PrintedPrefixLimits.PrintedRoofPaths
