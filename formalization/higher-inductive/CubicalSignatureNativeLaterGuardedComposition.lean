import CubicalSignatureNativeLaterGuardedCoherence

namespace NatCubical.Glue.Sections.SignatureNativeLaterGuardedComposition

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Object Move Signature Algebra Preserves)
open SignatureNativeLaterGuardedCompletion (Extension)
open SignatureNativeLaterGuardedCoherence
  (Choices projection read name read_guard read_old
    sourceChoice targetChoice compare compare_end compare_restrict)
open SignatureNativePrefixRelativeMapSpaces (Space restrict)
open SignatureNativeRecursiveAlgebraMapSpaces (post)
open SignatureNativePrefixLoopPairLifting (LiftsMonos)
open SignatureNativeGuardedCellCorners (onePoint)

universe u

noncomputable section

variable {A : Context.{u}} {theory : Signature A} {X Y Z : Object A}
  {old middle last : Algebra theory} (unit : Move old.carrier X)
  (first : Move X Y) (next : Move Y Z)

/-- Postcomposition keeps the exact original union request. -/
def postChoices : Map (Choices old unit first) (Choices old unit (first.thenDo next)) where
  apply {rank} choice := by
    refine name old unit (first.thenDo next) ((post next).apply (read old unit first choice)) (Subtype.ext ?_)
    apply Map.equal_of_apply_eq
    intro d point
    exact congrArg next.val.apply (congrArg (fun cube => cube.val.apply point) choice.property)
  natural _ _ := Subtype.ext (Prod.ext rfl (Subtype.ext rfl))

variable (midUnit : Move middle.carrier Y) (previous : Move old.carrier middle.carrier)
  (strict : Preserves theory old middle previous)
  (firstSquare : unit.thenDo first = previous.thenDo midUnit)

private theorem pre_guard {rank d : Nat} (choice : (Choices middle midUnit next).At rank)
    (point : (theory.guard.obj X).total.At d) (clock : (representable rank).At d) :
    (read middle midUnit next choice).val.apply
        ((theory.input.map first).val.apply ((theory.includeGuard X).val.apply point), clock) =
      next.val.apply (first.val.apply ((theory.boundary X).val.apply point)) :=
  (congrArg (fun value => (read middle midUnit next choice).val.apply (value, clock))
    (congrArg (fun map => map.apply point) (theory.guard_natural first).symm)).trans
    ((read_guard middle midUnit next choice ((theory.guard.map first).val.apply point) clock).trans
      (congrArg next.val.apply (congrArg (fun map => map.apply point) (theory.boundary_natural first))))

include strict firstSquare in
private theorem pre_old {rank d : Nat} (choice : (Choices middle midUnit next).At rank)
    (point : (theory.input.obj old.carrier).total.At d) (clock : (representable rank).At d) :
    (read middle midUnit next choice).val.apply
        ((theory.input.map first).val.apply ((theory.input.map unit).val.apply point), clock) =
      next.val.apply (first.val.apply (unit.val.apply (old.operation.val.apply point))) := by
  have inputs : (theory.input.map unit).val.thenMap (theory.input.map first).val =
      (theory.input.map previous).val.thenMap (theory.input.map midUnit).val :=
    (theory.input.map_comp_val unit first).symm.trans
      ((congrArg (fun move => (theory.input.map move).val) firstSquare).trans (theory.input.map_comp_val previous midUnit))
  have computed : middle.operation.val.apply ((theory.input.map previous).val.apply point) =
      previous.val.apply (old.operation.val.apply point) :=
    congrArg (fun map => map.apply point) strict.symm
  have original : midUnit.val.apply (previous.val.apply (old.operation.val.apply point)) =
      first.val.apply (unit.val.apply (old.operation.val.apply point)) :=
    congrArg (fun move : Move old.carrier Y => move.val.apply (old.operation.val.apply point)) firstSquare.symm
  exact (congrArg (fun value => (read middle midUnit next choice).val.apply (value, clock))
    (congrArg (fun map => map.apply point) inputs)).trans
    ((read_old middle midUnit next choice ((theory.input.map previous).val.apply point) clock).trans
      ((congrArg (fun value => next.val.apply (midUnit.val.apply value)) computed).trans
        (congrArg next.val.apply original)))

/-- Precomposition transports the new arity by its actual action on
    the whole first arrow. The old strict action and unit square
    guarantee that the old inputs have the same prescribed values. -/
def preChoices : Map (Choices middle midUnit next) (Choices old unit (first.thenDo next)) where
  apply {rank} choice := by
    let cube := (restrict (theory.input.obj X).project Z.project (theory.input.obj Y).project
      (theory.input.map first).val (theory.input.map first).property).apply (read middle midUnit next choice)
    refine name old unit (first.thenDo next) cube (Subtype.ext ?_)
    apply Map.equal_of_apply_eq
    rintro d ⟨site, clock⟩
    induction site using Quot.ind with
    | mk site =>
      cases site with
      | inl point => exact pre_guard first next midUnit choice point clock
      | inr point => exact pre_old unit first next midUnit previous strict firstSquare choice point clock
  natural _ _ := Subtype.ext (Prod.ext rfl (Subtype.ext rfl))


section Square

open SquareAxes (closeJ)
open SignatureNativePrefixCodeLineEmptyArity (emptyContext)
open SignatureNativePrefixTestEndpointCorner (relativeEnds_liftsMonos)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths (paths)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPathFibration
  (relativeEnds relativeEndsMap RelativeEnds)

variable {S : Context.{u}} (over : Map S onePoint.{u+1})

/-- Four whole, compatible edges with arbitrary exterior parameter rank. -/
structure Edges where
  k : (rank : Nat) → Bool → S.At (rank+1)
  j : (rank : Nat) → Bool → S.At (rank+1)
  k_restrict : ∀ {rank smaller} (sub : CubeSub rank smaller) side,
    S.restrict (k rank side) sub.lift = k smaller side
  j_restrict : ∀ {rank smaller} (sub : CubeSub rank smaller) side,
    S.restrict (j rank side) sub.lift = j smaller side
  corner : ∀ rank kSide jSide,
    S.restrict (k rank kSide) (CubeSub.close jSide) = S.restrict (j rank jSide) (CubeSub.close kSide)

variable (edges : Edges (S := S))

private def cornerRequest : Map onePoint.{u+1} (relativeEnds (relativeEndsMap over)) where
  apply {rank} _ := {
    named := ⟨PUnit.unit, edges.k rank, fun _ => by
      change over.apply _ = PUnit.unit
      cases over.apply (edges.k rank _)
      rfl⟩
    point := edges.j rank
    atEnd side := RelativeEnds.ext _ (by cases over.apply (edges.j rank side); rfl)
      (funext fun kSide => (edges.corner rank kSide side).symm) }
  natural _ sub := RelativeEnds.ext _ (RelativeEnds.ext _ rfl (funext (edges.k_restrict sub)))
    (funext (edges.j_restrict sub))

private theorem square_exists (lifts : LiftsMonos (relativeEndsMap (relativeEndsMap over))) :
    ∃ square : Map onePoint.{u+1} (paths (paths S)),
      square.thenMap (relativeEndsMap (relativeEndsMap over)) = cornerRequest over edges := by
  let absent (T : Context.{u}) : Map emptyContext T :=
    ⟨fun point => point.elim, fun point _ => point.elim⟩
  obtain ⟨whole, _, faces⟩ := lifts (absent _) (fun _ point => point.elim) (absent _)
    (cornerRequest over edges) (Map.equal_of_apply_eq fun point => point.elim)
  exact ⟨whole, faces⟩

private theorem twice (lifts : LiftsMonos over) :
    LiftsMonos (relativeEndsMap (relativeEndsMap over)) :=
  fun border mono specified goal same =>
    relativeEnds_liftsMonos _ (fun border mono specified goal same =>
      relativeEnds_liftsMonos _ lifts border mono specified goal same) border mono specified goal same

/-- Apply the relative endpoint lifting law twice, giving a simultaneous
    square on all exterior probes with all four original faces. -/
def fillSquare (lifts : LiftsMonos over) : Map onePoint.{u+1} (paths (paths S)) :=
  Classical.choose (square_exists over edges (twice over lifts))

private theorem fillSquare_exact (lifts : LiftsMonos over) :
    (fillSquare over edges lifts).thenMap (relativeEndsMap (relativeEndsMap over)) = cornerRequest over edges :=
  Classical.choose_spec (square_exists over edges (twice over lifts))

theorem fillSquare_k (lifts : LiftsMonos over) (rank : Nat) (side : Bool) :
    S.restrict ((fillSquare over edges lifts).apply (d := rank) PUnit.unit) (CubeSub.close side) =
      edges.k rank side :=
  congrArg (fun map => (map.apply (d := rank) PUnit.unit).named.point side) (fillSquare_exact over edges lifts)

theorem fillSquare_j (lifts : LiftsMonos over) (rank : Nat) (side : Bool) :
    S.restrict ((fillSquare over edges lifts).apply (d := rank) PUnit.unit) (closeJ rank side) =
      edges.j rank side :=
  congrArg (fun map => (map.apply (d := rank) PUnit.unit).point side) (fillSquare_exact over edges lifts)

theorem fillSquare_restrict (lifts : LiftsMonos over) {rank smaller : Nat} (sub : CubeSub rank smaller) :
    S.restrict ((fillSquare over edges lifts).apply (d := rank) PUnit.unit) sub.lift.lift =
      (fillSquare over edges lifts).apply (d := smaller) PUnit.unit :=
  (fillSquare over edges lifts).natural PUnit.unit sub

end Square

variable (lastUnit : Move last.carrier Z) (following : Move middle.carrier last.carrier)
  (nextStrict : Preserves theory middle last following)
  (nextSquare : midUnit.thenDo next = following.thenDo lastUnit)

include strict nextStrict in
theorem preserves_comp : Preserves theory old last (previous.thenDo following) := by
  change old.operation.val.thenMap (previous.val.thenMap following.val) =
    (theory.input.map (previous.thenDo following)).val.thenMap last.operation.val
  exact (congrArg (fun map => map.thenMap following.val) strict).trans
    ((congrArg (theory.input.map previous).val.thenMap nextStrict).trans
      (congrArg (fun map => map.thenMap last.operation.val) (theory.input.map_comp_val previous following).symm))

include firstSquare nextSquare in
theorem unit_comp :
    unit.thenDo (first.thenDo next) = (previous.thenDo following).thenDo lastUnit :=
  (congrArg (fun move => move.thenDo next) firstSquare).trans (congrArg previous.thenDo nextSquare)


variable (source : Extension old unit) (middleExtension : Extension middle midUnit)
  (target : Extension last lastUnit)
  (liftsFirst : LiftsMonos (projection old unit first))
  (liftsNext : LiftsMonos (projection middle midUnit next))
  (liftsComp : LiftsMonos (projection old unit (first.thenDo next)))

local notation "Result" => Choices old unit (first.thenDo next)
local notation "Post" => postChoices unit first next
local notation "Pre" => preChoices unit first next midUnit previous strict firstSquare
local notation "firstComparison" => compare old unit first midUnit previous strict firstSquare liftsFirst source middleExtension
local notation "nextComparison" => compare middle midUnit next lastUnit following nextStrict nextSquare liftsNext middleExtension target
local notation "directComparison" => compare old unit (first.thenDo next) lastUnit (previous.thenDo following)
  (preserves_comp previous strict following nextStrict) (unit_comp unit first next midUnit previous firstSquare lastUnit following nextSquare)
  liftsComp source target

/-- The bottom and right edges are the two actual successive comparisons
    moved into the composite fibre. The top is the direct comparison. -/
def comparisonEdges : Edges (S := Result) := by
  refine ⟨fun rank side => if side then directComparison rank else (Post).apply (firstComparison rank),
    fun rank side => if side then (Pre).apply (nextComparison rank)
      else sourceChoice old unit (first.thenDo next) source (rank+1), ?_, ?_, ?_⟩
  · intro rank smaller sub side
    cases side
    · exact ((Post).natural _ sub.lift).trans (congrArg (Post).apply (compare_restrict _ _ _ _ _ _ _ liftsFirst _ _ sub))
    · exact compare_restrict _ _ _ _ _ _ _ liftsComp _ _ sub
  · intro rank smaller sub side
    cases side
    · exact Subtype.ext (Prod.ext rfl (Subtype.ext rfl))
    · exact ((Pre).natural _ sub.lift).trans (congrArg (Pre).apply (compare_restrict _ _ _ _ _ _ _ liftsNext _ _ sub))
  · intro rank kSide jSide
    cases kSide <;> cases jSide
    · change (Result).restrict ((Post).apply (firstComparison rank)) (CubeSub.close false) =
        (Result).restrict (sourceChoice old unit (first.thenDo next) source (rank+1)) (CubeSub.close false)
      rw [(Post).natural, compare_end]
      rfl
    · change (Result).restrict ((Post).apply (firstComparison rank)) (CubeSub.close true) =
        (Result).restrict ((Pre).apply (nextComparison rank)) (CubeSub.close false)
      rw [(Post).natural, (Pre).natural, compare_end, compare_end]
      rfl
    · change (Result).restrict (directComparison rank) (CubeSub.close false) =
        (Result).restrict (sourceChoice old unit (first.thenDo next) source (rank+1)) (CubeSub.close true)
      rw [compare_end]
      exact Subtype.ext (Prod.ext rfl (Subtype.ext rfl))
    · change (Result).restrict (directComparison rank) (CubeSub.close true) =
        (Result).restrict ((Pre).apply (nextComparison rank)) (CubeSub.close true)
      rw [(Pre).natural, compare_end, compare_end]
      apply Subtype.ext
      refine Prod.ext ?_ ?_
      · rfl
      apply Subtype.ext
      exact congrArg (fun map => (SignatureAlgebraMapCubes.forget (theory.input.obj X).total rank).thenMap
        (map.thenMap target.operation.val)) (theory.input.map_comp_val first next)

local notation "boundary" => comparisonEdges unit first next midUnit previous strict firstSquare
  lastUnit following nextStrict nextSquare source middleExtension target liftsFirst liftsNext liftsComp

/-- A natural filled comparison triangle, presented as a square with
    a constant source edge. Since it lies in the literal composite
    fibre it fixes the original input and guard on every cube. -/
def composition (rank : Nat) : (Result).At ((rank+1)+1) :=
  (fillSquare (projection old unit (first.thenDo next)) boundary liftsComp).apply (d := rank) PUnit.unit

local notation "whole" => composition unit first next midUnit previous strict firstSquare
  lastUnit following nextStrict nextSquare source middleExtension target liftsFirst liftsNext liftsComp

theorem composition_k (rank : Nat) (side : Bool) :
    (Result).restrict (whole rank) (CubeSub.close side) =
      if side then directComparison rank else (Post).apply (firstComparison rank) :=
  fillSquare_k _ _ _ _ _

theorem composition_j (rank : Nat) (side : Bool) :
    (Result).restrict (whole rank) (SquareAxes.closeJ rank side) =
      if side then (Pre).apply (nextComparison rank) else sourceChoice old unit (first.thenDo next) source (rank+1) :=
  fillSquare_j _ _ _ _ _

theorem composition_restrict {rank smaller : Nat} (sub : CubeSub rank smaller) :
    (Result).restrict (whole rank) sub.lift.lift = whole smaller :=
  fillSquare_restrict _ _ _ sub


section Native

open SignatureNativeLaterGuardedCompletion (completed completionUnit)
open SignatureNativeLaterGuardedCoherence
  (completedForward completedForward_seed completed_choices_lift compare_completed)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativePrefixSliceTestHomotopies (Laws)
open SignatureNativePrefixTestArities (Tests)
open SignatureNativePrefixTestEndpointCorner (TestLifting)
open SignatureNativePrefixAttachmentTestMaps (CartesianUnion)
open SignatureNativeGuardRelativeAlgebraMaps (GuardedAction)

variable (base : Small.{u} A) (sourceSize : Small.{u} old.carrier.total)
  (middleSize : Small.{u} middle.carrier.total) (lastSize : Small.{u} last.carrier.total)

theorem completedForward_comp :
    completedForward old (previous.thenDo following) base sourceSize lastSize =
      (completedForward old previous base sourceSize middleSize).thenDo
        (completedForward middle following base middleSize lastSize) := by
  let sourceMap : FamilyMap old.carrier.project middle.carrier.project (Map.identityMap A) :=
    ⟨previous.val, fun point => congrArg (fun map => map.apply point) previous.property⟩
  let targetMap : FamilyMap middle.carrier.project last.carrier.project (Map.identityMap A) :=
    ⟨following.val, fun point => congrArg (fun map => map.apply point) following.property⟩
  exact Subtype.ext (congrArg FamilyMap.value
    (SignatureNativeSmallKanForward.forward_comp base sourceSize base middleSize sourceMap base lastSize targetMap))

local notation "uSource" => completionUnit old base sourceSize
local notation "uMiddle" => completionUnit middle base middleSize
local notation "uLast" => completionUnit last base lastSize
local notation "f" => completedForward old previous base sourceSize middleSize
local notation "g" => completedForward middle following base middleSize lastSize
local notation "fExact" => completedForward_seed old previous base sourceSize middleSize
local notation "gExact" => completedForward_seed middle following base middleSize lastSize

variable {test : Tests.{u}} (homotopies : Laws test)
  (attachments : SignatureNativePrefixRecursiveCellAcyclic.Laws test.weak)
  (lifting : TestLifting test) (cartesian : CartesianUnion test)
  (action : GuardedAction theory)
  (sourceKan : Kan Cofibrations.original old.carrier.project)
  (middleKan : Kan Cofibrations.original middle.carrier.project)
  (middleFib : test.relative (completed middle base middleSize).project)
  (lastFib : test.relative (completed last base lastSize).project)
  (oldExtension : Extension old (completionUnit old base sourceSize))
  (midExtension : Extension middle (completionUnit middle base middleSize))
  (lastExtension : Extension last (completionUnit last base lastSize))

local notation "liftF" => completed_choices_lift old base sourceSize homotopies attachments lifting cartesian action sourceKan middleFib f
local notation "liftG" => completed_choices_lift middle base middleSize homotopies attachments lifting cartesian action middleKan lastFib g
local notation "liftComp" => completed_choices_lift old base sourceSize homotopies attachments lifting cartesian action sourceKan lastFib (Move.thenDo f g)

/-- The successive and direct comparisons for the actual canonical
    small completions bound one coherent square at every exterior rank. -/
def completedComposition (rank : Nat) : (Choices old uSource (Move.thenDo f g)).At ((rank+1)+1) :=
  composition uSource f g uMiddle previous strict fExact uLast following nextStrict gExact
    oldExtension midExtension lastExtension liftF liftG liftComp rank

local notation "coherent" => completedComposition previous strict following nextStrict base sourceSize middleSize lastSize
  homotopies attachments lifting cartesian action sourceKan middleKan middleFib lastFib oldExtension midExtension lastExtension

theorem completedComposition_restrict {rank smaller : Nat} (sub : CubeSub rank smaller) :
    (Choices old uSource (Move.thenDo f g)).restrict (coherent rank) sub.lift.lift = coherent smaller :=
  composition_restrict uSource f g uMiddle previous strict fExact uLast following nextStrict gExact
    oldExtension midExtension lastExtension liftF liftG liftComp sub

theorem completedComposition_first (rank : Nat) :
    (Choices old uSource (Move.thenDo f g)).restrict (coherent rank) (CubeSub.close false) =
      (postChoices uSource f g).apply (compare_completed old previous strict base sourceSize middleSize
        homotopies attachments lifting cartesian action sourceKan middleFib oldExtension midExtension rank) :=
  composition_k uSource f g uMiddle previous strict fExact uLast following nextStrict gExact
    oldExtension midExtension lastExtension liftF liftG liftComp rank false

theorem completedComposition_next (rank : Nat) :
    (Choices old uSource (Move.thenDo f g)).restrict (coherent rank) (SquareAxes.closeJ rank true) =
      (preChoices uSource f g uMiddle previous strict fExact).apply
        (compare_completed middle following nextStrict base middleSize lastSize
          homotopies attachments lifting cartesian action middleKan lastFib midExtension lastExtension rank) :=
  composition_j uSource f g uMiddle previous strict fExact uLast following nextStrict gExact
    oldExtension midExtension lastExtension liftF liftG liftComp rank true

private theorem compare_congr {D E : Object A} {first next : Move D E}
    (same : first = next) (u : Move old.carrier D) (u' : Move last.carrier E)
    (moved : Move old.carrier last.carrier) (works : Preserves theory old last moved)
    (firstSquare : u.thenDo first = moved.thenDo u') (nextSquare : u.thenDo next = moved.thenDo u')
    (firstLift : LiftsMonos (projection old u first)) (nextLift : LiftsMonos (projection old u next))
    (oldOp : Extension old u) (newOp : Extension last u') (rank : Nat) :
    HEq (compare old u first u' moved works firstSquare firstLift oldOp newOp rank)
      (compare old u next u' moved works nextSquare nextLift oldOp newOp rank) := by
  subst next
  rfl

theorem completedComposition_direct (rank : Nat) :
    HEq ((Choices old uSource (Move.thenDo f g)).restrict (coherent rank) (CubeSub.close true))
      (compare_completed old (previous.thenDo following) (preserves_comp previous strict following nextStrict)
        base sourceSize lastSize homotopies attachments lifting cartesian action sourceKan lastFib
        oldExtension lastExtension rank) :=
  (heq_of_eq (composition_k uSource f g uMiddle previous strict fExact uLast following nextStrict gExact
    oldExtension midExtension lastExtension liftF liftG liftComp rank true)).trans
    (compare_congr (completedForward_comp previous following base sourceSize middleSize lastSize).symm
      uSource uLast (previous.thenDo following) (preserves_comp previous strict following nextStrict)
      (unit_comp uSource f g uMiddle previous fExact uLast following gExact)
      (completedForward_seed old (previous.thenDo following) base sourceSize lastSize)
      liftComp (completed_choices_lift old base sourceSize homotopies attachments lifting cartesian action sourceKan lastFib
        (completedForward old (previous.thenDo following) base sourceSize lastSize)) oldExtension lastExtension rank)

end Native
end
end NatCubical.Glue.Sections.SignatureNativeLaterGuardedComposition
