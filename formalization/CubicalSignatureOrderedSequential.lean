import CubicalSignatureOrderedAppend

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.OrderedUnion

open Signature LedgerIteration ScheduledTarget
open PresentationEquivalence

universe m u v

namespace Sequential

variable {Index : Type u} [order : StageOrder Index] {J : SortCategory.{max u m,max u m}}
  {S : DirectedStages.{max u m}} {C : DiagramChain.{max u m,max u m,max u m,max u m} S J}
  {catalogue : Catalogue Index J} (written : Written catalogue)

set_option hygiene false in
local notation "OriginalIndex" => (StageOrder.initial : Index)

/-- Changing which prefix supplies the seed leaves the relation and
    all earlier-to-later inclusions untouched. -/
abbrev orderAt (index : Index) : StageOrder Index :=
  { order with initial := index }

def writtenAt (index : Index) : @Written Index (orderAt index) J catalogue :=
  @Written.mk Index (orderAt index) J catalogue written.domains written.introduced

theorem presentationAt_eq (index n : Index) :
    @Written.presentationAt Index (orderAt index) J catalogue (writtenAt written index) n =
      written.presentationAt n := rfl

theorem union_eq (index : Index) :
    @Written.union Index (orderAt index) J catalogue (writtenAt written index) = written.union := rfl

noncomputable abbrev cutAt (index : Index) : @SeedCut Index (orderAt index) :=
  @SeedCut.mk Index (orderAt index) (fun _ => Classical.propDecidable _)

variable {X Y : Diagram.{max u m,max u m,max u m} J} (index : Index) (original : catalogue.AtRows C index X)

noncomputable abbrev freeFrom :=
  @OrderedUnion.Free Index (orderAt index) J S C catalogue (writtenAt written index) (cutAt index) X original

noncomputable abbrev rowsFrom : catalogue.UnionRows C (freeFrom written index original) :=
  @OrderedUnion.rows Index (orderAt index) J S C catalogue (writtenAt written index) (cutAt index) X original

noncomputable abbrev unitFrom : DiagramMap X (freeFrom written index original) :=
  @OrderedUnion.unit Index (orderAt index) J S C catalogue (writtenAt written index) (cutAt index) X original

noncomputable def unitRowsFrom :
    DemandInterpretation.Map original (Catalogue.restrict index (rowsFrom written index original)) (unitFrom written index original) :=
  @OrderedUnion.unitRows Index (orderAt index) J S C catalogue (writtenAt written index) (cutAt index) X original

theorem fullFrom : FullTarget (rowsFrom written index original) (written.unionDomains.templates C) :=
  @OrderedUnion.full Index (orderAt index) J S C catalogue (writtenAt written index) (cutAt index) X original

variable (typed : ∀ n, ConsequentLaws.Typed (C := C) (written.presentationAt n))

include typed in
theorem computesFrom : written.union.RowsCompute (rowsFrom written index original) :=
  @OrderedUnion.computes Index (orderAt index) J S C catalogue (writtenAt written index) (cutAt index) X original typed

include typed in
theorem initialFrom (target : catalogue.UnionRows C Y)
    (complete : FullTarget target (written.unionDomains.templates C)) (computes : written.union.RowsCompute target)
    (base : DiagramMap X Y) (carries : DemandInterpretation.Map original (Catalogue.restrict index target) base) :
    ∃ lift : DiagramMap (freeFrom written index original) Y,
      Nonempty (DemandInterpretation.Map (rowsFrom written index original) target lift) ∧
      composeMap (unitFrom written index original) lift = base ∧
      ∀ other, DemandInterpretation.Map (rowsFrom written index original) target other →
        composeMap (unitFrom written index original) other = base → other = lift :=
  @OrderedUnion.initial Index (orderAt index) J S C catalogue (writtenAt written index) (cutAt index) X Y original typed
    target complete computes base carries

section Successive

variable [oldCut : SeedCut Index] (oldRows : catalogue.AtRows C OriginalIndex X) (j : Index)

set_option hygiene false in
local notation "MidSeed" => Catalogue.restrict (C := C) j (seedRows (C := C) oldRows)
set_option hygiene false in
local notation "MidRows" => @PrefixFree.rowsAt.{m,u} Index order J S C catalogue written oldCut X oldRows j
set_option hygiene false in
local notation "MidFree" => @PrefixFree.freeAt.{m,u} Index order J S C catalogue written oldCut X oldRows j
set_option hygiene false in
local notation "MidUnit" => @PrefixFree.unitAt.{m,u} Index order J S C catalogue written oldCut X oldRows j

noncomputable abbrev successiveFree : Diagram.{max u m,max u m,max u m} J :=
  @freeFrom.{m,u} Index order J S C catalogue written (MidFree) j (MidRows)
noncomputable abbrev successiveRows : catalogue.UnionRows C (successiveFree written oldRows j) :=
  @rowsFrom.{m,u} Index order J S C catalogue written (MidFree) j (MidRows)

noncomputable def successiveUnit : DiagramMap X (successiveFree written oldRows j) :=
  composeMap (MidUnit) (@unitFrom.{m,u} Index order J S C catalogue written (MidFree) j (MidRows))

/-- The composite unit carries every originally assigned row into the
    restriction of the successive model at the actual initial prefix. -/
noncomputable def successiveUnitRows (later : OriginalIndex ≤ j) :
    DemandInterpretation.Map oldRows (Catalogue.restrict OriginalIndex (successiveRows written oldRows j))
      (successiveUnit written oldRows j) := by
  let first := Catalogue.restrictMapAlong later (RelativeModel.unitRows (written.presentationAt j) (MidSeed))
  let next := Catalogue.restrictMapAlong later (unitRowsFrom written j (MidRows))
  exact Eq.mp (congrArg (fun source => DemandInterpretation.Map source
    (Catalogue.restrict OriginalIndex (successiveRows written oldRows j)) (successiveUnit written oldRows j))
      (restrict_seedRows oldRows)) (composeRows first next)

theorem successive_full : FullTarget (successiveRows written oldRows j) (written.unionDomains.templates C) :=
  fullFrom written j (MidRows)

include typed in
theorem successive_computes : written.union.RowsCompute (successiveRows written oldRows j) :=
  computesFrom written j (MidRows) typed

include typed in
/-- Relative factorization for the successive completion. The target
    supplies its exact model at j by restriction from the union. -/
theorem successive_initial (target : catalogue.UnionRows C Y) (complete : FullTarget target (written.unionDomains.templates C))
    (computes : written.union.RowsCompute target) (base : DiagramMap X Y)
    (carries : DemandInterpretation.Map oldRows (Catalogue.restrict OriginalIndex target) base) :
    ∃ lift : DiagramMap (successiveFree written oldRows j) Y,
      Nonempty (DemandInterpretation.Map (successiveRows written oldRows j) target lift) ∧
      composeMap (successiveUnit written oldRows j) lift = base ∧
      ∀ other, DemandInterpretation.Map (successiveRows written oldRows j) target other →
        composeMap (successiveUnit written oldRows j) other = base → other = lift := by
  let targetAtJ := Catalogue.restrict j target
  let fullAtJ := written.full_at target complete j
  have computesAtJ : (written.presentationAt j).RowsCompute targetAtJ :=
    (written.rows_compute_iff target).mp computes j
  let givenAtJ : DemandInterpretation.Map (MidSeed) targetAtJ base :=
    Catalogue.restrictMap j (seedRowsMap (C := C) oldRows carries)
  let first := PrefixFree.factor written oldRows typed targetAtJ fullAtJ computesAtJ base givenAtJ
  obtain ⟨lift, ⟨moves⟩, agrees, unique⟩ := initialFrom written j (MidRows) typed target complete computes first.map first.strict
  refine ⟨lift, ⟨moves⟩, ?_, ?_⟩
  · exact (congrArg (composeMap (MidUnit)) agrees).trans first.agrees
  · intro other strict same
    let alternative : PrefixFree.Factor written oldRows j targetAtJ base :=
      ⟨composeMap (@unitFrom.{m,u} Index order J S C catalogue written (MidFree) j (MidRows)) other,
        composeRows (unitRowsFrom written j (MidRows)) (Catalogue.restrictMap j strict), same⟩
    have atPrefix := PrefixFree.factor_unique written oldRows typed targetAtJ fullAtJ computesAtJ base givenAtJ alternative
    exact unique _ strict atPrefix

private def identityDiagram {D : SortCategory.{v,v}} {Z : Diagram.{v,v,v} D} : DiagramMap Z Z where
  component i := Map.identityMap (Z.carrier i)
  commutes _ _ := rfl

private def identityRows {D : SortCategory.{v,v}} {Z : Diagram.{v,v,v} D} {sig : Signature D}
    {T : DirectedStages.{v}} {E : DiagramChain.{v,v,v,v} T D}
    (records : DemandInterpretation.{v,v,v,v,v,v,v,v,v} (sig.profile E) Z) :
    DemandInterpretation.Map records records identityDiagram where
  row row := row
  input _ _ := rfl
  output _ := rfl

private theorem composite_agrees {D : SortCategory.{v,v}} {Z A B : Diagram.{v,v,v} D}
    (left : DiagramMap Z A) (right : DiagramMap Z B) (forward : DiagramMap A B) (backward : DiagramMap B A)
    (first : composeMap left forward = right) (next : composeMap right backward = left) :
    composeMap left (composeMap forward backward) = left :=
  (congrArg (fun lift : DiagramMap Z B => composeMap lift backward) first).trans next

/-- Strict relative comparisons are maps of the actual union rows,
    with their underlying diagrams inverse over the original seed. -/
structure Comparison where
  toDirect : DiagramMap (successiveFree written oldRows j) (OrderedUnion.Free written oldRows)
  toSuccessive : DiagramMap (OrderedUnion.Free written oldRows) (successiveFree written oldRows j)
  directRows : DemandInterpretation.Map (successiveRows written oldRows j) (OrderedUnion.rows written oldRows) toDirect
  successiveRowsMap : DemandInterpretation.Map (OrderedUnion.rows written oldRows) (successiveRows written oldRows j) toSuccessive
  directUnit : composeMap (successiveUnit written oldRows j) toDirect = OrderedUnion.unit written oldRows
  successiveUnitEq : composeMap (OrderedUnion.unit written oldRows) toSuccessive = successiveUnit written oldRows j
  inverseOnSuccessive : composeMap toDirect toSuccessive = identityDiagram
  inverseOnDirect : composeMap toSuccessive toDirect = identityDiagram

include typed in
/-- Complete at a larger prefix and then in the union, or complete
    directly in the union. Both keep all the originally assigned rows. -/
theorem compare (later : OriginalIndex ≤ j) : Nonempty (Comparison written oldRows j) := by
  let direct := OrderedUnion.rows written oldRows
  let successive := successiveRows written oldRows j
  let directIn := OrderedUnion.unit written oldRows
  let successiveIn := successiveUnit written oldRows j
  let directOld := OrderedUnion.unitRows written oldRows
  let successiveOld := successiveUnitRows written oldRows j later
  have directFull := OrderedUnion.full written oldRows
  have directLaws : written.union.RowsCompute direct := OrderedUnion.computes written oldRows typed
  have complete := successive_full written oldRows j
  have computes : written.union.RowsCompute successive := successive_computes written typed oldRows j
  obtain ⟨forward, ⟨forwardRows⟩, forwardUnit, _⟩ :=
    successive_initial written typed oldRows j direct directFull directLaws directIn directOld
  obtain ⟨backward, ⟨backwardRows⟩, backwardUnit, _⟩ :=
    OrderedUnion.initial written oldRows typed successive complete computes successiveIn successiveOld
  refine ⟨⟨forward, backward, forwardRows, backwardRows, forwardUnit, backwardUnit, ?_, ?_⟩⟩
  · obtain ⟨_, _, _, unique⟩ := successive_initial written typed oldRows j successive complete computes successiveIn successiveOld
    have agrees := composite_agrees successiveIn directIn forward backward forwardUnit backwardUnit
    exact (unique _ (composeRows forwardRows backwardRows) agrees).trans (unique _ (identityRows successive) rfl).symm
  · obtain ⟨_, _, _, unique⟩ := OrderedUnion.initial written oldRows typed direct directFull directLaws directIn directOld
    have agrees := composite_agrees directIn successiveIn backward forward backwardUnit forwardUnit
    exact (unique _ (composeRows backwardRows forwardRows) agrees).trans (unique _ (identityRows direct) rfl).symm

include typed in
theorem Comparison.unique_maps (later : OriginalIndex ≤ j) (first next : Comparison written oldRows j) :
    first.toDirect = next.toDirect ∧ first.toSuccessive = next.toSuccessive := by
  obtain ⟨_, _, _, uniqueDirect⟩ := successive_initial written typed oldRows j (OrderedUnion.rows written oldRows)
    (OrderedUnion.full written oldRows) (OrderedUnion.computes written oldRows typed) (OrderedUnion.unit written oldRows)
    (OrderedUnion.unitRows written oldRows)
  obtain ⟨_, _, _, uniqueSuccessive⟩ := OrderedUnion.initial written oldRows typed (successiveRows written oldRows j)
    (successive_full written oldRows j) (successive_computes written typed oldRows j) (successiveUnit written oldRows j)
    (successiveUnitRows written oldRows j later)
  exact ⟨(uniqueDirect _ first.directRows first.directUnit).trans (uniqueDirect _ next.directRows next.directUnit).symm,
    (uniqueSuccessive _ first.successiveRowsMap first.successiveUnitEq).trans
      (uniqueSuccessive _ next.successiveRowsMap next.successiveUnitEq).symm⟩

/-- Comparing the successive model to the direct one recovers the
    canonical prefix comparison along the completion unit at j. -/
theorem Comparison.through_prefix (comparison : Comparison written oldRows j) :
    composeMap (unitFrom written j (MidRows)) comparison.toDirect =
      (PrefixFree.comparison (written := written) (original := oldRows) typed j).map := by
  let direct := OrderedUnion.rows written oldRows
  let intoDirect := OrderedUnion.unit written oldRows
  let alternative : PrefixFree.Factor written oldRows j (Catalogue.restrict j direct) intoDirect :=
    ⟨composeMap (unitFrom written j (MidRows)) comparison.toDirect,
      composeRows (unitRowsFrom written j (MidRows)) (Catalogue.restrictMap j comparison.directRows), comparison.directUnit⟩
  let proof := full_at_every_prefix written oldRows typed j
  let state := OrderedUnion.seed written oldRows
  let initialMap := ((written.union.lower C).canonicalTheory state).canonicalSeed state
  exact PrefixFree.factor_unique written oldRows typed _ proof.1 proof.2 intoDirect
    (Catalogue.restrictMap j initialMap.rows) alternative

/-- The comparison is compatible with preceding canonical prefix
    transitions on the underlying cubical diagrams. -/
theorem Comparison.through_earlier_prefix {k : Index} (le : k ≤ j) (comparison : Comparison written oldRows j) :
    composeMap (PrefixFree.transition (written := written) (original := oldRows) typed le).map
        (composeMap (unitFrom written j (MidRows)) comparison.toDirect) =
      (PrefixFree.comparison (written := written) (original := oldRows) typed k).map := by
  rw [Comparison.through_prefix written typed oldRows j comparison]
  exact PrefixFree.comparison_commutes typed le

section Threefold

variable (k : Index)

set_option hygiene false in
local notation "RebasedOrder" => @orderAt Index order j
set_option hygiene false in
local notation "RebasedCut" => @cutAt Index order j

noncomputable abbrev threefoldFree : Diagram.{max u m,max u m,max u m} J :=
  @successiveFree.{m,u} Index (orderAt j) J S C catalogue (writtenAt written j) (MidFree) (cutAt j) (MidRows) k

noncomputable abbrev threefoldRows : catalogue.UnionRows C (threefoldFree written oldRows j k) :=
  @successiveRows.{m,u} Index (orderAt j) J S C catalogue (writtenAt written j) (MidFree) (cutAt j) (MidRows) k

noncomputable def threefoldUnit : DiagramMap X (threefoldFree written oldRows j k) :=
  composeMap (MidUnit) (@successiveUnit.{m,u} Index (orderAt j) J S C catalogue
    (writtenAt written j) (MidFree) (cutAt j) (MidRows) k)

private theorem compose_inverse {D : SortCategory.{v,v}} {A B E : Diagram.{v,v,v} D}
    (f : DiagramMap A B) (g : DiagramMap B A) (up : DiagramMap B E) (down : DiagramMap E B)
    (inside : composeMap up down = identityDiagram) (outside : composeMap f g = identityDiagram) :
    composeMap (composeMap f up) (composeMap down g) = identityDiagram :=
  (congrArg (fun middle : DiagramMap B B => composeMap (composeMap f middle) g) inside).trans outside

private theorem compose_unit_agrees {D : SortCategory.{v,v}} {A B E X Y : Diagram.{v,v,v} D}
    (first : DiagramMap X Y) (next : DiagramMap Y A) (middle : DiagramMap Y B)
    (final : DiagramMap X E) (up : DiagramMap A B) (out : DiagramMap B E)
    (inside : composeMap next up = middle) (outside : composeMap (composeMap first middle) out = final) :
    composeMap (composeMap first next) (composeMap up out) = final :=
  (congrArg (fun map : DiagramMap Y B => composeMap (composeMap first map) out) inside).trans outside

private theorem compose_unit_back {D : SortCategory.{v,v}} {A B E X Y : Diagram.{v,v,v} D}
    (first : DiagramMap X Y) (next : DiagramMap Y A) (middle : DiagramMap Y B)
    (final : DiagramMap X E) (inward : DiagramMap E B) (down : DiagramMap B A)
    (outside : composeMap final inward = composeMap first middle) (inside : composeMap middle down = next) :
    composeMap final (composeMap inward down) = composeMap first next :=
  (congrArg (fun map : DiagramMap X B => composeMap map down) outside).trans
    (congrArg (composeMap first) inside)

include typed in
/-- Completing at two successive intermediate prefixes and then the
    union gives a strict comparison to direct completion over the
    original seed. Both prefixes are the actual restrictions. -/
theorem compare_threefold (first : OriginalIndex ≤ j) (next : j ≤ k) :
    ∃ forward : DiagramMap (threefoldFree written oldRows j k) (OrderedUnion.Free written oldRows),
    ∃ backward : DiagramMap (OrderedUnion.Free written oldRows) (threefoldFree written oldRows j k),
      Nonempty (DemandInterpretation.Map (threefoldRows written oldRows j k) (OrderedUnion.rows written oldRows) forward) ∧
      Nonempty (DemandInterpretation.Map (OrderedUnion.rows written oldRows) (threefoldRows written oldRows j k) backward) ∧
      composeMap (threefoldUnit written oldRows j k) forward = OrderedUnion.unit written oldRows ∧
      composeMap (OrderedUnion.unit written oldRows) backward = threefoldUnit written oldRows j k ∧
      composeMap forward backward = identityDiagram ∧ composeMap backward forward = identityDiagram := by
  obtain ⟨outer⟩ := compare written typed oldRows j first
  let source : @Written Index RebasedOrder J catalogue := @writtenAt Index order J catalogue written j
  have midTyped : ∀ n, ConsequentLaws.Typed (C := C) (@Written.presentationAt Index RebasedOrder J catalogue source n) := typed
  obtain ⟨inner⟩ := @compare.{m,u} Index RebasedOrder J S C catalogue source (MidFree) midTyped RebasedCut (MidRows) k next
  let toMiddle := @Comparison.toDirect.{m,u} Index RebasedOrder J S C catalogue source (MidFree) RebasedCut (MidRows) k inner
  let fromMiddle := @Comparison.toSuccessive.{m,u} Index RebasedOrder J S C catalogue source (MidFree) RebasedCut (MidRows) k inner
  let toMiddleRows := @Comparison.directRows.{m,u} Index RebasedOrder J S C catalogue source (MidFree) RebasedCut (MidRows) k inner
  let fromMiddleRows := @Comparison.successiveRowsMap.{m,u} Index RebasedOrder J S C catalogue source (MidFree) RebasedCut (MidRows) k inner
  let toMiddleUnit := @Comparison.directUnit.{m,u} Index RebasedOrder J S C catalogue source (MidFree) RebasedCut (MidRows) k inner
  let fromMiddleUnit := @Comparison.successiveUnitEq.{m,u} Index RebasedOrder J S C catalogue source (MidFree) RebasedCut (MidRows) k inner
  let innerInverse := @Comparison.inverseOnSuccessive.{m,u} Index RebasedOrder J S C catalogue source (MidFree) RebasedCut (MidRows) k inner
  let middleInverse := @Comparison.inverseOnDirect.{m,u} Index RebasedOrder J S C catalogue source (MidFree) RebasedCut (MidRows) k inner
  let out := @Comparison.toDirect.{m,u} Index order J S C catalogue written X oldCut oldRows j outer
  let back := @Comparison.toSuccessive.{m,u} Index order J S C catalogue written X oldCut oldRows j outer
  let forward := composeMap toMiddle out
  let backward := composeMap back fromMiddle
  let seedMap := @successiveUnit.{m,u} Index (orderAt j) J S C catalogue (writtenAt written j) (MidFree) (cutAt j) (MidRows) k
  refine ⟨forward, backward, ⟨composeRows toMiddleRows outer.directRows⟩,
    ⟨composeRows outer.successiveRowsMap fromMiddleRows⟩, ?_, ?_, ?_, ?_⟩
  · exact compose_unit_agrees (MidUnit) seedMap (unitFrom written j (MidRows))
      (OrderedUnion.unit written oldRows) toMiddle outer.toDirect toMiddleUnit outer.directUnit
  · exact compose_unit_back (MidUnit) seedMap (unitFrom written j (MidRows))
      (OrderedUnion.unit written oldRows) outer.toSuccessive fromMiddle outer.successiveUnitEq fromMiddleUnit
  · exact compose_inverse toMiddle fromMiddle outer.toDirect outer.toSuccessive
      outer.inverseOnSuccessive innerInverse
  · exact compose_inverse outer.toSuccessive outer.toDirect fromMiddle toMiddle
      middleInverse outer.inverseOnDirect

end Threefold

end Successive

end Sequential

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.OrderedUnion
