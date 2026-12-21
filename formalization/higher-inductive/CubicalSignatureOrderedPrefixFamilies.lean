import CubicalSignatureOrderedFiniteSequential

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.OrderedUnion

open Signature LedgerIteration ScheduledTarget PresentationEquivalence

universe m u v

namespace PrefixFamilies

variable {Index : Type u} [order : StageOrder Index] [SeedCut Index]
  {J : SortCategory.{max u m,max u m}} {S : DirectedStages.{max u m}}
  {C : DiagramChain.{max u m,max u m,max u m,max u m} S J}
  {catalogue : Catalogue Index J} {X : Diagram.{max u m,max u m,max u m} J}
  (written : Written catalogue) (original : catalogue.AtRows C (StageOrder.initial : Index) X)

open FiniteSequential (Prefix UnionModel)

private def identity {D : SortCategory.{v,v}} {Y : Diagram.{v,v,v} D} : DiagramMap Y Y where
  component n := Map.identityMap (Y.carrier n)
  commutes _ _ := rfl

private def identityRows {D : SortCategory.{v,v}} {Y : Diagram.{v,v,v} D}
    {sig : Signature D} {T : DirectedStages.{v}} {E : DiagramChain.{v,v,v,v} T D}
    (records : DemandInterpretation.{v,v,v,v,v,v,v,v,v} (sig.profile E) Y) :
    DemandInterpretation.Map records records identity where
  row record := record
  input _ _ := rfl
  output _ := rfl

/-- A full model at each prefix with possibly different carriers. An arrow
    acts strictly on the earlier rows inside the later model. Coherence
    and the seed triangles are equalities of the underlying diagram maps. -/
structure Family where
  model : (n : Index) → Prefix (C := C) (catalogue := catalogue) n
  full : ∀ n, FullTarget (model n).rows ((written.prefixDomains n).templates C)
  computes : ∀ n, (written.presentationAt n).RowsCompute (model n).rows
  arrow : ∀ {n k}, (le : n ≤ k) → (model n).Over le (model k)
  arrow_identity : ∀ n, (arrow (StageOrder.refl n)).map = identity
  arrow_comp : ∀ {n k l} (first : n ≤ k) (next : k ≤ l),
    composeMap (arrow first).map (arrow next).map = (arrow (StageOrder.trans first next)).map
  unit : ∀ n, DiagramMap X (model n).carrier
  carries : ∀ n, DemandInterpretation.Map (Catalogue.restrict n (seedRows original)) (model n).rows (unit n)
  unit_natural : ∀ {n k} (le : n ≤ k), composeMap (unit n) (arrow le).map = unit k

namespace Family

variable {written original}

/-- Families are compared by natural diagram maps equipped with strict
    row-preservation at every prefix. The witnesses can be chosen independently. -/
structure Hom (source target : Family written original) where
  map : ∀ n, DiagramMap (source.model n).carrier (target.model n).carrier
  strict : ∀ n, Nonempty (DemandInterpretation.Map (source.model n).rows (target.model n).rows (map n))
  agrees : ∀ n, composeMap (source.unit n) (map n) = target.unit n
  natural : ∀ {n k} (le : n ≤ k),
    composeMap (source.arrow le).map (map k) = composeMap (map n) (target.arrow le).map

namespace Hom

theorem ext {source target : Family written original} {left right : Hom source target}
    (equal : ∀ n, left.map n = right.map n) : left = right := by
  cases left with
  | mk l ls la ln =>
    cases right with
    | mk r rs ra rn =>
      dsimp only at equal
      cases funext equal
      rfl

def id (source : Family written original) : Hom source source :=
  ⟨fun _ => identity, fun n => ⟨identityRows (source.model n).rows⟩, fun _ => rfl, fun _ => rfl⟩

def comp {source middle target : Family written original} (left : Hom source middle) (right : Hom middle target) :
    Hom source target where
  map n := composeMap (left.map n) (right.map n)
  strict n := by
    obtain ⟨first⟩ := left.strict n
    obtain ⟨next⟩ := right.strict n
    exact ⟨composeRows first next⟩
  agrees n := (congrArg (fun map => composeMap map (right.map n)) (left.agrees n)).trans (right.agrees n)
  natural le := by
    have first := congrArg (fun map => composeMap map (right.map _)) (left.natural le)
    have next := congrArg (composeMap (left.map _)) (right.natural le)
    exact first.trans next

theorem comp_id {source target : Family written original} (map : Hom source target) :
    map.comp (id target) = map := ext (fun _ => rfl)

theorem id_comp {source target : Family written original} (map : Hom source target) :
    (id source).comp map = map := ext (fun _ => rfl)

theorem comp_assoc {source first next target : Family written original} (a : Hom source first)
    (b : Hom first next) (c : Hom next target) : (a.comp b).comp c = a.comp (b.comp c) :=
  ext (fun _ => rfl)

end Hom

end Family

variable (typed : ∀ n, ConsequentLaws.Typed (C := C) (written.presentationAt n))

private noncomputable def atPrefix (n : Index) : Prefix (C := C) (catalogue := catalogue) n :=
  ⟨PrefixFree.freeAt written original n, PrefixFree.rowsAt written original n⟩

private theorem atPrefix_full (n : Index) :
    FullTarget (atPrefix written original n).rows ((written.prefixDomains n).templates C) :=
  RelativeModel.full (written.presentationAt n) (Catalogue.restrict n (seedRows original))

include typed in
private theorem atPrefix_computes (n : Index) :
    (written.presentationAt n).RowsCompute (atPrefix written original n).rows :=
  RelativeModel.computes (written.presentationAt n) (Catalogue.restrict n (seedRows original)) (typed n)

private noncomputable def prefixArrow {n k : Index} (le : n ≤ k) :
    (atPrefix written original n).Over le (atPrefix written original k) :=
  let lift := PrefixFree.transition (written := written) (original := original) typed le
  ⟨lift.map, lift.strict⟩

include typed in
private theorem prefixArrow_id (n : Index) : (prefixArrow written original typed (StageOrder.refl n)).map = identity := by
  let target := (atPrefix written original n).rows
  let inMap := PrefixFree.unitAt written original n
  let inRows := RelativeModel.unitRows (written.presentationAt n) (Catalogue.restrict n (seedRows original))
  let trivial : PrefixFree.Factor written original n target inMap :=
    ⟨identity, identityRows target, rfl⟩
  exact (PrefixFree.factor_unique written original typed target (atPrefix_full written original n)
    (atPrefix_computes written original typed n) inMap inRows trivial).symm

/-- Canonical freely completed prefixes with their universal transition maps. -/
noncomputable def canonical : Family written original where
  model := atPrefix written original
  full := atPrefix_full written original
  computes := atPrefix_computes written original typed
  arrow := prefixArrow written original typed
  arrow_identity := prefixArrow_id written original typed
  arrow_comp := PrefixFree.transition_compose typed
  unit := PrefixFree.unitAt written original
  carries n := RelativeModel.unitRows (written.presentationAt n) (Catalogue.restrict n (seedRows original))
  unit_natural le := (PrefixFree.transition (written := written) (original := original) typed le).agrees

private noncomputable def factorAt (target : Family written original) (n : Index) :
    PrefixFree.Factor written original n (target.model n).rows (target.unit n) :=
  PrefixFree.factor written original typed (target.model n).rows (target.full n) (target.computes n)
    (target.unit n) (target.carries n)

include typed in
private theorem factorAt_natural (target : Family written original) {n k : Index} (le : n ≤ k) :
    composeMap ((canonical written original typed).arrow le).map (factorAt written original typed target k).map =
      composeMap (factorAt written original typed target n).map (target.arrow le).map := by
  let targetAtN := Catalogue.restrictAlong le (target.model k).rows
  let early := factorAt written original typed target n
  let late := factorAt written original typed target k
  let fromFree := PrefixFree.transition (written := written) (original := original) typed le
  let fromTarget := target.arrow le
  let outEarly : PrefixFree.Factor written original n targetAtN (target.unit k) :=
    ⟨composeMap early.map fromTarget.map, composeRows early.strict fromTarget.strict,
      (congrArg (fun map => composeMap map fromTarget.map) early.agrees).trans (target.unit_natural le)⟩
  let outLate : PrefixFree.Factor written original n targetAtN (target.unit k) :=
    ⟨composeMap fromFree.map late.map, composeRows fromFree.strict (Catalogue.restrictMapAlong le late.strict),
      (congrArg (fun map => composeMap map late.map) fromFree.agrees).trans late.agrees⟩
  let through := PrefixFree.factor_unique written original typed targetAtN
    (written.full_along le (target.model k).rows (target.full k))
    (written.rows_along le (target.model k).rows (target.computes k))
    (target.unit k) (Catalogue.restrictMapAlong le (target.carries k))
  exact (through outLate).trans (through outEarly).symm

/-- Strict relative initiality holds even when the full target family has
    varying carriers and units. The unique comparison is natural. -/
noncomputable def initialMap (target : Family written original) : Family.Hom (canonical written original typed) target where
  map n := (factorAt written original typed target n).map
  strict n := ⟨(factorAt written original typed target n).strict⟩
  agrees n := (factorAt written original typed target n).agrees
  natural := factorAt_natural written original typed target

theorem initialMap_unique (target : Family written original)
    (other : Family.Hom (canonical written original typed) target) : other = initialMap written original typed target := by
  apply Family.Hom.ext
  intro n
  obtain ⟨strict⟩ := other.strict n
  exact PrefixFree.factor_unique written original typed (target.model n).rows (target.full n) (target.computes n)
    (target.unit n) (target.carries n) ⟨other.map n, strict, other.agrees n⟩

theorem hom_unique (target : Family written original) :
    ∃ map : Family.Hom (canonical written original typed) target, ∀ other, other = map :=
  ⟨initialMap written original typed target, initialMap_unique written original typed target⟩

section UnionCocones

set_option hygiene false in
local notation "OriginalPrefix" => (⟨X, original⟩ :
  Prefix (C := C) (catalogue := catalogue) (StageOrder.initial : Index))

/-- Restrict a full union model into a family on its common carrier. -/
def constantTarget (target : UnionModel written OriginalPrefix) : Family written original where
  model n := ⟨target.carrier, Catalogue.restrict n target.rows⟩
  full n := written.full_at target.rows target.full n
  computes := (written.rows_compute_iff target.rows).mp target.computes
  arrow := fun {n _} _ => ⟨identity, identityRows (Catalogue.restrict n target.rows)⟩
  arrow_identity _ := rfl
  arrow_comp _ _ := rfl
  unit _ := target.unit
  carries n := Catalogue.restrictMap n (seedRowsMap original target.unitRows)
  unit_natural _ := rfl

abbrev UnionHom (source target : UnionModel written OriginalPrefix) :=
  {map : DiagramMap source.carrier target.carrier //
    Nonempty (DemandInterpretation.Map source.rows target.rows map) ∧ composeMap source.unit map = target.unit}

/-- A strict union map restricts to the same underlying map on each
    actual prefix, preserving the full assignments there. -/
def restrictHom {source target : UnionModel written OriginalPrefix} (lift : UnionHom written original source target) :
    Family.Hom (constantTarget written original source) (constantTarget written original target) where
  map _ := lift.val
  strict n := by
    obtain ⟨carries⟩ := lift.property.1
    exact ⟨Catalogue.restrictMap n carries⟩
  agrees _ := lift.property.2
  natural _ := rfl

/-- A natural comparison between two common-carrier families is the
    restriction of a union map exactly when its components are one map. -/
theorem recoverHom {source target : UnionModel written OriginalPrefix}
    (comparison : Family.Hom (constantTarget written original source) (constantTarget written original target)) :
    (∃ lift : UnionHom written original source target, restrictHom written original lift = comparison) ↔
      ∀ n, comparison.map n = comparison.map (StageOrder.initial : Index) := by
  constructor
  · rintro ⟨lift, rfl⟩ _
    rfl
  · intro constant
    let base := comparison.map (StageOrder.initial : Index)
    let sourceRows := CoherentRows.ofUnion source.rows
    let targetRows := CoherentRows.ofUnion target.rows
    have precise : ∀ n, Nonempty (DemandInterpretation.Map (sourceRows.atPrefix n) (targetRows.atPrefix n) base) := by
      intro n
      have moves : Nonempty (DemandInterpretation.Map (sourceRows.atPrefix n) (targetRows.atPrefix n) (comparison.map n)) :=
        comparison.strict n
      rw [constant n] at moves
      exact moves
    have carries : Nonempty (DemandInterpretation.Map source.rows target.rows base) :=
      (sourceRows.maps_iff (other := targetRows) base).mpr precise
    let lift : UnionHom written original source target :=
      ⟨base, carries, comparison.agrees (StageOrder.initial : Index)⟩
    exact ⟨lift, Family.Hom.ext (fun n => (constant n).symm)⟩

theorem restrictHom_injective {source target : UnionModel written OriginalPrefix}
    {first second : UnionHom written original source target}
    (equal : restrictHom written original first = restrictHom written original second) : first = second :=
  Subtype.ext (congrArg (fun map => map.map (StageOrder.initial : Index)) equal)

/-- Factor the canonical strict cocone through a strict map on the union. -/
noncomputable def factorCocone {source target : UnionModel written OriginalPrefix}
    (lift : UnionHom written original source target) : Family.Hom (canonical written original typed)
      (constantTarget written original target) :=
  (initialMap written original typed (constantTarget written original source)).comp (restrictHom written original lift)

/-- For any relatively initial completion, its comparison from the
    freely completed prefixes is a colimit cocone against full union
    targets equipped with the same original seed. -/
theorem cocone_initial {source : UnionModel written OriginalPrefix} (initial : source.Initial)
    (target : UnionModel written OriginalPrefix)
    (cocone : Family.Hom (canonical written original typed) (constantTarget written original target)) :
    ∃ lift : UnionHom written original source target,
      factorCocone written original typed lift = cocone ∧
      ∀ other : UnionHom written original source target, other = lift := by
  obtain ⟨lift, carries, agrees, unique⟩ := initial target
  exact ⟨⟨lift, carries, agrees⟩, (initialMap_unique written original typed _ _).trans
    (initialMap_unique written original typed _ cocone).symm, fun other => by
      obtain ⟨strict⟩ := other.property.1
      exact Subtype.ext (unique other.val strict other.property.2)⟩

/-- A coherent full family on a common carrier supplies a union target
    with exactly its original prefix rows. -/
def coherentTarget {Y : Diagram.{max u m,max u m,max u m} J}
    (target : CoherentRows catalogue C Y)
    (complete : ∀ n, FullTarget (target.atPrefix n) ((written.prefixDomains n).templates C) ∧
      (written.presentationAt n).RowsCompute (target.atPrefix n))
    (base : DiagramMap X Y) (legacy : DemandInterpretation.Map original (target.atPrefix (StageOrder.initial : Index)) base) :
    UnionModel written OriginalPrefix where
  carrier := Y
  rows := target.glue
  full := written.full_of_all target.glue (fun n => target.restrict_glue n ▸ (complete n).1)
  computes := (written.rows_compute_iff target.glue).mpr (fun n => target.restrict_glue n ▸ (complete n).2)
  unit := base
  unitRows := target.restrict_glue (StageOrder.initial : Index) ▸ legacy

theorem coherentTarget_rows {Y : Diagram.{max u m,max u m,max u m} J}
    (target : CoherentRows catalogue C Y)
    (complete : ∀ n, FullTarget (target.atPrefix n) ((written.prefixDomains n).templates C) ∧
      (written.presentationAt n).RowsCompute (target.atPrefix n))
    (base : DiagramMap X Y) (legacy : DemandInterpretation.Map original (target.atPrefix (StageOrder.initial : Index)) base)
    (n : Index) :
    ((constantTarget written original (coherentTarget written original target complete base legacy)).model n).rows =
      target.atPrefix n :=
  target.restrict_glue n

/-- The canonical union with its actual designated seed and seed cut. -/
noncomputable def canonicalUnion : UnionModel written OriginalPrefix where
  carrier := OrderedUnion.Free written original
  rows := OrderedUnion.rows written original
  full := OrderedUnion.full written original
  computes := OrderedUnion.computes written original typed
  unit := OrderedUnion.unit written original
  unitRows := OrderedUnion.unitRows written original

theorem canonicalUnion_initial : (canonicalUnion written original typed).Initial :=
  fun target => OrderedUnion.initial written original typed target.rows target.full target.computes target.unit target.unitRows

theorem canonicalUnion_comparison (n : Index) :
    (initialMap written original typed (constantTarget written original (canonicalUnion written original typed))).map n =
      (PrefixFree.comparison (written := written) (original := original) typed n).map := by
  let target := constantTarget written original (canonicalUnion written original typed)
  exact (PrefixFree.factor_unique written original typed (target.model n).rows (target.full n) (target.computes n)
    (target.unit n) (target.carries n) (PrefixFree.comparison (written := written) (original := original) typed n)).symm

namespace FiniteChain

open FiniteSequential (Chain)

variable {j k l : Index}

set_option hygiene false in
local notation "InitialIndex" => (StageOrder.initial : Index)

noncomputable def model (chain : Chain InitialIndex j) : UnionModel written OriginalPrefix :=
  Chain.toUnion written OriginalPrefix typed chain

noncomputable def prefixCocone (chain : Chain InitialIndex j) :
    Family.Hom (canonical written original typed) (constantTarget written original (model written original typed chain)) :=
  initialMap written original typed (constantTarget written original (model written original typed chain))

/-- There is a strict relative comparison on every exact prefix of the
    two finished chain models, even for different final chain indices. -/
noncomputable def compare (left : Chain InitialIndex j) (right : Chain InitialIndex k) :
    Family.Hom (constantTarget written original (model written original typed left))
      (constantTarget written original (model written original typed right)) :=
  let comparisons := Chain.comparison written OriginalPrefix typed left right
  restrictHom written original ⟨comparisons.map, ⟨comparisons.strict⟩, comparisons.agrees⟩

theorem compare_agrees_with_cocone (left : Chain InitialIndex j) (right : Chain InitialIndex k) :
    (prefixCocone written original typed left).comp (compare written original typed left right) =
      prefixCocone written original typed right :=
  initialMap_unique written original typed _ _

theorem compare_at_prefix (left : Chain InitialIndex j) (right : Chain InitialIndex k) (n : Index) :
    composeMap ((prefixCocone written original typed left).map n) ((compare written original typed left right).map n) =
      (prefixCocone written original typed right).map n :=
  congrArg (fun map => map.map n) (compare_agrees_with_cocone written original typed left right)

theorem compare_comp (left : Chain InitialIndex j) (middle : Chain InitialIndex k) (right : Chain InitialIndex l) :
    (compare written original typed left middle).comp (compare written original typed middle right) =
      compare written original typed left right :=
  Family.Hom.ext (fun _ => Chain.comparison_comp written OriginalPrefix typed left middle right)

theorem compare_inverse (left : Chain InitialIndex j) (right : Chain InitialIndex k) :
    (compare written original typed left right).comp (compare written original typed right left) =
        Family.Hom.id (constantTarget written original (model written original typed left)) ∧
      (compare written original typed right left).comp (compare written original typed left right) =
        Family.Hom.id (constantTarget written original (model written original typed right)) :=
  let inverse := Chain.comparison_inverse written OriginalPrefix typed left right
  ⟨Family.Hom.ext (fun _ => inverse.1), Family.Hom.ext (fun _ => inverse.2)⟩

theorem prefixCocone_initial (chain : Chain InitialIndex j) (target : UnionModel written OriginalPrefix)
    (cocone : Family.Hom (canonical written original typed) (constantTarget written original target)) :
    ∃ lift : UnionHom written original (model written original typed chain) target,
      (prefixCocone written original typed chain).comp (restrictHom written original lift) = cocone ∧
      ∀ other : UnionHom written original (model written original typed chain) target, other = lift :=
  cocone_initial written original typed (Chain.union_initial written OriginalPrefix typed chain) target cocone

end FiniteChain

end UnionCocones

end PrefixFamilies

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.OrderedUnion
