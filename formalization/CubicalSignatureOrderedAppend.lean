import CubicalSignatureOrderedUnion

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.OrderedUnion

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open BoundSides (CubeSub)

universe m u v

variable {Index : Type u} [StageOrder Index] {J : SortCategory.{max u m,max u m}} {S : DirectedStages.{max u m}} {C : DiagramChain.{max u m,max u m,max u m,max u m} S J}
  {catalogue : Catalogue Index J} (written : Written catalogue)

section Definedness

variable {Y : Diagram.{max u m,max u m,max u m} J} (records : catalogue.UnionRows C Y)
  (full : FullTarget records (written.unionDomains.templates C))
  (typed : ∀ n, ConsequentLaws.Typed (C := C) (written.presentationAt n))

private def DefinedAtRows {i d} (eqn : Signature.Equation catalogue.signature i d) : Prop :=
  ∀ row : records.Row eqn.op,
    ∃ value, DemandTerm.Eval records (fun slot => records.input row slot) (eqn.result.lower C) value

include full typed in
/-- Each RHS is defined on every assigned row of the union, using
    the original typing derivation at the prefix where it is written. -/
theorem right_defined_at_rows {i d} (law : written.union.Law i d) :
    DefinedAtRows records (written.union.equation law) := by
  obtain ⟨n, before, exactLaw⟩ := written.law_from_prefix law
  apply Eq.mpr (congrArg (DefinedAtRows records) exactLaw)
  intro row
  let prior := Catalogue.restrict n records
  let equation := (written.presentationAt n).equation before
  let input := fun slot => prior.input row slot
  let oldFull := written.full_at records full n
  obtain ⟨value, read⟩ := ConsequentLaws.right_defined (written.presentationAt n) prior oldFull (typed n) before
    input (oldFull.reverse (op := equation.op) row)
  exact ⟨value, (OperationReindex.code_eval_iff catalogue.signature (fun label : catalogue.Visible n => label.val)
    records equation.result value).mp read⟩

include full typed in
/-- The canonical semantic theory observes the original laws. Prefix
    definedness supplies exactly the missing RHS evaluation at each row. -/
theorem rows_of_where_defined
    (model : ((written.union.lower C).compile (written.unionDomains.templates C)).WhereDefined records) :
    written.union.RowsCompute records := by
  intro i d rule
  dsimp only
  intro row
  let law := (written.union.equation rule).lower C
  let env := law.inputs records row
  have original := full.reverse row
  obtain ⟨value, rhs⟩ := right_defined_at_rows written records full typed rule row
  have observed := law.observes_exact_row records env row (fun _ => rfl)
  have guarded : (written.union.lower C).GuardedComputes (written.unionDomains.templates C) records :=
    ((written.union.lower C).whereDefined_iff (written.unionDomains.templates C) records full.functional).mp model
  have same := guarded rule env ⟨original, fun impossible => PEmpty.elim impossible⟩ PUnit.unit observed (PositiveExpr.Eval.term rhs)
  exact same.symm ▸ rhs

include full typed in
theorem rows_compute_iff :
    written.union.RowsCompute records ↔
      ((written.union.lower C).compile (written.unionDomains.templates C)).withDefinedPremises.Models records := by
  refine Iff.trans ?_
    (((written.union.lower C).compile (written.unionDomains.templates C)).guarded_models_iff records full.functional).symm
  constructor
  · intro computes
    have complete : (written.union.lower C).Computes (written.unionDomains.templates C) records :=
      (written.union.rows_compute_iff records full).mp computes
    apply ((written.union.lower C).whereDefined_iff (written.unionDomains.templates C) records full.functional).mpr
    intro i d rule eq env active mark fromLeft fromRight first other
    obtain ⟨value, observed, _, everyone⟩ := complete rule env active
    exact (TargetEvaluation.unique records env full.functional _ first observed).trans (everyone mark fromRight other).symm
  · exact rows_of_where_defined written records full typed

end Definedness

/-- The choice of a decision procedure only affects the presentation
    of the seed. The generic classical instance requires no decidable
    order on the stages. -/
class SeedCut (Index : Type u) [StageOrder Index] where
  decides : DecidablePred (fun i : Index => i ≤ (StageOrder.initial : Index))

noncomputable instance (priority := low) : SeedCut Index :=
  ⟨fun _ => Classical.propDecidable _⟩

instance : SeedCut Nat :=
  ⟨fun i => inferInstanceAs (Decidable (i ≤ 0))⟩

set_option hygiene false in
local notation "Initial" => (StageOrder.initial : Index)

section Seed

variable [SeedCut Index] {X Y : Diagram.{max u m,max u m,max u m} J}
  (original : catalogue.AtRows C Initial X)

private def initialOperation (op : catalogue.signature.Operation) (visible : catalogue.birth op ≤ Initial) :
    (catalogue.signatureAt Initial).Operation := ⟨⟨op.1,visible⟩,op.2⟩

private def emptyData {K : SortCategory.{v,v}} {D : Diagram.{v,v,v} K}
    (head : Head K) : CoherentRows.AtHead (Z := D) head :=
  ⟨PEmpty, fun row _ => row.elim, fun row => row.elim⟩

private def seedData (op : catalogue.signature.Operation) : CoherentRows.AtHead (Z := X) (catalogue.signature.head op) :=
  letI := SeedCut.decides (Index := Index)
  if visible : catalogue.birth op ≤ Initial then CoherentRows.rowData original (initialOperation op visible)
  else emptyData (D := X) (catalogue.signature.head op)

private theorem seedData_at (op : catalogue.signature.Operation) (visible : catalogue.birth op ≤ Initial) :
    seedData original op = CoherentRows.rowData original (initialOperation op visible) := by
  unfold seedData
  exact dite_eq_left visible

private theorem seedData_outside (op : catalogue.signature.Operation) (later : ¬ catalogue.birth op ≤ Initial) :
    seedData original op = emptyData (D := X) (catalogue.signature.head op) := by
  unfold seedData
  exact dite_eq_right later

/-- Initialize with precisely the assigned rows of the selected prefix.
    Operations outside that prefix have no initial rows. -/
def seedRows : catalogue.UnionRows C X :=
  CoherentRows.ofData (seedData original)

theorem seed_empty_later (op : catalogue.signature.Operation) (later : ¬ catalogue.birth op ≤ Initial) :
    (seedRows original).Row op = PEmpty :=
  congrArg CoherentRows.AtHead.Row (seedData_outside original op later)

theorem restrict_seedRows : Catalogue.restrict Initial (seedRows original) = original := by
  apply CoherentRows.data_ext
  intro op
  exact seedData_at original (catalogue.intoUnion op) op.1.property

private structure MapAt {K : SortCategory.{v,v}} {head : Head K} {A B : Diagram.{v,v,v} K}
    (first : CoherentRows.AtHead (Z := A) head) (target : CoherentRows.AtHead (Z := B) head) (map : DiagramMap A B) where
  row : first.Row → target.Row
  input : ∀ record slot, target.input (row record) slot =
    (map.component (head.inputs.scope.sort slot)).apply (first.input record slot)
  output : ∀ record, target.output (row record) = (map.component head.sort).apply (first.output record)

private def seedAt {records : catalogue.UnionRows C Y} {f : DiagramMap X Y}
    (old : DemandInterpretation.Map original (Catalogue.restrict Initial records) f)
    (op : catalogue.signature.Operation) : MapAt (seedData original op) (CoherentRows.rowData records op) f := by
  letI := SeedCut.decides (Index := Index)
  by_cases visible : catalogue.birth op ≤ Initial
  · exact Eq.mpr (congrArg (fun data => MapAt data (CoherentRows.rowData records op) f) (seedData_at original op visible))
      ⟨old.row (op := initialOperation op visible), old.input (op := initialOperation op visible),
        old.output (op := initialOperation op visible)⟩
  · exact Eq.mpr (congrArg (fun data => MapAt data (CoherentRows.rowData records op) f) (seedData_outside original op visible))
      ⟨fun row => row.elim, fun row _ => row.elim, fun row => row.elim⟩

def seedRowsMap {records : catalogue.UnionRows C Y} {f : DiagramMap X Y}
    (old : DemandInterpretation.Map original (Catalogue.restrict Initial records) f) :
    DemandInterpretation.Map (seedRows original) records f where
  row {op} := (seedAt original old op).row
  input {op} := (seedAt original old op).input
  output {op} := (seedAt original old op).output

end Seed

section Relative

variable [SeedCut Index] {X Y : Diagram.{max u m,max u m,max u m} J} (original : catalogue.AtRows C Initial X)

def seed : State (catalogue.signature.profile C) where
  carrier := X
  live := {
    records := seedRows original
    templates := written.unionDomains.templates C
    prior := ⟨fun _ _ => False⟩
  }

set_option hygiene false in
local notation "Seed" => seed written original
set_option hygiene false in
local notation "Theory" => (written.union.lower C).canonicalTheory Seed

noncomputable abbrev Free := ((Theory).canonicalChain Seed).colimit
noncomputable abbrev rows := (Theory).canonicalRecords Seed
noncomputable def unit : DiagramMap X (Free written original) := ((Theory).canonicalSeed Seed).map

noncomputable def unitRows : DemandInterpretation.Map original (Catalogue.restrict Initial (rows written original)) (unit written original) :=
  Eq.mp (congrArg (fun model => DemandInterpretation.Map model (Catalogue.restrict Initial (rows written original)) (unit written original))
    (restrict_seedRows original)) (Catalogue.restrictMap Initial ((Theory).canonicalSeed Seed).rows)

theorem full : FullTarget (rows written original) (written.unionDomains.templates C) := (Theory).canonical_full Seed

variable (typed : ∀ n, ConsequentLaws.Typed (C := C) (written.presentationAt n))

include typed in
theorem computes : written.union.RowsCompute (rows written original) :=
  (rows_compute_iff written (rows written original) (full written original) typed).mpr
    ((Theory).canonical_guarded_model Seed)

include typed in
/-- Completing the original rows in the union yields full models at
    every exact prefix, on the common completed carrier. -/
theorem full_at_every_prefix (n : Index) :
    FullTarget (Catalogue.restrict n (rows written original)) ((written.prefixDomains n).templates C) ∧
      (written.presentationAt n).RowsCompute (Catalogue.restrict n (rows written original)) :=
  (written.models_iff (rows written original)).mp ⟨full written original, computes written original typed⟩ n

include typed in
theorem initial (target : catalogue.UnionRows C Y)
    (targetFull : FullTarget target (written.unionDomains.templates C)) (targetLaws : written.union.RowsCompute target)
    (base : DiagramMap X Y) (legacy : DemandInterpretation.Map original (Catalogue.restrict Initial target) base) :
    ∃ lift : DiagramMap (Free written original) Y,
      Nonempty (DemandInterpretation.Map (rows written original) target lift) ∧
      composeMap (unit written original) lift = base ∧
      ∀ other, DemandInterpretation.Map (rows written original) target other →
        composeMap (unit written original) other = base → other = lift :=
  (Theory).initial_over_seed Seed target targetFull ⟨base, seedRowsMap original legacy, fun impossible => impossible.elim⟩
    ((rows_compute_iff written target targetFull typed).mp targetLaws)

include typed in
/-- The relative model of the ordered union is initial for all
    compatible full prefix models on any common target diagram. Strict
    preservation is equivalent to preservation at every actual prefix. -/
theorem initial_over_prefixes (target : CoherentRows catalogue C Y)
    (complete : ∀ n, FullTarget (target.atPrefix n) ((written.prefixDomains n).templates C) ∧
      (written.presentationAt n).RowsCompute (target.atPrefix n))
    (base : DiagramMap X Y) (legacy : DemandInterpretation.Map original (target.atPrefix Initial) base) :
    ∃ lift : DiagramMap (Free written original) Y,
      (∀ n, Nonempty (DemandInterpretation.Map (Catalogue.restrict n (rows written original)) (target.atPrefix n) lift)) ∧
      composeMap (unit written original) lift = base ∧
      ∀ other, (∀ n, Nonempty (DemandInterpretation.Map (Catalogue.restrict n (rows written original)) (target.atPrefix n) other)) →
        composeMap (unit written original) other = base → other = lift := by
  have all := (written.glue_models_iff target).mpr complete
  have seedMap : DemandInterpretation.Map original (Catalogue.restrict Initial target.glue) base :=
    (target.restrict_glue Initial).symm ▸ legacy
  obtain ⟨lift, ⟨moves⟩, agrees, unique⟩ := initial written original typed target.glue all.1 all.2 base seedMap
  refine ⟨lift, ?_, agrees, ?_⟩
  · intro n
    exact ⟨(target.restrict_glue n) ▸ Catalogue.restrictMap n moves⟩
  · intro other maps same
    let source := CoherentRows.ofUnion (rows written original)
    have moves := (source.maps_iff (other := target) other).mpr maps
    have strict : Nonempty (DemandInterpretation.Map (rows written original) target.glue other) :=
      (CoherentRows.glue_ofUnion (rows written original)) ▸ moves
    exact unique other (Classical.choice strict) same

end Relative

namespace PrefixFree

open PresentationEquivalence

variable [SeedCut Index] {X Y : Diagram.{max u m,max u m,max u m} J} (original : catalogue.AtRows C Initial X)
  (typed : ∀ n, ConsequentLaws.Typed (C := C) (written.presentationAt n))

noncomputable abbrev freeAt (n : Index) := RelativeModel.Free (written.presentationAt n) (Catalogue.restrict n (seedRows original))
noncomputable abbrev rowsAt (n : Index) := RelativeModel.rows (written.presentationAt n) (Catalogue.restrict n (seedRows original))
noncomputable abbrev unitAt (n : Index) := RelativeModel.unit (written.presentationAt n) (Catalogue.restrict n (seedRows original))

structure Factor (n : Index) (target : catalogue.AtRows C n Y) (base : DiagramMap X Y) where
  map : DiagramMap (freeAt written original n) Y
  strict : DemandInterpretation.Map (rowsAt written original n) target map
  agrees : composeMap (unitAt written original n) map = base

variable {n : Index} (target : catalogue.AtRows C n Y)
  (targetFull : FullTarget target ((written.prefixDomains n).templates C))
  (targetLaws : (written.presentationAt n).RowsCompute target)
  (base : DiagramMap X Y) (given : DemandInterpretation.Map (Catalogue.restrict n (seedRows original)) target base)

include typed targetFull targetLaws given in
private theorem factor_exists : Nonempty (Factor written original n target base) := by
  obtain ⟨map, ⟨strict⟩, agrees, _⟩ := RelativeModel.initial (written.presentationAt n)
    (Catalogue.restrict n (seedRows original)) (typed n) target targetFull targetLaws base given
  exact ⟨⟨map,strict,agrees⟩⟩

noncomputable def factor : Factor written original n target base :=
  Classical.choice (factor_exists written original typed target targetFull targetLaws base given)

theorem factor_unique (other : Factor written original n target base) :
    other.map = (factor written original typed target targetFull targetLaws base given).map := by
  obtain ⟨_, _, _, unique⟩ := RelativeModel.initial (written.presentationAt n)
    (Catalogue.restrict n (seedRows original)) (typed n) target targetFull targetLaws base given
  let chosen := factor written original typed target targetFull targetLaws base given
  exact (unique _ other.strict other.agrees).trans (unique _ chosen.strict chosen.agrees).symm

variable {written original}

/-- Between canonical completions of two prefixes, restrict the later
    model along the actual constructor inclusion. -/
noncomputable def transition {k : Index} (le : n ≤ k) :
    Factor written original n (Catalogue.restrictAlong le (rowsAt written original k)) (unitAt written original k) :=
  factor written original typed _
    (written.full_along le _ (RelativeModel.full (written.presentationAt k) (Catalogue.restrict k (seedRows original))))
    (written.rows_along le _ (RelativeModel.computes (written.presentationAt k) (Catalogue.restrict k (seedRows original)) (typed k)))
    _ (Catalogue.restrictMapAlong le (RelativeModel.unitRows (written.presentationAt k) (Catalogue.restrict k (seedRows original))))

/-- Each independently canonical prefix model maps strictly into the
    corresponding restriction of the canonical union model. -/
noncomputable def comparison (n : Index) :
    Factor written original n (Catalogue.restrict n (rows written original)) (unit written original) :=
  factor written original typed _ (full_at_every_prefix written original typed n).1
    (full_at_every_prefix written original typed n).2 _
    (Catalogue.restrictMap n (((written.union.lower C).canonicalTheory (seed written original)).canonicalSeed (seed written original)).rows)

theorem transition_compose {k l : Index} (first : n ≤ k) (next : k ≤ l) :
    composeMap (transition (written := written) (original := original) typed first).map
      (transition (written := written) (original := original) typed next).map =
      (transition (written := written) (original := original) typed (StageOrder.trans first next)).map := by
  let a := transition (written := written) (original := original) typed first
  let b := transition (written := written) (original := original) typed next
  let composite : Factor written original n (Catalogue.restrictAlong (StageOrder.trans first next) (rowsAt written original l))
      (unitAt written original l) :=
    ⟨composeMap a.map b.map, composeRows a.strict (Catalogue.restrictMapAlong first b.strict),
      (congrArg (fun factor => composeMap factor b.map) a.agrees).trans b.agrees⟩
  let reach := StageOrder.trans first next
  let finalSeed := Catalogue.restrict l (seedRows original)
  exact factor_unique written original typed _
    (written.full_along reach _ (RelativeModel.full (written.presentationAt l) finalSeed))
    (written.rows_along reach _ (RelativeModel.computes (written.presentationAt l) finalSeed (typed l))) _
    (Catalogue.restrictMapAlong reach (RelativeModel.unitRows (written.presentationAt l) finalSeed)) composite

theorem comparison_commutes {k : Index} (le : n ≤ k) :
    composeMap (transition (written := written) (original := original) typed le).map
      (comparison (written := written) (original := original) typed k).map =
      (comparison (written := written) (original := original) typed n).map := by
  let a := transition (written := written) (original := original) typed le
  let b := comparison (written := written) (original := original) typed k
  let composite : Factor written original n (Catalogue.restrict n (rows written original)) (unit written original) :=
    ⟨composeMap a.map b.map, composeRows a.strict (Catalogue.restrictMapAlong le b.strict),
      (congrArg (fun factor => composeMap factor b.map) a.agrees).trans b.agrees⟩
  exact factor_unique written original typed _ (full_at_every_prefix written original typed n).1
    (full_at_every_prefix written original typed n).2 _
    (Catalogue.restrictMap n (((written.union.lower C).canonicalTheory (seed written original)).canonicalSeed (seed written original)).rows)
    composite

end PrefixFree

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.OrderedUnion
