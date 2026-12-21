import CubicalSignatureComputedBatches

namespace NatCubical.Glue.Sections.SignatureBatchReplayComparison

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open DeclarativeRaw.Named (Names)
open SignatureComputedBatches (Batch)
open LedgerIteration ScheduledTarget

universe m

noncomputable section

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} {body : Independent.Body (J := J) table}
  {accepted : AdaptiveSequential.Compiled C sorts sortEq body} {X : Diagram.{m,m,m} J}

set_option hygiene false in
local notation "HeadAt" op:arg => accepted.headers.signature.head op

/-- Each replayed assignment has the same checked operation, inputs and
    full output. The only changes are its site and parameter coordinates. -/
structure Alignment (source target : Batch accepted X) where
  site : source.Site → target.Site
  siteBijective : Function.Injective site ∧ Function.Surjective site
  parameter : ∀ siteIndex, source.Parameter siteIndex → target.Parameter (site siteIndex)
  parameterBijective : ∀ siteIndex, Function.Injective (parameter siteIndex) ∧ Function.Surjective (parameter siteIndex)
  operation : ∀ siteIndex, source.operation siteIndex = target.operation (site siteIndex)
  inputs : ∀ siteIndex point,
    HEq (source.inputs siteIndex point) (target.inputs (site siteIndex) (parameter siteIndex point))
  value : ∀ siteIndex point,
    HEq (source.value siteIndex point) (target.value (site siteIndex) (parameter siteIndex point))

variable {source target : Batch accepted X}

namespace Alignment

variable (alignment : Alignment source target)

private structure Preimage (siteIndex : target.Site) (point : target.Parameter siteIndex) where
  original : source.Site
  originalPoint : source.Parameter original
  siteExact : alignment.site original = siteIndex
  parameterExact : siteExact ▸ alignment.parameter original originalPoint = point

private def preimage (siteIndex : target.Site) (point : target.Parameter siteIndex) : alignment.Preimage siteIndex point :=
  Classical.choice (by
    obtain ⟨old, rfl⟩ := alignment.siteBijective.2 siteIndex
    obtain ⟨argument, rfl⟩ := (alignment.parameterBijective old).2 point
    exact ⟨⟨old, argument, rfl, rfl⟩⟩)

private theorem realize_cast {Z : Diagram.{m,m,m} J} (rows : accepted.Rows Z) (map : DiagramMap X Z)
    {first next : accepted.headers.signature.Operation} (op : first = next)
    (row : rows.Row next)
    {sourceInputs : (HeadAt first).inputs.scope.Env X} {targetInputs : (HeadAt next).inputs.scope.Env X}
    {sourceValue : (X.carrier (HeadAt first).sort).At (HeadAt first).cube}
    {targetValue : (X.carrier (HeadAt next).sort).At (HeadAt next).cube}
    (inputSame : HEq sourceInputs targetInputs) (valueSame : HEq sourceValue targetValue)
    (realizes : (∀ slot, rows.input row slot = (map.component _).apply (targetInputs slot)) ∧
      rows.output row = (map.component _).apply targetValue) :
    let moved : rows.Row first := op.symm ▸ row
    (∀ slot, rows.input moved slot = (map.component _).apply (sourceInputs slot)) ∧
      rows.output moved = (map.component _).apply sourceValue := by
  cases op
  have inputs := eq_of_heq inputSame
  have value := eq_of_heq valueSame
  simpa only [inputs, value] using realizes

variable {Z : Diagram.{m,m,m} J} (rows : accepted.Rows Z) (map : DiagramMap X Z)

def forwardAssignment
    (available : ∀ t q, {row : rows.Row (target.operation t) // target.Realizes rows map t q row})
    (s : source.Site) (p : source.Parameter s) :
    {row : rows.Row (source.operation s) // source.Realizes rows map s p row} :=
  let found := available (alignment.site s) (alignment.parameter s p)
  ⟨(alignment.operation s).symm ▸ found.val, realize_cast rows map (alignment.operation s) found.val
    (alignment.inputs s p) (alignment.value s p) found.property⟩

private def backwardAt
    (available : ∀ s p, {row : rows.Row (source.operation s) // source.Realizes rows map s p row})
    {t : target.Site} {q : target.Parameter t} (found : alignment.Preimage t q) :
    {row : rows.Row (target.operation t) // target.Realizes rows map t q row} := by
  rcases found with ⟨s, p, siteExact, parameterExact⟩
  cases siteExact
  change alignment.parameter s p = q at parameterExact
  subst q
  let actual := available s p
  exact ⟨alignment.operation s ▸ actual.val, realize_cast rows map (alignment.operation s).symm actual.val
    (alignment.inputs s p).symm (alignment.value s p).symm actual.property⟩

def backwardAssignment
    (available : ∀ s p, {row : rows.Row (source.operation s) // source.Realizes rows map s p row})
    (t : target.Site) (q : target.Parameter t) :
    {row : rows.Row (target.operation t) // target.Realizes rows map t q row} :=
  alignment.backwardAt rows map available (alignment.preimage t q)

private theorem backwardAt_value
    (available : ∀ s p, {row : rows.Row (source.operation s) // source.Realizes rows map s p row})
    {t : target.Site} {q : target.Parameter t} (found : alignment.Preimage t q) :
    (alignment.backwardAt rows map available found).val =
      ((alignment.operation found.original).trans (congrArg target.operation found.siteExact) ▸
        (available found.original found.originalPoint).val : rows.Row (target.operation t)) := by
  rcases found with ⟨s, p, same, exactPoint⟩
  cases same
  change alignment.parameter s p = q at exactPoint
  subst q
  rfl

variable (seed : accepted.Rows X)

private def seedAssignment (batch : Batch accepted X) (s : batch.Site) (p : batch.Parameter s) :
    {row : (batch.adjoin seed).Row (batch.operation s) //
      batch.Realizes (batch.adjoin seed) (RowImage.identity X) s p row} :=
  ⟨batch.assigned seed s p, fun slot => batch.assigned_inputs seed s p slot, batch.assigned_value seed s p⟩

/-- A map of actual enlarged seeds: the old row is retained and each
    assigned row goes to its checked corresponding assignment. -/
def forwardSeed : DemandInterpretation.Map (source.adjoin seed) (target.adjoin seed) (RowImage.identity X) :=
  source.interpret seed (target.adjoin seed) (RowImage.identity X) (target.original seed)
    (alignment.forwardAssignment (target.adjoin seed) (RowImage.identity X) (seedAssignment seed target))

def backwardSeed : DemandInterpretation.Map (target.adjoin seed) (source.adjoin seed) (RowImage.identity X) :=
  target.interpret seed (source.adjoin seed) (RowImage.identity X) (source.original seed)
    (alignment.backwardAssignment (source.adjoin seed) (RowImage.identity X) (seedAssignment seed source))

theorem forwardSeed_assigned (s : source.Site) (p : source.Parameter s) :
    (alignment.forwardSeed seed).row (source.assigned seed s p) =
      ((alignment.operation s).symm ▸ target.assigned seed (alignment.site s) (alignment.parameter s p) :
        (target.adjoin seed).Row (source.operation s)) := rfl

theorem backwardSeed_assigned (t : target.Site) (q : target.Parameter t) :
    ∃ (s : source.Site) (p : source.Parameter s) (same : alignment.site s = t),
      (same ▸ alignment.parameter s p : target.Parameter t) = q ∧
      (alignment.backwardSeed seed).row (target.assigned seed t q) =
        ((alignment.operation s).trans (congrArg target.operation same) ▸ source.assigned seed s p :
          (source.adjoin seed).Row (target.operation t)) := by
  let found := alignment.preimage t q
  refine ⟨found.original, found.originalPoint, found.siteExact, found.parameterExact, ?_⟩
  exact alignment.backwardAt_value (source.adjoin seed) (RowImage.identity X) (seedAssignment seed source) found

theorem backwardSeed_mapped_assigned (s : source.Site) (p : source.Parameter s) :
    (alignment.backwardSeed seed).row (target.assigned seed (alignment.site s) (alignment.parameter s p)) =
      (alignment.operation s ▸ source.assigned seed s p : (source.adjoin seed).Row (target.operation (alignment.site s))) := by
  obtain ⟨oldSite, oldPoint, sameSite, samePoint, row⟩ :=
    alignment.backwardSeed_assigned seed (alignment.site s) (alignment.parameter s p)
  have site := alignment.siteBijective.1 sameSite
  subst oldSite
  change alignment.parameter s oldPoint = alignment.parameter s p at samePoint
  have point := (alignment.parameterBijective s).1 samePoint
  subst oldPoint
  exact row

end Alignment

variable (seed : accepted.Rows X)

private theorem strict_unique_at_unit {Y : Diagram.{m,m,m} J} (initial : accepted.Rows X) (targetRows : accepted.Rows Y)
    (full : accepted.Models targetRows) (separated : RowImage.Separated targetRows)
    {first next : RowImage.Strict (accepted.freeRows initial) targetRows}
    (same : composeMap (accepted.unit initial) first.1 = composeMap (accepted.unit initial) next.1) : first = next := by
  let unit : RowImage.Strict initial (accepted.freeRows initial) := ⟨accepted.unit initial, accepted.unitRows initial⟩
  obtain ⟨_, _, unique⟩ := accepted.free_strict_initial initial targetRows full separated (unit.thenMap next)
  exact (unique first (RowImage.Strict.ext separated same)).trans (unique next rfl).symm

def unitStrict (initial : accepted.Rows X) : RowImage.Strict initial (accepted.freeRows initial) :=
  ⟨accepted.unit initial, accepted.unitRows initial⟩

def liftedSeed {initial final : accepted.Rows X}
    (mapping : DemandInterpretation.Map initial final (RowImage.identity X)) :
    RowImage.Strict initial (accepted.freeRows final) :=
  ⟨accepted.unit final, composeRows mapping (accepted.unitRows final)⟩

/-- The actual seed map extends uniquely along the canonical unit.
    Composing with the target unit sends assigned rows to generated rows. -/
theorem extend_seed (initial final : accepted.Rows X)
    (mapping : DemandInterpretation.Map initial final (RowImage.identity X)) :
    ∃ forward : RowImage.Strict (accepted.freeRows initial) (accepted.freeRows final),
      (unitStrict initial).thenMap forward = liftedSeed mapping := by
  obtain ⟨result, factors, _⟩ := accepted.free_strict_initial initial
    (accepted.freeRows final) (accepted.free_is_source_model final) (accepted.free_separated final) (liftedSeed mapping)
  exact ⟨result, factors⟩

structure Comparison (alignment : Alignment source target) where
  forward : RowImage.Strict (accepted.freeRows (source.adjoin seed)) (accepted.freeRows (target.adjoin seed))
  backward : RowImage.Strict (accepted.freeRows (target.adjoin seed)) (accepted.freeRows (source.adjoin seed))
  forwardFactor : (unitStrict (source.adjoin seed)).thenMap forward = liftedSeed (alignment.forwardSeed seed)
  backwardFactor : (unitStrict (target.adjoin seed)).thenMap backward = liftedSeed (alignment.backwardSeed seed)
  forwardBackward : forward.thenMap backward = RowImage.Strict.id (accepted.freeRows (source.adjoin seed))
  backwardForward : backward.thenMap forward = RowImage.Strict.id (accepted.freeRows (target.adjoin seed))

namespace Comparison

variable {seed} {alignment : Alignment source target} (comparison : Comparison seed alignment)

theorem forwardUnit :
    composeMap (accepted.unit (source.adjoin seed)) comparison.forward.1 = accepted.unit (target.adjoin seed) :=
  congrArg Sigma.fst comparison.forwardFactor

theorem backwardUnit :
    composeMap (accepted.unit (target.adjoin seed)) comparison.backward.1 = accepted.unit (source.adjoin seed) :=
  congrArg Sigma.fst comparison.backwardFactor

/-- A strict map over the common seed unit is the comparison map,
    including its action on row witnesses. -/
theorem forward_unique
    (other : RowImage.Strict (accepted.freeRows (source.adjoin seed)) (accepted.freeRows (target.adjoin seed)))
    (overSeed : composeMap (accepted.unit (source.adjoin seed)) other.1 = accepted.unit (target.adjoin seed)) :
    other = comparison.forward :=
  strict_unique_at_unit (accepted := accepted) (source.adjoin seed) (accepted.freeRows (target.adjoin seed))
    (accepted.free_is_source_model (target.adjoin seed)) (accepted.free_separated (target.adjoin seed))
    (overSeed.trans comparison.forwardUnit.symm)

theorem backward_unique
    (other : RowImage.Strict (accepted.freeRows (target.adjoin seed)) (accepted.freeRows (source.adjoin seed)))
    (overSeed : composeMap (accepted.unit (target.adjoin seed)) other.1 = accepted.unit (source.adjoin seed)) :
    other = comparison.backward :=
  strict_unique_at_unit (accepted := accepted) (target.adjoin seed) (accepted.freeRows (source.adjoin seed))
    (accepted.free_is_source_model (source.adjoin seed)) (accepted.free_separated (source.adjoin seed))
    (overSeed.trans comparison.backwardUnit.symm)

/-- Coordinate choices give the same strict comparison over the seed. -/
theorem maps_agree {otherAlignment : Alignment source target} (other : Comparison seed otherAlignment) :
    comparison.forward = other.forward ∧ comparison.backward = other.backward :=
  ⟨(comparison.forward_unique other.forward other.forwardUnit).symm,
    (comparison.backward_unique other.backward other.backwardUnit).symm⟩

private theorem carry_row {A B : Diagram.{m,m,m} J} {before : accepted.Rows A} {after : accepted.Rows B}
    {map : DiagramMap A B} (mapping : DemandInterpretation.Map before after map)
    {first next : accepted.headers.signature.Operation} (same : first = next) (row : before.Row first) :
    mapping.row (same ▸ row : before.Row next) = (same ▸ mapping.row row : after.Row next) := by
  cases same
  rfl

/-- The strict map sends the actual generated row to its corresponding
    generated row, at the same operation after transport. -/
theorem forwardGenerated (s : source.Site) (p : source.Parameter s) :
    comparison.forward.2.row (source.generatedRow seed s p) =
      ((alignment.operation s).symm ▸ target.generatedRow seed (alignment.site s) (alignment.parameter s p) :
        (accepted.freeRows (target.adjoin seed)).Row (source.operation s)) := by
  have square := congrArg (fun mapping : RowImage.Strict (source.adjoin seed) (accepted.freeRows (target.adjoin seed)) =>
    mapping.2.row (source.assigned seed s p)) comparison.forwardFactor
  let edge := accepted.unitRows (target.adjoin seed)
  exact square.trans ((congrArg (fun row => edge.row row) (alignment.forwardSeed_assigned seed s p)).trans
    (carry_row edge (alignment.operation s).symm (target.assigned seed (alignment.site s) (alignment.parameter s p))))

theorem backwardGenerated (t : target.Site) (q : target.Parameter t) :
    ∃ (s : source.Site) (p : source.Parameter s) (same : alignment.site s = t),
      (same ▸ alignment.parameter s p : target.Parameter t) = q ∧
      comparison.backward.2.row (target.generatedRow seed t q) =
        ((alignment.operation s).trans (congrArg target.operation same) ▸ source.generatedRow seed s p :
          (accepted.freeRows (source.adjoin seed)).Row (target.operation t)) := by
  obtain ⟨s, p, same, parameter, assigned⟩ := alignment.backwardSeed_assigned seed t q
  have square := congrArg (fun mapping : RowImage.Strict (target.adjoin seed) (accepted.freeRows (source.adjoin seed)) =>
    mapping.2.row (target.assigned seed t q)) comparison.backwardFactor
  let edge := accepted.unitRows (source.adjoin seed)
  exact ⟨s, p, same, parameter, square.trans ((congrArg (fun row => edge.row row) assigned).trans
    (carry_row edge ((alignment.operation s).trans (congrArg target.operation same)) (source.assigned seed s p)))⟩

theorem backwardGeneratedAt (s : source.Site) (p : source.Parameter s) :
    comparison.backward.2.row (target.generatedRow seed (alignment.site s) (alignment.parameter s p)) =
      (alignment.operation s ▸ source.generatedRow seed s p :
        (accepted.freeRows (source.adjoin seed)).Row (target.operation (alignment.site s))) := by
  have square := congrArg (fun mapping : RowImage.Strict (target.adjoin seed) (accepted.freeRows (source.adjoin seed)) =>
    mapping.2.row (target.assigned seed (alignment.site s) (alignment.parameter s p))) comparison.backwardFactor
  let edge := accepted.unitRows (source.adjoin seed)
  exact square.trans ((congrArg (fun row => edge.row row) (alignment.backwardSeed_mapped_assigned seed s p)).trans
    (carry_row edge (alignment.operation s) (source.assigned seed s p)))

theorem forwardOriginal {op : accepted.headers.signature.Operation} (row : seed.Row op) :
    comparison.forward.2.row ((accepted.unitRows (source.adjoin seed)).row ((source.original seed).row row)) =
      (accepted.unitRows (target.adjoin seed)).row ((target.original seed).row row) :=
  congrArg (fun mapping : RowImage.Strict (source.adjoin seed) (accepted.freeRows (target.adjoin seed)) =>
    mapping.2.row ((source.original seed).row row)) comparison.forwardFactor

theorem backwardOriginal {op : accepted.headers.signature.Operation} (row : seed.Row op) :
    comparison.backward.2.row ((accepted.unitRows (target.adjoin seed)).row ((target.original seed).row row)) =
      (accepted.unitRows (source.adjoin seed)).row ((source.original seed).row row) :=
  congrArg (fun mapping : RowImage.Strict (target.adjoin seed) (accepted.freeRows (source.adjoin seed)) =>
    mapping.2.row ((target.original seed).row row)) comparison.backwardFactor

end Comparison

private theorem factor_composite {A B D E : Diagram.{m,m,m} J}
    (firstUnit : DiagramMap A B) (nextUnit : DiagramMap A D) (lastUnit : DiagramMap A E)
    (forward : DiagramMap B D) (following : DiagramMap D E)
    (throughForward : composeMap firstUnit forward = nextUnit)
    (throughFollowing : composeMap nextUnit following = lastUnit) :
    composeMap firstUnit (composeMap forward following) = lastUnit :=
  (congrArg (fun map : DiagramMap A D => composeMap map following) throughForward).trans throughFollowing

namespace Comparison

variable {seed}

theorem forward_identity {alignment : Alignment source source} (comparison : Comparison seed alignment) :
    comparison.forward = RowImage.Strict.id (accepted.freeRows (source.adjoin seed)) :=
  (comparison.forward_unique (RowImage.Strict.id (accepted.freeRows (source.adjoin seed))) rfl).symm

/-- The comparison through a third batch agrees with direct comparison
    over the common seed, with all chosen layout witnesses allowed. -/
theorem forward_compose {last : Batch accepted X} {first : Alignment source target}
    {next : Alignment target last} {direct : Alignment source last}
    (firstComparison : Comparison seed first) (nextComparison : Comparison seed next)
    (directComparison : Comparison seed direct) :
    firstComparison.forward.thenMap nextComparison.forward = directComparison.forward :=
  directComparison.forward_unique (firstComparison.forward.thenMap nextComparison.forward)
    (factor_composite (accepted.unit (source.adjoin seed)) (accepted.unit (target.adjoin seed))
      (accepted.unit (last.adjoin seed)) firstComparison.forward.1 nextComparison.forward.1
      firstComparison.forwardUnit nextComparison.forwardUnit)

end Comparison

private theorem inverse_of_units (initial final : accepted.Rows X)
    (forward : RowImage.Strict (accepted.freeRows initial) (accepted.freeRows final))
    (backward : RowImage.Strict (accepted.freeRows final) (accepted.freeRows initial))
    (throughForward : composeMap (accepted.unit initial) forward.1 = accepted.unit final)
    (throughBackward : composeMap (accepted.unit final) backward.1 = accepted.unit initial) :
    forward.thenMap backward = RowImage.Strict.id (accepted.freeRows initial) := by
  exact strict_unique_at_unit (accepted := accepted) initial (accepted.freeRows initial)
    (accepted.free_is_source_model initial) (accepted.free_separated initial)
    (first := forward.thenMap backward) (next := RowImage.Strict.id (accepted.freeRows initial))
    (factor_composite (accepted.unit initial) (accepted.unit final) (accepted.unit initial)
      forward.1 backward.1 throughForward throughBackward)

/-- Equal assignments up to bijective coordinates yield inverse strict
    comparisons of the canonical free models over their common seed. -/
theorem compare (alignment : Alignment source target) : Nonempty (Comparison seed alignment) := by
  let left := source.adjoin seed
  let right := target.adjoin seed
  obtain ⟨forward, forwardProof⟩ := extend_seed (accepted := accepted) left right (alignment.forwardSeed seed)
  obtain ⟨backward, backwardProof⟩ := extend_seed (accepted := accepted) right left (alignment.backwardSeed seed)
  have forwardUnit : composeMap (accepted.unit left) forward.1 = accepted.unit right := congrArg Sigma.fst forwardProof
  have backwardUnit : composeMap (accepted.unit right) backward.1 = accepted.unit left := congrArg Sigma.fst backwardProof
  exact ⟨⟨forward, backward, forwardProof, backwardProof,
    inverse_of_units left right forward backward forwardUnit backwardUnit,
    inverse_of_units right left backward forward backwardUnit forwardUnit⟩⟩

end

end NatCubical.Glue.Sections.SignatureBatchReplayComparison
