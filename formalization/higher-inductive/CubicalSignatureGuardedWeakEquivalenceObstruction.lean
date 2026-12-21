import CubicalSignatureCarrierAdjointification
import CubicalSignatureTableUniformRoofs
import CubicalSignatureGuardedCarrierReflection

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedWeakEquivalenceObstruction

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open AppendConstruction FiniteRawScope
open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)
open RoofLocalization (Model Strict Functor Inverse)
open GuardedRoofComposition (Denominator)
open CarrierAdjointification (NaturalPath QuasiInverse WeakInverse)
open BrownDenominators (UniformFillers)
open BrownMappingPathDenominators (CarrierKan)

universe m

/-- The support of an admitted constructor is read in the ordinary
category of propositions and implications. -/
def propositionCategory : SortCategory.{0,0} where
  Obj := Prop
  Hom first next := PLift (first → next)
  id _ := ⟨id⟩
  thenDo first next := ⟨next.down ∘ first.down⟩
  id_then _ := Subsingleton.elim _ _
  then_id _ := Subsingleton.elim _ _
  assoc _ _ _ := Subsingleton.elim _ _

private theorem implication_eq {a b : Prop} (first next : propositionCategory.Hom a b) : first = next := by
  cases first
  cases next
  rfl

section Support

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} {header : Table.Checked sorts table}
  {body : Body (J := J) table} {I : Type m} {parts : I → Prefix (C := C) header body}
  (covers : Cover header body parts) (op : header.signature.Operation)

set_option hygiene false in
local notation "Models" => Model covers sortEq

set_option hygiene false in
local notation "Cat" => RoofLocalization.strictCategory covers sortEq

def rowSupport : Functor (Cat) propositionCategory where
  obj model := Nonempty (model.rows.Row op)
  map arrow := ⟨fun present => present.elim (fun row => ⟨arrow.rows.row row⟩)⟩
  map_id _ := implication_eq _ _
  map_comp _ _ := implication_eq _ _

def rowSupport_invertsDenominator {A B : Models} (arrow : Strict covers A B)
    (certified : Denominator covers arrow) : Inverse ((rowSupport covers op).map arrow) := by
  refine ⟨⟨fun present => ?_⟩, implication_eq _ _, implication_eq _ _⟩
  obtain ⟨row⟩ := present
  obtain ⟨source, _⟩ := certified.rows row
  exact ⟨source⟩

theorem rowSupport_not_invertible {A B : Models} (arrow : Strict covers A B)
    (empty : ¬ Nonempty (A.rows.Row op)) (present : Nonempty (B.rows.Row op)) :
    ¬ Nonempty (Inverse ((rowSupport covers op).map arrow)) := by
  rintro ⟨inverse⟩
  exact empty (inverse.inv.down present)

end Support

namespace CheckedStructuralGuard

open BoundSides (CubeSub)
open CoherentTableSeedComparison (space TableMap project discrete componentFunctor)
open ProfileCompiler.Independent
open RawPrefixRecovery.ScopedDependencyAssembly

private def sort : SortCategory.{0,0} where
  Obj := Unit
  Hom _ _ := Bool → Bool
  id _ := id
  thenDo first next := next ∘ first
  id_then _ := rfl
  then_id _ := rfl
  assoc _ _ _ := rfl

private def diagram (carrier : Presheaf.{0}) : Diagram.{0,0,0} sort where
  carrier _ := carrier
  arrow _ := Map.identityMap _
  identity _ := rfl
  compose _ _ _ := rfl

private def chain : DiagramChain DirectedStages.natural sort where
  stage _ := diagram Russell.terminalContext
  advance _ := CoverModels.identity _
  identity _ := rfl
  compose _ _ _ := rfl

private def uniqueRoot : Names Unit PUnit where
  lookup _ := some PUnit.unit
  denotes _ x := PUnit.unit = x
  exact _ _ := ⟨Option.some.inj,congrArg some⟩

private def noNames {A : Type} : Names Unit A where
  lookup _ := none
  denotes _ _ := False
  exact _ _ := by simp

private def names : Names Unit sort.Obj where
  lookup _ := some ()
  denotes _ x := () = x
  exact _ _ := ⟨Option.some.inj,congrArg some⟩

private def table : ProfileCompiler.Table Unit Unit Unit PUnit Unit where
  names := uniqueRoot
  declare _ := .product PUnit noNames (fun _ => .literal () 0) <|
    .product PUnit noNames (fun _ => .literal () 0) <|
      .result noNames (.literal () 0)

private def firstNames : Names Unit (Sum PEmpty PUnit) where
  lookup _ := some (.inr PUnit.unit)
  denotes _ slot := .inr PUnit.unit = slot
  exact _ _ := ⟨Option.some.inj,congrArg some⟩

private def body : Body (J := sort) table where
  arguments _ := .extend (.extend .empty noNames fun _ => none) firstNames
    (fun _ => some ⟨(),0,⟨(),0,(fun _ => false),CubeSub.identity⟩,
      .project () () (fun _ => true) (.var ())⟩)
  IndexLaw _ _ := PEmpty
  index law := law.elim
  Identity := PEmpty
  identity law := law.elim

private def layouts : WrittenLayouts body where
  roots := ConstructorOperands.Layout.unit
  binders _ := .product ConstructorOperands.Layout.unit (.product ConstructorOperands.Layout.unit .result)
  indices := ⟨[],fun a => a.2.2.elim⟩
  cells := FiniteNamedCompiler.Cover.empty

private def sortEq : DecidableEq sort.Obj := inferInstanceAs (DecidableEq Unit)
private def arrowEq (_ _ : Unit) : DecidableEq (Bool → Bool) := fun first next =>
  if low : first false = next false then
    if high : first true = next true then
      .isTrue (funext (fun side => by cases side; exact low; exact high))
    else .isFalse (fun same => high (congrFun same true))
  else .isFalse (fun same => low (congrFun same false))

/-- Actual accepted raw source with two written arguments. -/
def accepted : AdaptiveSequential.Stage (VarLabel := Unit) (Token := Unit) chain names sortEq :=
  ⟨PUnit,Unit,table,body,(layouts.compile chain names sortEq arrowEq).get (by decide)⟩


private def chainOf {J : SortCategory.{0,0}} {S : DirectedStages.{0}}
    {C : DiagramChain.{0,0,0,0} S J} {sorts : Names Unit J.Obj} {sortEq : DecidableEq J.Obj}
    (_ : AdaptiveSequential.Stage (VarLabel := Unit) (Token := Unit) C sorts sortEq) := C

private abbrev actualChain := chainOf accepted

private def namesOf {J : SortCategory.{0,0}} {S : DirectedStages.{0}}
    {C : DiagramChain.{0,0,0,0} S J} {sorts : Names Unit J.Obj} {sortEq : DecidableEq J.Obj}
    (_ : AdaptiveSequential.Stage (VarLabel := Unit) (Token := Unit) C sorts sortEq) := sorts

private abbrev decisionOf {J : SortCategory.{0,0}} {S : DirectedStages.{0}}
    {C : DiagramChain.{0,0,0,0} S J} {sorts : Names Unit J.Obj} {sortEq : DecidableEq J.Obj}
    (_ : AdaptiveSequential.Stage (VarLabel := Unit) (Token := Unit) C sorts sortEq) := sortEq


private noncomputable def scopeSource : ScopedRaw accepted.compiled.headers accepted.body :=
  Classical.choice ((scoped_raw_iff accepted.compiled.headers accepted.body sortEq).mpr
    ⟨accepted.compiled.named, accepted.compiled.read, accepted.compiled.scope,
      accepted.compiled.named.scope_replay sortEq Assembly.classical Assembly.classical_complete accepted.compiled.scope,
      accepted.compiled.guards.2.2.1⟩)

private def retainAll : Selection accepted.compiled.headers accepted.body where
  keeps _ := True
  closed _ _ := True.intro

private theorem foundPrefix :
    ∃ part : PrefixLimits.Prefix (C := actualChain) accepted.compiled.headers accepted.body, part.visible = (fun _ => True) := by
  have original := (whole_check_conditions scopeSource _ sortEq).mp (Option.isSome_of_eq_some accepted.replays)
  have guards := conditions_restrict scopeSource _ sortEq retainAll original
  let checked := accept scopeSource retainAll _ sortEq guards
  obtain ⟨part, same, _, _, _⟩ :=
    PrefixLimits.Prefix.exists_of_compiled
      (header := accepted.compiled.headers) (body := accepted.body) (fun _ => True) checked rfl
      (fun key => key.val) (fun key => key.val)
      (scoped_raw_domain scopeSource retainAll)
      (scoped_raw_index scopeSource retainAll)
      (scoped_raw_cell scopeSource retainAll)
  exact ⟨part,same⟩

private noncomputable def parts (_ : Unit) :
    PrefixLimits.Prefix (C := actualChain) accepted.compiled.headers accepted.body := Classical.choose foundPrefix

private theorem cover : PrefixLimits.Cover accepted.compiled.headers accepted.body parts :=
  PrefixLimits.Cover.of_roots accepted.compiled.headers accepted.body (parts := parts)
    (fun root => ⟨(), congrFun (Classical.choose_spec foundPrefix).symm root ▸ True.intro⟩)
    (fun name => name.elim) (fun name => name.elim)

private theorem joinedCompilation : PrefixLimits.compile (sortEq := sortEq) cover = accepted.compiled :=
  Option.some.inj ((PrefixLimits.compiler_exact (sortEq := sortEq) cover).symm.trans accepted.replays)

private theorem sameWritten : (PrefixLimits.stage (sortEq := sortEq) cover).written = accepted.written := by
  let read (candidate : AdaptiveSequential.Compiled actualChain (namesOf accepted) sortEq accepted.body) :=
    ({ accepted with compiled := candidate }).written
  have keep {first next} (same : first = next) : HEq (read first) (read next) := by
    cases same
    rfl
  exact eq_of_heq (keep joinedCompilation)

private def symbol : accepted.signature.Operation := ⟨PUnit.unit,PUnit.unit⟩

private theorem only_symbol (op : accepted.signature.Operation) : op = symbol := by
  rcases op with ⟨root,alt⟩
  cases root
  cases alt
  rfl

private def firstSlot : (accepted.signature.head symbol).inputs.scope.Variable := .inl (.inr PUnit.unit)
private def secondSlot : (accepted.signature.head symbol).inputs.scope.Variable := .inr PUnit.unit

private theorem slotCube (op : accepted.signature.Operation) (slot : (accepted.signature.head op).inputs.scope.Variable) :
    (accepted.signature.head op).inputs.scope.cube slot = 0 := by
  cases only_symbol op
  rcases slot with (no | first) | next
  · exact no.elim
  · rfl
  · rfl

private theorem resultCube (op : accepted.signature.Operation) : (accepted.signature.head op).cube = 0 := by
  cases only_symbol op
  rfl

private def labels : CoherentTableSeedComparison.Table.{0} := ⟨PUnit, Bool, ⟨false⟩⟩
private def quotient : CoherentTableSeedComparison.Table.{0} := discrete labels.Component
private def relabel (arrow : Bool → Bool) : Map (space labels) (space labels) :=
  (⟨id, fun _ label => arrow label⟩ : TableMap labels labels).cubical

private def sourceDiagram : Diagram.{0,0,0} sort where
  carrier _ := space labels
  arrow := relabel
  identity _ := rfl
  compose _ _ _ := rfl

private abbrev targetDiagram := diagram (space quotient)

private def sourceRows : accepted.Rows sourceDiagram where
  Row _ := PEmpty
  input row _ := row.elim
  output row := row.elim

private def targetPoint (d : Nat) : (space quotient).At d := (PUnit.unit, fun _ => PUnit.unit)

private theorem targetPoint_unique {d : Nat} (point : (space quotient).At d) : point = targetPoint d :=
  Prod.ext (Subsingleton.elim (α := PUnit.{1}) _ _) (funext fun _ => Subsingleton.elim (α := PUnit.{1}) _ _)

private def targetRows : accepted.Rows targetDiagram where
  Row _ := PUnit
  input _ _ := targetPoint _
  output _ := targetPoint _

private theorem guard_shape (guard : (accepted.written.domains.templates chain).Index symbol) :
    (accepted.written.domains.templates chain).test symbol guard =
      .equal (.project (k := ()) (fun _ => false) (.restrict CubeSub.identity (.var secondSlot)))
        (.project (k := ()) (fun _ => true) (.var firstSlot)) := by
  rcases guard with (no | ⟨_, impossible⟩) | ⟨named, present⟩
  · exact no.elim
  · cases impossible
  · cases named
    rfl

private def guardedSlot : (accepted.written.domains.templates chain).Index symbol := .inr ⟨PUnit.unit, rfl⟩

private theorem sourceFunctional : TargetEvaluation.Functional sourceRows := by
  intro op row
  exact row.elim

private theorem sourceGuard_impossible (env : (accepted.signature.head symbol).inputs.scope.Env sourceDiagram)
    (allowed : ((accepted.written.domains.templates chain).test symbol guardedSlot).Holds sourceRows env) : False := by
  rw [guard_shape guardedSlot] at allowed
  obtain ⟨common, left, right⟩ := allowed
  have actualLeft := DemandTerm.Eval.project (k := ()) (fun _ => false) (.restrict CubeSub.identity
    (DemandTerm.Eval.var (R := accepted.signature.profile chain) (records := sourceRows) (env := env) secondSlot))
  have actualRight := DemandTerm.Eval.project (k := ()) (fun _ => true)
    (DemandTerm.Eval.var (R := accepted.signature.profile chain) (records := sourceRows) (env := env) firstSlot)
  have equal := (TargetEvaluation.unique sourceRows env sourceFunctional _ actualLeft left).trans
    (TargetEvaluation.unique sourceRows env sourceFunctional _ actualRight right).symm
  have labels := congrArg (fun actual : (space CheckedStructuralGuard.labels).At 0 => actual.2 Fin.elim0) equal
  exact Bool.noConfusion labels

private theorem sourceFull : accepted.Full sourceRows := by
  refine ⟨⟨sourceFunctional, ?_, ?_⟩, ?_⟩
  · intro op env admitted
    cases only_symbol op
    exact (sourceGuard_impossible env (admitted guardedSlot)).elim
  · intro op row guard
    exact row.elim
  · intro i d law
    cases law with
    | index address => exact address.elim
    | endpoint address _ => exact address.elim

private theorem targetFull : accepted.Full targetRows := by
  refine ⟨⟨fun _ _ _ => rfl, ?_, ?_⟩, ?_⟩
  · intro op env acceptedInput
    exact ⟨PUnit.unit, fun slot => (targetPoint_unique (env slot)).symm⟩
  · intro op row guard
    cases only_symbol op
    rw [guard_shape guard]
    let env : (accepted.signature.head symbol).inputs.scope.Env targetDiagram := fun slot => targetRows.input row slot
    have left := DemandTerm.Eval.project (k := ()) (fun _ => false) (.restrict CubeSub.identity
      (DemandTerm.Eval.var (R := accepted.signature.profile chain) (records := targetRows) (env := env) secondSlot))
    have right := DemandTerm.Eval.project (k := ()) (fun _ => true)
      (DemandTerm.Eval.var (R := accepted.signature.profile chain) (records := targetRows) (env := env) firstSlot)
    exact ⟨targetPoint 0, (targetPoint_unique _ ▸ left), (targetPoint_unique _ ▸ right)⟩
  · intro i d law
    cases law with
    | index address => exact address.elim
    | endpoint address _ => exact address.elim

private noncomputable def sourceModel : Model cover sortEq :=
  ⟨sourceDiagram, sourceRows, sameWritten.symm ▸ sourceFull⟩
private noncomputable def targetModel : Model cover sortEq :=
  ⟨targetDiagram, targetRows, sameWritten.symm ▸ targetFull⟩

private noncomputable def collapse : Strict cover sourceModel targetModel where
  carrier := ⟨fun _ => (project labels).cubical, fun _ _ => rfl⟩
  rows := ⟨fun row => row.elim, fun row => row.elim, fun row => row.elim⟩

private noncomputable def collapseUniform :
    UniformFillers (over := (project labels).cubical) Cofibrations.original :=
  TableUniformRoofs.uniformOfLabels (project labels) ⟨id, rfl, rfl⟩
    (fun _ targetLabel => ⟨false, Subsingleton.elim (α := PUnit.{1}) _ targetLabel⟩) Cofibrations.original

private abbrev point : Presheaf.{0} :=
  ⟨fun _ => PUnit, fun _ _ => PUnit.unit, fun _ => rfl, fun _ _ _ => rfl, fun {_ _} _ {_ _} _ => rfl⟩

private def terminalArrow (carrier : Presheaf.{0}) : Map carrier point :=
  ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩

private def targetToPointUniform : UniformFillers (over := terminalArrow (space quotient)) Cofibrations.original where
  lifts _ _ parameter boundary _ :=
    ⟨targetPoint _, Subsingleton.elim _ _, fun sub active => by
      exact (targetPoint_unique ((space quotient).restrict (targetPoint _) sub)).trans
        (targetPoint_unique (boundary.value sub active)).symm⟩
  natural _ _ _ _ sub _ := targetPoint_unique ((space quotient).restrict (targetPoint _) sub)

private noncomputable def sourceToPointUniform : UniformFillers (over := terminalArrow (space labels)) Cofibrations.original :=
  let composite := collapseUniform.compose targetToPointUniform
  have terminalMap : (project labels).cubical.thenMap (terminalArrow (space quotient)) = terminalArrow (space labels) :=
    Map.equal_of_apply_eq fun {_} _ => rfl
  terminalMap ▸ composite

theorem checked_guarded_fibrant_carriers (slot : sort.Obj) :
    Nonempty (CarrierKan (sourceModel.carrier.carrier slot)) ∧ Nonempty (CarrierKan (targetModel.carrier.carrier slot)) :=
  ⟨⟨sourceToPointUniform.kan⟩, ⟨targetToPointUniform.kan⟩⟩

/-- A carrier section need not extend to a diagram map. Here it
would have to be simultaneously fixed by both constant relabellings. -/
theorem no_reverse_diagram_map : ¬ Nonempty (DiagramMap targetDiagram sourceDiagram) := by
  rintro ⟨reverse⟩
  let read := fun (cube : (space labels).At 0) => cube.2 Fin.elim0
  have low := congrArg read (reverse.commutes (a := ()) (b := ()) (fun _ => false) (targetPoint 0))
  have high := congrArg read (reverse.commutes (a := ()) (b := ()) (fun _ => true) (targetPoint 0))
  exact Bool.noConfusion (low.trans high.symm)

private noncomputable def carrierInverse : QuasiInverse (project labels).cubical := by
  let fibre := collapseUniform.contractedFibres
  have exactCounit : fibre.centre.thenMap (project labels).cubical = Map.identityMap (space quotient) :=
    Map.equal_of_apply_eq fun {_} point => fibre.sectionAt point
  exact ⟨fibre.centre, ⟨fibre.line, fibre.natural, fibre.lower, fibre.upper⟩,
    exactCounit.symm ▸ NaturalPath.constant _⟩

/-- This actual checked structural guard is false before label
collapse and true afterwards. The collapse is a carrier homotopy
equivalence, but no guarded-denominator localization can invert it. -/
theorem guarded_carrierEquivalence_not_invertible :
    (∀ i, Nonempty (WeakInverse (collapse.carrier.component i))) ∧
    (∀ {A B : Model cover sortEq} (arrow : Strict cover A B), Denominator cover arrow →
      Nonempty (Inverse ((rowSupport cover symbol).map arrow))) ∧
    ¬ Nonempty (Inverse ((rowSupport cover symbol).map collapse)) := by
  exact ⟨fun _ => ⟨WeakInverse.ofQuasiInverse carrierInverse⟩,
    fun arrow certificate => ⟨rowSupport_invertsDenominator cover symbol arrow certificate⟩,
    rowSupport_not_invertible cover symbol collapse (fun ⟨row⟩ => row.elim) ⟨PUnit.unit⟩⟩

open GuardedCarrierReflection (localize mapInverse)

/-- The failure occurs in the actual typed-word localization,
where row support descends by the checked universal property. -/
theorem guarded_localization_not_invertible :
    ¬ Nonempty (Inverse ((localize cover sortEq).map collapse)) := by
  rintro ⟨inverse⟩
  apply guarded_carrierEquivalence_not_invertible.2.2
  let read : Functor (GuardedCarrierReflection.guardedLocalization cover sortEq) propositionCategory :=
    GuardedCarrierReflection.Localization.descend (Denominator (sortEq := sortEq) cover)
      (rowSupport (sortEq := sortEq) cover symbol) (rowSupport_invertsDenominator cover symbol)
  exact ⟨mapInverse read inverse⟩

end CheckedStructuralGuard

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedWeakEquivalenceObstruction
