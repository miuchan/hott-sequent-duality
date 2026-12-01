import CubicalSignatureTestRowRigidity
import CubicalSignatureCoherentArityModels
import CubicalSignatureSharedParameterMapping

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps.TestRowRigidity.Example

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open CoherentArityModels
open CoherentArityModels.AcceptedBinary (accepted binaryProfile symbol actualRows actualFull actualSeparated actualStrict)
open CoherentTableSeedComparison (TableMap project_lifts)
open RoofLocalization (Functor Inverse)

private def table (Labels : Type) (inhabitant : Labels) : CoherentTableSeedComparison.Table.{0} :=
  ⟨PUnit,Labels,⟨inhabitant⟩⟩

private def selectedSlot (operation : accepted.signature.Operation) : binaryProfile.Slot operation := by
  rcases operation with ⟨root,branch⟩
  cases root
  cases branch
  exact .inr PUnit.unit

private def repeatSecond (Labels : Type) (inhabitant : Labels) : Algebra binaryProfile where
  carrier _ := table Labels inhabitant
  operation op := ⟨fun _ => PUnit.unit,fun _ labels => labels (selectedSlot op)⟩

private def renameLabels {A B : Type} (f : A → B) (a : A) (b : B) :
    Hom binaryProfile (repeatSecond A a) (repeatSecond B b) where
  atSort _ := ⟨id,fun _ => f⟩
  preserves _ := rfl

private def represented : SortCategory.{1,0} where
  Obj := Algebra binaryProfile
  Hom first next := RowImage.Strict (actualRows first) (actualRows next)
  id model := RowImage.Strict.id (actualRows model)
  thenDo first next := first.thenMap next
  id_then _ := RowImage.Strict.ext (actualSeparated _) rfl
  then_id _ := RowImage.Strict.ext (actualSeparated _) rfl
  assoc _ _ _ := RowImage.Strict.ext (actualSeparated _) rfl

private abbrev one := repeatSecond PUnit.{1} PUnit.unit
private abbrev bits := repeatSecond Bool false

private def pointMap (bit : Bool) : represented.Hom one bits :=
  actualStrict (renameLabels (fun _ => bit) PUnit.unit false)

private def collapse : represented.Hom bits one :=
  actualStrict (renameLabels (fun _ => PUnit.unit) false PUnit.unit)

noncomputable def collapse_certifies : LeftLeg Cofibrations.original collapse.1 :=
  fun _ => project_lifts Cofibrations.original (table Bool false)

/-- Every functor inverting this actual certified map identifies its
    two strict sections, so localization identifies the two maps. -/
theorem localized_maps_coincide {E : SortCategory} (F : Functor represented E)
    (invertsCollapse : Inverse (F.map collapse)) : F.map (pointMap false) = F.map (pointMap true) := by
  apply Inverse.cancel_right invertsCollapse
  have before : represented.thenDo (pointMap false) collapse = represented.thenDo (pointMap true) collapse :=
    RowImage.Strict.ext (actualSeparated _) rfl
  exact (F.map_comp (pointMap false) collapse).symm.trans
    ((congrArg F.map before).trans (F.map_comp (pointMap true) collapse))

private def row : (actualRows one).Row symbol := fun _ => (PUnit.unit,fun _ => PUnit.unit)

theorem strict_test_components_differ :
    (Quot.mk (Components.Connected (global (actualRows one) (actualRows bits)) 0)
      (Cell.fromStrict (pointMap false)) :
      (Components.presheaf (global (actualRows one) (actualRows bits))).At 0) ≠
    Quot.mk _ (Cell.fromStrict (pointMap true)) := by
  apply strict_different_component (actualFull bits).1.functional row
  intro same
  have labels := congrArg (fun output => output.2 Fin.elim0) same
  exact Bool.noConfusion labels


section ActualRoofs

open ProfileCompiler.Independent
open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)
open AppendConstruction
open RawPrefixRecovery.ScopedDependencyAssembly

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

private abbrev sortEq := decisionOf accepted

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

private noncomputable def toModel (model : Algebra binaryProfile) : RoofLocalization.Model cover sortEq :=
  ⟨_, actualRows model, sameWritten.symm ▸ actualFull model⟩

private noncomputable def toFullCategory :
    Functor represented (RoofLocalization.strictCategory cover sortEq) where
  obj := toModel
  map arrow := ⟨arrow.1,arrow.2⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private noncomputable def localized :
    Functor represented (RoofLocalization.roofCategory cover sortEq Cofibrations.original) :=
  toFullCategory.comp (RoofLocalization.graph cover Cofibrations.original)

/-- The graph functor of the actual full-model roof localization
    identifies the two sections of the certified collapse. -/
theorem same_ambient_roof_class :
    localized.map (pointMap false) = localized.map (pointMap true) :=
  localized_maps_coincide localized
    (RoofLocalization.graph_inverts cover Cofibrations.original (toFullCategory.map collapse) collapse_certifies)

end ActualRoofs

section SharedTests

open BoundSides (CubeSub)
open VertexLabelKernel (Vertex evaluate pre pre_congruent evaluate_subst)

private theorem sharedSlotDegree (op : accepted.signature.Operation) (slot : binaryProfile.Slot op) :
    (accepted.signature.head op).cube = (accepted.signature.head op).inputs.scope.cube slot := by
  rcases op with ⟨root, alt⟩
  cases root
  cases alt
  rcases slot with (absent | first) | second
  · exact absent.elim
  · rfl
  · rfl

def sharedFrame : SharedParameter.Frame accepted.signature :=
  fun op slot => sharedSlotDegree op slot ▸ CubeSub.identity

theorem shared_binary_functional (d : Nat) :
    TargetEvaluation.Functional (SharedParameter.records sharedFrame (actualRows one) d) := by
  apply (SharedParameter.functional_iff (actualFull one).1.functional).mpr
  intro op _ first next agrees
  rcases op with ⟨root, alt⟩
  cases root
  cases alt
  have read := agrees (selectedSlot symbol)
  exact ((representable d).identity first).symm.trans (read.trans ((representable d).identity next))

private def parameterAt {d : Nat} (time : (representable 1).At d) (vertex : Vertex d) : Bool :=
  Quot.lift (fun cube : CubeSub 1 d => evaluate vertex (cube 0))
    (fun _ _ same => congrFun (pre_congruent same vertex) 0) time

private theorem parameterAt_natural {d e : Nat} (time : (representable 1).At d)
    (sub : CubeSub d e) (vertex : Vertex e) :
    parameterAt time (pre sub vertex) = parameterAt ((representable 1).restrict time sub) vertex := by
  induction time using Quot.ind with
  | mk cube => exact (evaluate_subst (cube 0) sub vertex).symm

private abbrev carrierOfRows {X} (_ : accepted.Rows X) := X

private def sharedValue : DiagramMap (Tests.diagram (carrierOfRows (actualRows one)) 1)
    (carrierOfRows (actualRows bits)) where
  component _ := ⟨fun point => (PUnit.unit, parameterAt point.2),
    fun point sub => Prod.ext rfl (funext (parameterAt_natural point.2 sub))⟩
  commutes _ _ := rfl

/-- A single interval parameter, read at the two actual constructor
inputs and its output, gives the missing map cube. -/
def sharedLine : SharedParameter.Cell sharedFrame (actualRows one) (actualRows bits) 1 where
  value := sharedValue
  rows :=
    { row := fun {op} entry slot => (sharedValue.component _).apply
        ((SharedParameter.records sharedFrame (actualRows one) 1).input entry slot)
      input := fun _ _ => rfl
      output := by
        intro op entry
        rcases op with ⟨root, alt⟩
        cases root
        cases alt
        let slot := selectedSlot symbol
        have agrees := (entry.property slot).trans ((representable 1).identity _)
        change (PUnit.unit, parameterAt (entry.val.inputs slot)) = (PUnit.unit, parameterAt entry.val.output)
        exact Prod.ext rfl (congrArg (fun time => parameterAt time) agrees) }

theorem sharedLine_endpoint (bit : Bool) :
    sharedLine.pull (CubeSub.close bit) = SharedParameter.Cell.constant (pointMap bit) := by
  have values : (sharedLine.pull (CubeSub.close bit)).value =
      ((SharedParameter.Cell.constant (pointMap bit) : SharedParameter.Cell sharedFrame (actualRows one) (actualRows bits) 0)).value := by
    apply DiagramMap.ext_components
    rintro sort d ⟨⟨⟨⟩, labels⟩, time⟩
    change (PUnit.unit, parameterAt (((Tests.change (carrierOfRows (actualRows one)) (CubeSub.close bit)).component
      sort).apply ((PUnit.unit, labels), time)).2) = (PUnit.unit, fun _ => bit)
    refine Prod.ext (by rfl) ?_
    funext vertex
    induction time using Quot.ind with
    | mk cube => cases bit <;> rfl
  apply SharedParameter.Cell.ext values
  intro op entry
  apply actualSeparated bits
  intro slot
  exact ((sharedLine.pull (CubeSub.close bit)).rows.input entry slot).trans
    ((congrArg (fun map : DiagramMap _ _ => (map.component _).apply
      ((SharedParameter.records sharedFrame (actualRows one) 0).input entry slot)) values).trans
      ((SharedParameter.Cell.constant (pointMap bit) : SharedParameter.Cell sharedFrame _ _ 0).rows.input entry slot).symm)

theorem shared_test_components_agree :
    Components.Connected (SharedParameter.global sharedFrame (actualRows one) (actualRows bits)) 0
      (SharedParameter.Cell.constant (pointMap false)) (SharedParameter.Cell.constant (pointMap true)) := by
  have path := Components.Connected.edge (A := SharedParameter.global sharedFrame (actualRows one) (actualRows bits))
    (d := 0) sharedLine
  change Components.Connected (SharedParameter.global sharedFrame (actualRows one) (actualRows bits)) 0
    (sharedLine.pull (CubeSub.close false)) (sharedLine.pull (CubeSub.close true)) at path
  rwa [sharedLine_endpoint false, sharedLine_endpoint true] at path

theorem comparison_not_injective_on_components :
    ¬ Function.Injective (@(Components.ofMap
      (SharedParameter.restrictIndependent sharedFrame (actualRows one) (actualRows bits))).apply 0) := by
  intro injective
  apply strict_test_components_differ
  apply injective
  exact Quot.sound shared_test_components_agree

end SharedTests

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps.TestRowRigidity.Example
