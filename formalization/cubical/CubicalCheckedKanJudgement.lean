import CubicalCheckedBoxComparison

namespace NatCubical.Glue.Sections.CheckedKanJudgement

open BoundSides (CubeSub)
open AnnotatedJudgementCheck (Language CodedMap RawBox Row)
open ScheduledRussellProducts (Small)
open JudgementCompiler (Value JudgementResult)

variable {source target : Language} {coded : CodedMap source target}
variable {context : Presheaf.{0}} {type : Small.{0} context} {parameter : Map target.family context}
variable (model : FamilyMap coded.map type.family.projection parameter)
variable {raw : RawBox source target d} (checked : RawBox.Checked coded raw)

abbrev actualBox : Box type.family.projection d := model.mapBox checked.box

/-- The semantic box receives the independently scheduled reads of
all finite input fields, keeping their exact prescribed dependencies. -/
def fields : ScheduledKanBox.Fields (actualBox model checked) where
  cap := checked.cap.compile.map (fun read => ⟨model.value.apply read.val, congrArg model.value.apply read.property⟩)
  side := checked.sides.compile.map (fun read =>
    ⟨read.val.map model.value, congrArg (fun wall => wall.map model.value) read.property⟩)

def output := ScheduledKanBox.chosen type.kan (actualBox model checked) checked.allowed

def graph : ReadyCuts.Rooted (ScheduledKanBox.UpperMember (actualBox model checked)) :=
  ScheduledKanBox.compile (fields model checked) type.kan checked.allowed

theorem graph_canonical : (graph model checked).canonical = output model checked :=
  ScheduledKanBox.compile_canonical _ _ _

/-- The checked composition can itself be an input to a dependent
eliminator without discharging or recomputing its typing index. -/
def derive : Value type.family.total (output model checked).val :=
  .ready ((graph model checked).certified.map fun computed =>
    ⟨computed.val.val, congrArg Subtype.val (computed.property.trans (graph_canonical model checked))⟩)

def compile (formation : FormationCompiler.Derivation context type) :
    ReadyCuts.Rooted (JudgementResult (actualBox model checked).upper (output model checked).val) :=
  JudgementCompiler.compileJudgement formation (derive model checked) (output model checked).property

theorem compile_terminal (formation : FormationCompiler.Derivation context type)
    {state : ReadyCuts.State (compile model checked formation).program}
    (reaches : ReadyCuts.Reaches (ReadyCuts.initial (compile model checked formation).program) state)
    (terminal : ReadyCuts.Terminal state) :
    let job := compile model checked formation
    (state.values job.root).map (cast job.resultType) =
      some ⟨type, (output model checked).val, (output model checked).property, rfl, HEq.rfl⟩ :=
  JudgementCompiler.judgement_terminal formation (derive model checked) (output model checked).property reaches terminal

/-- Consume the compiled value, its actual type and its upper fibre in
the next scheduled rule. -/
def cut {result : Type 1} (formation : FormationCompiler.Derivation context type)
    (use : ReadyCuts.Rooted (JudgementResult (actualBox model checked).upper (output model checked).val → result)) :
    ReadyCuts.Rooted result :=
  (compile model checked formation).map₂ use (fun judgement continuation => continuation judgement)

theorem cut_terminal {result : Type 1} (formation : FormationCompiler.Derivation context type)
    (use : ReadyCuts.Rooted (JudgementResult (actualBox model checked).upper (output model checked).val → result))
    {state : ReadyCuts.State (cut model checked formation use).program}
    (reaches : ReadyCuts.Reaches (ReadyCuts.initial (cut model checked formation use).program) state)
    (terminal : ReadyCuts.Terminal state) :
    let job := cut model checked formation use
    (state.values job.root).map (cast job.resultType) =
      some (use.canonical ⟨type, (output model checked).val, (output model checked).property, rfl, HEq.rfl⟩) := by
  exact ((cut model checked formation use).terminal_value reaches terminal).trans (congrArg some (by
    rw [cut, ReadyCuts.Rooted.canonical_map₂]
    exact congrArg use.canonical
      (JudgementCompiler.judgement_canonical formation (derive model checked) (output model checked).property)))

abbrev AcceptedJudgement (context : Presheaf.{0}) (type : Small.{0} context) (d : Nat) :=
  (index : context.At d) ×
    ((member : type.family.total.At d) × ReadyCuts.Rooted (JudgementResult index member))

/-- A single finite entry point for checked heterogeneous composition
over any formed family with the chosen original-face Kan structure. -/
def checkAndCompile (raw : RawBox source target d) (formation : FormationCompiler.Derivation context type) :
    Option (AcceptedJudgement context type d) :=
  (raw.checkBox coded).map fun input =>
    ⟨(actualBox model input).upper, (output model input).val, compile model input formation⟩

theorem checkAndCompile_accepted (raw : RawBox source target d)
    (formation : FormationCompiler.Derivation context type) :
    (checkAndCompile model raw formation).isSome = true ↔ RawBox.Valid coded raw := by
  rw [checkAndCompile, Option.isSome_map, RawBox.checkBox_accepted, RawBox.check_iff]

private abbrev rowAt (row : Row source d) (sub : CubeSub d e) : type.family.total.At (e+1) :=
  type.family.total.restrict (model.value.apply (source.denote row.line)) sub.lift

/-- The boundary conditions are phrased entirely in the actual formed
family, including agreement along the entire newly bound dimension. -/
structure ActualBoundary (raw : RawBox source target d) : Prop where
  capAt : type.family.projection.apply (model.value.apply (source.denote raw.cap)) =
    context.restrict (parameter.apply (target.denote raw.parameter)) (CubeSub.close false)
  lower : ∀ row ∈ raw.rows, ∀ {e} (sub : CubeSub d e), (Extent.formula row.guard).holds sub →
    type.family.total.restrict (rowAt model row sub) (CubeSub.close false) =
      type.family.total.restrict (model.value.apply (source.denote raw.cap)) sub
  overLine : ∀ row ∈ raw.rows, ∀ {e} (sub : CubeSub d e), (Extent.formula row.guard).holds sub →
    type.family.projection.apply (rowAt model row sub) =
      context.restrict (parameter.apply (target.denote raw.parameter)) sub.lift
  agrees : raw.rows.Pairwise (fun first next => ∀ {e} (sub : CubeSub d e),
    (Extent.formula first.guard).holds sub → (Extent.formula next.guard).holds sub →
      rowAt model first sub = rowAt model next sub)

/-- Boundary checking is complete for the actual interpretation when
both maps reflect equality on the given codes. -/
theorem check_iff_actual (raw : RawBox source target d)
    (reflectParameter : ∀ {size} {x y : target.family.At size}, parameter.apply x = parameter.apply y → x = y)
    (reflectValue : ∀ {size} {x y : source.family.At size}, model.value.apply x = model.value.apply y → x = y) :
    raw.check coded = true ↔ ActualBoundary model raw := by
  rw [RawBox.check_iff]
  constructor
  · intro valid
    constructor
    · rw [model.over, parameter.natural]
      exact congrArg parameter.apply valid.capAt
    · intro row listed e sub active
      unfold rowAt
      rw [model.value.natural (source.denote row.line) sub.lift, model.value.natural, model.value.natural]
      exact congrArg model.value.apply (valid.lower row listed sub active)
    · intro row listed e sub active
      unfold rowAt
      rw [model.value.natural, model.over, parameter.natural]
      exact congrArg parameter.apply (valid.overLine row listed sub active)
    · apply valid.agrees.imp
      intro first next same e sub onFirst onNext
      unfold rowAt
      rw [model.value.natural, model.value.natural]
      exact congrArg model.value.apply (same sub onFirst onNext)
  · intro actual
    constructor
    · apply reflectParameter
      have same := actual.capAt
      rw [model.over, parameter.natural] at same
      exact same
    · intro row listed e sub active
      apply reflectValue
      have same := actual.lower row listed sub active
      unfold rowAt at same
      rw [model.value.natural (source.denote row.line) sub.lift, model.value.natural, model.value.natural] at same
      exact same
    · intro row listed e sub active
      apply reflectParameter
      have same := actual.overLine row listed sub active
      unfold rowAt at same
      rw [model.value.natural, model.over, parameter.natural] at same
      exact same
    · apply actual.agrees.imp
      intro first next same e sub onFirst onNext
      apply reflectValue
      have agreement := same sub onFirst onNext
      unfold rowAt at agreement
      rw [model.value.natural, model.value.natural] at agreement
      exact agreement

theorem actualBox_reindex (sub : CubeSub d e) (pulled : RawBox.Checked coded (raw.reindex sub)) :
    (actualBox model checked).pull sub = actualBox model pulled := by
  rw [FamilyMap.mapBox_pull, ← checked.reindex_box sub pulled]

theorem output_reindex (sub : CubeSub d e) (pulled : RawBox.Checked coded (raw.reindex sub)) :
    type.family.total.restrict (output model checked).val sub = (output model pulled).val := by
  refine (type.kan.natural (actualBox model checked) checked.allowed sub).trans ?_
  exact type.kan.compose_equal (actualBox_reindex model checked sub pulled) _ _

theorem output_onRow (row : Row source d) (listed : row ∈ raw.rows)
    (sub : CubeSub d e) (active : (Extent.formula row.guard).holds sub) :
    type.family.total.restrict (output model checked).val sub =
      type.family.total.restrict (type.family.total.restrict
        (model.value.apply (source.denote row.line)) sub.lift) (CubeSub.close true) := by
  have here := (checked.extent_exact sub).mpr ⟨row, listed, active⟩
  have exactSide := type.kan.onSide (actualBox model checked) checked.allowed sub here
  change type.family.total.restrict (output model checked).val sub =
    type.family.total.restrict (model.value.apply (checked.box.side.value sub here)) (CubeSub.close true) at exactSide
  rw [checked.row_exact sub here row listed active] at exactSide
  simp only [JudgementCompiler.wallLine, model.value.natural] at exactSide
  rw [model.value.natural (source.denote row.line) sub.lift, model.value.natural]
  exact exactSide

theorem output_equal_presentations {next : RawBox source target d} (other : RawBox.Checked coded next)
    (same : CheckedBoxComparison.compare raw next = true) :
    (output model checked).val = (output model other).val :=
  CheckedBoxComparison.compare_compose checked other same model type.kan

section Pullback

variable {new : Presheaf.{0}} (change : Map new context) (newParameter : Map target.family new)
  (original : FamilyMap coded.map type.family.projection (newParameter.thenMap change))

private theorem codedParameter (value : source.family.At d) :
    type.family.projection.apply (original.value.apply value) =
      change.apply (newParameter.apply (coded.map.apply value)) :=
  original.over value

private def liftCodedMap {liftedFamily : Presheaf.{0}} {liftedOver : Map liftedFamily new}
    {project : FamilyMap liftedOver type.family.projection change} (lift : project.Lift) :
    FamilyMap coded.map liftedOver newParameter where
  value := {
    apply := fun value => lift.lift (newParameter.apply (coded.map.apply value))
      (original.value.apply value) (codedParameter change newParameter original value)
    natural := by
      intro d e value sub
      apply lift.ext
      · rw [← liftedOver.natural, lift.lift_parameter, lift.lift_parameter]
        rw [newParameter.natural, coded.map.natural]
      · rw [← project.value.natural, lift.lift_value, lift.lift_value]
        exact original.value.natural value sub
  }
  over value := lift.lift_parameter _ _ (codedParameter change newParameter original value)

/-- The coded input retains the same actual member when its displayed
type is pulled through the supplied factorization of the parameter map. -/
def pullInterpretation :
    FamilyMap coded.map (type.reindex change).family.projection newParameter :=
  liftCodedMap change newParameter original (type.family.reindexLift change)

theorem pullInterpretation_projects :
    (pullInterpretation change newParameter original).thenFamily (type.family.reindexFamilyMap change) = original := by
  apply FamilyMap.equal_of_value_eq
  intro d value
  exact (type.family.reindexLift change).lift_value _ _ (original.over value)

theorem output_pullback {raw : RawBox source target d} (checked : RawBox.Checked coded raw) :
    (type.family.reindexFamilyMap change).value.apply
      (output (pullInterpretation change newParameter original) checked).val = (output original checked).val := by
  refine (type.reindex_preserves change (actualBox (pullInterpretation change newParameter original) checked)
    checked.allowed).trans ?_
  apply type.kan.compose_equal _ checked.allowed checked.allowed
  exact (FamilyMap.mapBox_then (pullInterpretation change newParameter original)
    (type.family.reindexFamilyMap change) checked.box).trans
    (congrArg (fun interpretation => interpretation.mapBox checked.box)
      (pullInterpretation_projects change newParameter original))

end Pullback

namespace Example

open AnnotatedJudgementCheck (natLanguage terminalLanguage natOver)
open PresheafNat (terminal fibrantNat)

private def coordinate : BoundSides.Dimension 1 := .literal 0 true
private def box : RawBox natLanguage terminalLanguage 1 :=
  ⟨(), .numeral 3, [⟨coordinate, .next (.numeral 2)⟩]⟩

private def natInterpretation : FamilyMap natOver.map fibrantNat.family.projection (Map.identityMap terminal) :=
  FamilyMap.identityFamily fibrantNat.family.projection

#guard (checkAndCompile natInterpretation box (.given fibrantNat)).isSome

private def accepted := box.certify natOver rfl

theorem selected : (show Nat from (output natInterpretation accepted).val.2) = 3 := rfl

end Example
end NatCubical.Glue.Sections.CheckedKanJudgement
