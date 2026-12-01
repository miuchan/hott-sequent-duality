import CubicalOpenNamedComposition

namespace NatCubical.Glue.Sections.OpenNamedElimination

open BoundSides (CubeSub)
open AnnotatedJudgementCheck (Language CodedMap RawBox Row)
open ComposedKanInference (Family)
open ComposedKanInference.NestedSystems.OpenPrograms (Environment)
open RecursiveKanJudgements (Codes)
open ScheduledRussellProducts (Small)
open NamedKernelPullback (PullCode pullCodes denotesSite denotesSource)
open OpenDependentResult (Motive)
open OpenNamedComposition (Input Output Source)
open ReadyCuts (Rooted Process)
open JudgementCompiler (ValueAt)

variable {context : Presheaf.{0}} {first next : Small context}

/-- Pull a map over the identity to a map over the identity in a new
context. The action uses the actual operand and its actual parameter. -/
def pullMap (map : FamilyMap first.family.projection next.family.projection (Map.identityMap context))
    {new : Presheaf.{0}} (change : Map new context) :
    FamilyMap (first.reindex change).family.projection (next.reindex change).family.projection
      (Map.identityMap new) := by
  let source := first.family.reindexFamilyMap change
  let target := next.family.reindexFamilyMap change
  let lift := next.family.reindexLift change
  let applyMap : ∀ {d}, (first.reindex change).family.total.At d →
      (next.reindex change).family.total.At d := fun member =>
    lift.lift member.1 (map.value.apply (source.value.apply member)) (map.over _)
  refine ⟨⟨@applyMap, ?_⟩, fun _ => rfl⟩
  intro d e member sub
  apply lift.ext
  · rfl
  · change target.value.apply ((next.reindex change).family.total.restrict (applyMap member) sub) =
      target.value.apply (applyMap ((first.reindex change).family.total.restrict member sub))
    have project {k} (value : (first.reindex change).family.total.At k) :
        target.value.apply (applyMap value) = map.value.apply (source.value.apply value) :=
      lift.lift_value _ _ _
    erw [← target.value.natural, project, project, map.value.natural, source.value.natural]
    rfl

theorem pullMap_projects (map : FamilyMap first.family.projection next.family.projection (Map.identityMap context))
    {new : Presheaf.{0}} (change : Map new context) (member : (first.reindex change).family.total.At d) :
    (next.family.reindexFamilyMap change).value.apply ((pullMap map change).value.apply member) =
      map.value.apply ((first.family.reindexFamilyMap change).value.apply member) :=
  (next.family.reindexLift change).lift_value _ _ (map.over ((first.family.reindexFamilyMap change).value.apply member))

/-- A strict comparison with the chosen Kan operations remains strict
after pulling both over the same runtime name. -/
theorem pullMap_preserves (map : FamilyMap first.family.projection next.family.projection (Map.identityMap context))
    (strict : map.Preserves first.kan next.kan) {new : Presheaf.{0}} (change : Map new context) :
    (pullMap map change).Preserves (first.reindex change).kan (next.reindex change).kan := by
  intro d box allowed
  let source := first.family.reindexFamilyMap change
  let target := next.family.reindexFamilyMap change
  let after := pullMap map change
  apply (next.family.reindexLift change).ext
  · have over : (next.reindex change).family.projection.apply
        (after.value.apply ((first.reindex change).kan.compose box allowed)) =
      (first.reindex change).family.projection.apply ((first.reindex change).kan.compose box allowed) :=
      after.over _
    exact (over.trans ((first.reindex change).kan.atUpper box allowed)).trans
      ((next.reindex change).kan.atUpper (after.mapBox box) allowed).symm
  · have boxes : target.mapBox (after.mapBox box) = map.mapBox (source.mapBox box) := by
      apply Box.ext_components
      · rfl
      · rfl
      · exact pullMap_projects map change box.cap
      · intro e sub active _
        exact pullMap_projects map change (box.side.value sub active)
    exact (pullMap_projects map change _).trans
      ((congrArg map.value.apply (first.reindex_preserves change box allowed)).trans
        ((strict (source.mapBox box) allowed).trans
          ((next.kan.compose_equal boxes.symm _ _).trans (next.reindex_preserves change _ allowed).symm)))

/-- A presented native unary rule over a common base. -/
structure Rule {lang : Language} {first next : Small lang.family}
    (inputs : Codes lang first) (outputs : Codes lang next) where
  semantic : FamilyMap first.family.projection next.family.projection (Map.identityMap lang.family)
  code : ∀ {d}, inputs.Code d → outputs.Code d
  sound : ∀ {d} (input : inputs.Code d), outputs.denote (code input) = semantic.value.apply (inputs.denote input)

namespace Rule

variable {lang : Language} {first next : Small lang.family}
  {inputs : Codes lang first} {outputs : Codes lang next} (rule : Rule inputs outputs)

def pull {new : Language} (change : CodedMap new lang) :
    Rule (pullCodes change inputs) (pullCodes change outputs) where
  semantic := pullMap rule.semantic change.map
  code input := ⟨input.site, rule.code input.source,
    (congrArg next.family.projection.apply (rule.sound input.source)).trans
      ((rule.semantic.over _).trans input.over)⟩
  sound input := by
    apply (next.family.reindexLift change.map).ext
    · exact (denotesSite change outputs _).trans (denotesSite change inputs input).symm
    · exact (denotesSource change outputs _).trans
        ((rule.sound input.source).trans ((congrArg rule.semantic.value.apply (denotesSource change inputs input).symm).trans
          (pullMap_projects rule.semantic change.map _).symm))

theorem pull_strict {new : Language} (change : CodedMap new lang)
    (strict : rule.semantic.Preserves first.kan next.kan) :
    (rule.pull change).semantic.Preserves (first.reindex change.map).kan (next.reindex change.map).kan :=
  pullMap_preserves rule.semantic strict change.map

end Rule

variable {domain : Family} {source target : Motive domain}

abbrev NativeRule (source target : Motive domain) := Rule source.codes target.codes

/-- The certified operand is the actual upper member read from the
guarded composition, in the Russell family that member names. -/
def afterRule (rule : NativeRule source target) (input : Output source d) :=
  rule.pull (Motive.named input.upperStored)

structure Result (source target : Motive domain) (d : Nat) where
  input : Output source d
  code : (target.selected input.upperStored).Code d
  member : ValueAt ((target.selected input.upperStored).codes.denote code)
  generic : (target.selected input.upperStored).type.family.projection.apply member.val = genericCube d

namespace Result

def project (result : Result source target d) : target.family.At d :=
  (target.type.family.reindexFamilyMap (nameMap result.input.upperStored.val)).value.apply result.member.val

def targetType (result : Result source target d) : RussellCode.{0} d :=
  target.type.classify.apply result.input.upperStored.val

theorem atParameter (result : Result source target d) :
    target.type.family.projection.apply result.project = result.input.upperStored.val :=
  ((target.type.family.reindexFamilyMap (nameMap result.input.upperStored.val)).over result.member.val).trans
    ((congrArg (nameMap result.input.upperStored.val).apply result.generic).trans (nameMap_generic _))

end Result

/-- A new elimination graph contains the saved actual operand and
performs the pulled native rule, so it need not replay the box. -/
def compile (rule : NativeRule source target) (input : Output source d) :
    Rooted (ValueAt ((target.selected input.upperStored).codes.denote ((afterRule rule input).code input.upperCode))) :=
  let native := afterRule rule input
  let operand : JudgementCompiler.Value (source.selected input.upperStored).type.family.total input.upperMember :=
    .ready (.atom ⟨input.upperMember, rfl⟩)
  ((native.sound input.upperCode).symm ▸ operand.mapped native.semantic.value : JudgementCompiler.Value
    (target.selected input.upperStored).type.family.total _).compile

private def read (rule : NativeRule source target) (input : Output source d)
    (member : ValueAt ((target.selected input.upperStored).codes.denote ((afterRule rule input).code input.upperCode))) :
    Result source target d :=
  ⟨input, (afterRule rule input).code input.upperCode, member,
    (congrArg (target.selected input.upperStored).type.family.projection.apply member.property).trans
      (denotesSite (Motive.named input.upperStored) target.codes _)⟩

theorem read_beta (rule : NativeRule source target) (input : Output source d)
    (member : ValueAt ((target.selected input.upperStored).codes.denote ((afterRule rule input).code input.upperCode))) :
    (read rule input member).project = rule.semantic.value.apply input.project := by
  let change := Motive.named input.upperStored
  exact (congrArg (target.type.family.reindexFamilyMap change.map).value.apply
      (member.property.trans ((afterRule rule input).sound input.upperCode))).trans
    ((pullMap_projects rule.semantic change.map input.upperMember).trans
      (congrArg rule.semantic.value.apply input.upper_read))

def execute (rule : NativeRule source target) (box : Source source Γ d) (env : Environment Γ (d+1))
    (sub : CubeSub d e) : Process.{0,0} (Option (Result source target e)) :=
  (box.execute env sub).checkedBind fun input => .visit (compile rule input) fun member =>
    .done (some (read rule input member))

theorem execute_success (rule : NativeRule source target) (box : Source source Γ d) (env : Environment Γ (d+1))
    (sub : CubeSub d e) {input : Output source e} (found : (box.execute env sub).run = some input) :
    ∃ result : Result source target e, (execute rule box env sub).run = some result ∧ result.input = input ∧
      result.project = rule.semantic.value.apply input.project := by
  refine ⟨read rule input (compile rule input).canonical, ?_, rfl, read_beta rule input _⟩
  rw [Process.run_exact, execute, Process.result_checkedBind, ← Process.run_exact, found]
  rfl

theorem execute_beta (rule : NativeRule source target) (box : Source source Γ d) (env : Environment Γ (d+1))
    (sub : CubeSub d e) :
    (execute rule box env sub).run.map Result.project =
      (box.lexical env sub).map (fun input => rule.semantic.value.apply input.2) := by
  rw [← box.beta, Option.map_map, Process.run_exact, execute, Process.result_checkedBind, ← Process.run_exact]
  cases (box.execute env sub).run with
  | none => rfl
  | some input => exact congrArg some (read_beta rule input _)

/-- Recheck the guarded producer and its native eliminator after an
independent signed probe. The result retains the exact new target
Russell code, including its chosen Kan structure. -/
theorem execute_recheck (rule : NativeRule source target) (box : Source source Γ d) (env : Environment Γ (d+1))
    (sub : CubeSub d e) (probe : CubeSub e f) {old : Result source target e}
    (found : (execute rule box env sub).run = some old) :
    ∃ next : Result source target f,
      (execute rule (box.reindex sub) (env.reindex sub.lift) probe).run = some next ∧
      next.project = target.family.restrict old.project probe ∧
      next.targetType = old.targetType.reindex (cubeMap probe) := by
  rw [Process.run_exact, execute, Process.result_checkedBind, ← Process.run_exact] at found
  cases firstRun : (box.execute env sub).run with
  | none => rw [firstRun] at found; contradiction
  | some input =>
    rw [firstRun] at found
    change some (read rule input (compile rule input).canonical) = some old at found
    have actual := Option.some.inj found
    subst old
    obtain ⟨after, prepared, sameLine, sameValue, _⟩ := box.recheck env sub probe firstRun
    obtain ⟨next, completed, used, reduced⟩ :=
      execute_success rule (box.reindex sub) (env.reindex sub.lift) probe prepared
    refine ⟨next, completed, ?_, ?_⟩
    · exact reduced.trans ((congrArg rule.semantic.value.apply sameValue).trans
        ((rule.semantic.value.natural input.project probe).symm.trans
          (congrArg (fun value => target.family.restrict value probe) (read_beta rule input _).symm)))
    · have endpoint : after.upperStored.val = domain.restrict input.upperStored.val probe :=
        (congrArg (fun line => domain.restrict line (CubeSub.close true)) sameLine).trans
          (Box.end_restrict input.line.val probe true).symm
      exact (congrArg (fun value : Output source f => target.type.classify.apply value.upperStored.val) used).trans
        ((congrArg target.type.classify.apply endpoint).trans (target.type.classify.natural _ probe).symm)

section StrictComposition

variable (rule : NativeRule source target)

private def mapRow (row : Row source.codes.language d) : Row target.codes.language d :=
  ⟨row.guard, rule.code row.line⟩

def mapBoundary (input : Input source d) : Input target d :=
  ⟨rule.code input.cap, input.rows.map (mapRow rule)⟩

private theorem mapped_restrict (code : source.family.Code d) (sub : CubeSub d e) :
    target.family.restrict (target.codes.denote (rule.code code)) sub =
      rule.semantic.value.apply (source.family.restrict (source.codes.denote code) sub) :=
  (congrArg (fun value => target.family.restrict value sub) (rule.sound code)).trans
    (rule.semantic.value.natural _ sub)

theorem mapBoundary_valid {input : Input source d} {parameter : domain.Code (d+1)}
    (valid : input.Valid parameter) : (mapBoundary rule input).Valid parameter := by
  constructor
  constructor
  · exact (congrArg target.type.family.projection.apply (rule.sound input.cap)).trans
      ((rule.semantic.over _).trans valid.boundary.capAt)
  · intro row listed e sub active
    obtain ⟨old, mem, rfl⟩ := List.mem_map.mp listed
    change target.family.restrict
        (target.family.restrict (target.codes.denote (rule.code old.line)) sub.lift) (CubeSub.close false) =
      target.family.restrict (target.codes.denote (rule.code input.cap)) sub
    have lower := valid.boundary.lower old mem sub active
    exact (congrArg (fun value => target.family.restrict value (CubeSub.close false))
        (mapped_restrict rule old.line sub.lift)).trans
      ((rule.semantic.value.natural _ _).trans
        ((congrArg rule.semantic.value.apply lower).trans (mapped_restrict rule input.cap sub).symm))
  · intro row listed e sub active
    obtain ⟨old, mem, rfl⟩ := List.mem_map.mp listed
    exact (congrArg target.type.family.projection.apply (mapped_restrict rule old.line sub.lift)).trans
      ((rule.semantic.over _).trans (valid.boundary.overLine old mem sub active))
  · change (input.rows.map (mapRow rule)).Pairwise _
    rw [List.pairwise_map]
    apply valid.boundary.agrees.imp
    intro first next agree e sub onFirst onNext
    exact (mapped_restrict rule first.line sub.lift).trans
      ((congrArg rule.semantic.value.apply (agree sub onFirst onNext)).trans
        (mapped_restrict rule next.line sub.lift).symm)

theorem mapBoundary_box {input : Input source d} {parameter : domain.Code (d+1)}
    (valid : input.Valid parameter) :
    rule.semantic.mapBox (OpenNamedComposition.checkedRaw input valid).box =
      (OpenNamedComposition.checkedRaw (mapBoundary rule input) (mapBoundary_valid rule valid)).box := by
  let first := OpenNamedComposition.checkedRaw input valid
  let next := OpenNamedComposition.checkedRaw (mapBoundary rule input) (mapBoundary_valid rule valid)
  apply Box.ext_components
  · exact first.parameter_exact.trans next.parameter_exact.symm
  · apply Extent.ext_holds
    intro e sub
    change first.box.extent.holds sub ↔ next.box.extent.holds sub
    rw [first.extent_exact, next.extent_exact]
    constructor
    · rintro ⟨old, listed, active⟩
      exact ⟨mapRow rule old, List.mem_map.mpr ⟨old, listed, rfl⟩, active⟩
    · rintro ⟨new, listed, active⟩
      obtain ⟨old, mem, rfl⟩ := List.mem_map.mp listed
      exact ⟨old, mem, active⟩
  · exact (congrArg rule.semantic.value.apply first.cap_exact).trans
      ((rule.sound input.cap).symm.trans next.cap_exact.symm)
  · intro e sub active there
    obtain ⟨row, listed, onRow⟩ := (first.extent_exact sub).mp active
    have mapped : mapRow rule row ∈ (mapBoundary rule input).rows :=
      List.mem_map.mpr ⟨row, listed, rfl⟩
    exact (congrArg rule.semantic.value.apply (first.row_exact sub active row listed onRow)).trans
      ((mapped_restrict rule row.line sub.lift).symm.trans
        (next.row_exact sub there (mapRow rule row) mapped onRow).symm)

theorem principal_commutes (strict : rule.semantic.Preserves source.type.kan target.type.kan)
    {input : Input source d} {parameter : domain.Code (d+1)} (valid : input.Valid parameter) :
    rule.semantic.value.apply (OpenNamedComposition.principal input valid) =
      OpenNamedComposition.principal (mapBoundary rule input) (mapBoundary_valid rule valid) :=
  (strict (OpenNamedComposition.checkedRaw input valid).box
    (OpenNamedComposition.checkedRaw input valid).allowed).trans
    (target.type.kan.compose_equal (mapBoundary_box rule valid) _ _)

/-- A fresh target composition can be scheduled at the very same
actual line, using the separately translated boundary. -/
def recompose {input : Input source d} {parameter : domain.Code (d+1)} (stored : Motive.Stored parameter)
    (valid : input.Valid parameter) : Process.{0,0} (target.family.At d) :=
  .visit (OpenNamedComposition.compile stored (mapBoundary rule input) (mapBoundary_valid rule valid))
    fun member =>
      .done ((target.type.family.reindexFamilyMap (nameMap stored.val)).value.apply member.val)

theorem recomposed_read (strict : rule.semantic.Preserves source.type.kan target.type.kan)
    {input : Input source d} {parameter : domain.Code (d+1)} (stored : Motive.Stored parameter)
    (valid : input.Valid parameter) :
    (recompose rule stored valid).run =
      rule.semantic.value.apply (OpenNamedComposition.principal input valid) := by
  rw [Process.run_exact]
  let boundary := mapBoundary rule input
  let checked := mapBoundary_valid rule valid
  exact (congrArg (target.type.family.reindexFamilyMap (nameMap stored.val)).value.apply
    (OpenNamedComposition.compile_read stored boundary checked)).trans
      ((OpenNamedComposition.project_chosen stored boundary checked).trans (principal_commutes rule strict valid).symm)

/-- The execution that eliminates the stored upper member agrees
with an independent target composition of the translated checked
boundary at the very same actual line. -/
theorem execute_commutes (strict : rule.semantic.Preserves source.type.kan target.type.kan)
    (box : Source source Γ d) (env : Environment Γ (d+1)) (sub : CubeSub d e)
    {input : Output source e} (found : (box.execute env sub).run = some input) :
    ∃ (code : domain.Code (e+1)) (stored : Motive.Stored code)
      (valid : (box.boundary.reindex sub).Valid code) (result : Result source target e),
      stored.val = input.line.val ∧
      (execute rule box env sub).run = some result ∧
      (recompose rule stored valid).run = result.project := by
  have reading := box.beta env sub
  rw [found] at reading
  let boundary := box.boundary.reindex sub
  change some input.read = (box.parameter.inferAt env sub.lift).bind (fun code =>
    if accepted : boundary.check code = true then
      some (domain.codes.denote code, OpenNamedComposition.principal boundary ((boundary.check_iff code).mp accepted))
    else none) at reading
  obtain ⟨code, _, inspected⟩ := Option.bind_eq_some_iff.mp reading.symm
  by_cases passes : boundary.check code = true
  · rw [dite_eq_left passes] at inspected
    let valid := (boundary.check_iff code).mp passes
    have line : domain.codes.denote code = input.line.val := congrArg Prod.fst (Option.some.inj inspected)
    have member : OpenNamedComposition.principal boundary valid = input.project :=
      congrArg Prod.snd (Option.some.inj inspected)
    let stored : Motive.Stored code := ⟨input.line.val, line.symm⟩
    obtain ⟨result, completed, _, reduced⟩ := execute_success rule box env sub found
    exact ⟨code, stored, valid, result, rfl, completed,
      (recomposed_read rule strict stored valid).trans
        ((congrArg rule.semantic.value.apply member).trans reduced.symm)⟩
  · rw [dite_eq_right passes] at inspected
    contradiction

end StrictComposition

namespace MovingGlue

open MovingFaceGlueInference (glueFamily glueCodes glueType baseFamily baseCodes base data inverse gluing_is_packing)

noncomputable def unglue : Rule glueCodes baseCodes where
  semantic := ⟨data.unglue, fun input => input.2.base_at⟩
  code input := input
  sound _ := rfl

/-- For the proper-face native Glue model, unglue commutes strictly
with the chosen composition, including its correction. -/
theorem unglue_strict : unglue.semantic.Preserves glueType.kan base.kan := by
  intro d box allowed
  exact (congrArg data.unglue.apply (gluing_is_packing box allowed)).trans
    (ProperFaceGlueKernel.unglue_pack inverse _)

noncomputable abbrev targetMotive : Motive glueFamily :=
  let projected := NamedKernelPullback.pullFamily baseFamily glueCodes.projection
  ⟨projected.type, projected.formation, projected.codes, projected.kernel⟩

noncomputable def native : NativeRule OpenNamedComposition.MovingGlue.selectedMotive targetMotive :=
  unglue.pull glueCodes.projection

theorem native_strict :
    native.semantic.Preserves OpenNamedComposition.MovingGlue.selectedMotive.type.kan targetMotive.type.kan :=
  unglue.pull_strict glueCodes.projection unglue_strict

open OpenNamedComposition.MovingGlue (environment written graph_matches_code) in
theorem native_returns_actual_base :
    (execute native OpenNamedComposition.MovingGlue.source environment CubeSub.identity).run.map
      (fun result =>
        (base.family.reindexFamilyMap glueCodes.projection.map).value.apply result.project) =
      some (baseCodes.denote written.2.source.source) := by
  let baseProjection : targetMotive.family.At 1 → base.family.total.At 1 :=
    (base.family.reindexFamilyMap glueCodes.projection.map).value.apply
  change ((execute native OpenNamedComposition.MovingGlue.source environment CubeSub.identity).run.map
    (baseProjection ∘ Result.project)) = _
  erw [← Option.map_map, execute_beta, ← OpenNamedComposition.MovingGlue.source.beta, graph_matches_code]
  apply congrArg some
  let change := glueCodes.projection
  let stored : Motive.Stored written.1 := ⟨glueCodes.denote written.1, rfl⟩
  refine (pullMap_projects unglue.semantic change.map _).trans ?_
  have projected := denotesSource (Motive.named stored) OpenNamedComposition.MovingGlue.selectedMotive.codes written.2
  have original := denotesSource glueCodes.projection glueCodes written.2.source
  exact (congrArg data.unglue.apply
    ((congrArg (glueType.family.reindexFamilyMap change.map).value.apply projected).trans original)).trans
      (unglue.sound _).symm

open OpenNamedComposition.MovingGlue (environment written graph_matches_code) in
theorem native_recomposes :
    let box := OpenNamedComposition.MovingGlue.source
    ∃ input : Output OpenNamedComposition.MovingGlue.selectedMotive 1,
      (box.execute environment CubeSub.identity).run = some input ∧
      ∃ (code : glueFamily.Code 2) (stored : Motive.Stored code)
        (valid : (box.boundary.reindex CubeSub.identity).Valid code)
        (result : Result OpenNamedComposition.MovingGlue.selectedMotive targetMotive 1),
        stored.val = input.line.val ∧
        (execute native box environment CubeSub.identity).run = some result ∧
        (recompose native stored valid).run = result.project := by
  obtain ⟨input, accepted, _⟩ := Option.map_eq_some_iff.mp graph_matches_code
  exact ⟨input, accepted, execute_commutes native native_strict _ _ _ accepted⟩

private def reversal : CubeSub 1 1 := fun i => .literal i false

open OpenNamedComposition.MovingGlue (environment written) in
theorem native_reversal :
    let box := OpenNamedComposition.MovingGlue.source
    let pulled := box.reindex (CubeSub.identity : CubeSub 1 1)
    let env : Environment [glueFamily] 2 := environment.reindex (CubeSub.identity : CubeSub 1 1).lift
    ∃ old reversed : Result OpenNamedComposition.MovingGlue.selectedMotive targetMotive 1,
      (execute native box environment CubeSub.identity).run = some old ∧
      (execute native pulled env reversal).run = some reversed ∧
      reversed.targetType = old.targetType.reindex (cubeMap reversal) ∧
      (base.family.reindexFamilyMap glueCodes.projection.map).value.apply reversed.project =
        base.family.total.restrict (baseCodes.denote written.2.source.source) reversal := by
  obtain ⟨old, performed, exactBase⟩ := Option.map_eq_some_iff.mp native_returns_actual_base
  obtain ⟨next, recomputed, projected, named⟩ :=
    execute_recheck native OpenNamedComposition.MovingGlue.source environment CubeSub.identity reversal performed
  refine ⟨old, next, performed, recomputed, named, ?_⟩
  let ordinary := (base.family.reindexFamilyMap glueCodes.projection.map).value
  exact (congrArg ordinary.apply projected).trans
    ((ordinary.natural old.project reversal).symm.trans
      (congrArg (fun value => base.family.total.restrict value reversal) exactBase))

end MovingGlue

end NatCubical.Glue.Sections.OpenNamedElimination
