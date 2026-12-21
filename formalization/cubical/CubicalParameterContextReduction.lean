import CubicalParameterRaw

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)
open MixedSubstitution (Code)
open NatCubical.SimpleFunctions (ReductionPath)

namespace ParameterRaw

/-- Compatible closure includes scope changes and reaches the
whole wall term under its own face and dimension binders. -/
structure RootRule where
  moves : {context : Presheaf.{0}} → {count : Nat} →
    {scope : Telescope context count} → ParameterRaw scope → ParameterRaw scope → Prop

def CheckPreserving (root : RootRule) (registry : Conversions) : Prop :=
  ∀ {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count} {first next : ParameterRaw scope},
    root.moves first next → ∀ {input : Typed scope}, ParameterElaborates registry first input →
      ∃ output, ParameterElaborates registry next output ∧ input.inferredMember = output.inferredMember

inductive ContextStep (rule : RootRule) : {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    ParameterRaw scope → ParameterRaw scope → Prop
  | root {context : Presheaf.{0}} {scope : Telescope context count} {first next : ParameterRaw scope} :
      rule.moves first next → ContextStep rule first next
  | lambda {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
      (formed : Derivation context domain) {first next : ParameterRaw (.term scope domain)} :
      ContextStep rule first next → ContextStep rule (.lambda formed first) (.lambda formed next)
  | abstract {context : Presheaf.{0}} {scope : Telescope context count} {first next : ParameterRaw (.dimension scope)} :
      ContextStep rule first next → ContextStep rule (.pathAbstract first) (.pathAbstract next)
  | declaredLower {context : Presheaf.{0}} {scope : Telescope context count}
      (written : WrittenPathAbstraction context) (upper : ParameterRaw scope) (body : ParameterRaw (.dimension scope))
      {first next : ParameterRaw scope} :
      ContextStep rule first next →
      ContextStep rule (.pathAbstractAt written first upper body) (.pathAbstractAt written next upper body)
  | declaredUpper {context : Presheaf.{0}} {scope : Telescope context count}
      (written : WrittenPathAbstraction context) (lower : ParameterRaw scope) (body : ParameterRaw (.dimension scope))
      {first next : ParameterRaw scope} :
      ContextStep rule first next →
      ContextStep rule (.pathAbstractAt written lower first body) (.pathAbstractAt written lower next body)
  | declaredBody {context : Presheaf.{0}} {scope : Telescope context count}
      (written : WrittenPathAbstraction context) (lower upper : ParameterRaw scope) {first next : ParameterRaw (.dimension scope)} :
      ContextStep rule first next →
      ContextStep rule (.pathAbstractAt written lower upper first) (.pathAbstractAt written lower upper next)
  | application {context : Presheaf.{0}} {scope : Telescope context count} {first next : ParameterRaw scope}
      (position : WrittenPosition scope) :
      ContextStep rule first next → ContextStep rule (.pathApply first position) (.pathApply next position)
  | substitute {context new : Presheaf.{0}} {scope : Telescope context count}
      (newScope : Telescope new newCount) {change : Map new context} (written : Code new scope change)
      {first next : ParameterRaw scope} : ContextStep rule first next →
      ContextStep rule (.substitute newScope written first) (.substitute newScope written next)
  | ascribe {context : Presheaf.{0}} {scope : Telescope context count} {type : Small context}
      (formation : Derivation context type) {first next : ParameterRaw scope} :
      ContextStep rule first next → ContextStep rule (.ascribe formation first) (.ascribe formation next)
  | composeCap {context : Presheaf.{0}} {scope : Telescope context count} {arity : Nat}
      (written : CodedComposition scope arity) (walls : (index : Fin arity) → ParameterRaw (written.sideScope index))
      {first next : ParameterRaw scope} :
      ContextStep rule first next → ContextStep rule (.compose written first walls) (.compose written next walls)
  | composeWall {context : Presheaf.{0}} {scope : Telescope context count} {arity : Nat}
      (written : CodedComposition scope arity) (cap : ParameterRaw scope)
      {first next : (index : Fin arity) → ParameterRaw (written.sideScope index)} (index : Fin arity)
      (move : ContextStep rule (first index) (next index)) (others : ∀ i, i ≠ index → first i = next i) :
      ContextStep rule (.compose written cap first) (.compose written cap next)
  | applyFn {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
      {bodyType : Small domain.family.total} (head : Derivation context domain)
      (tail : Derivation _ bodyType) (argument : ParameterRaw scope) {first next : ParameterRaw scope} :
      ContextStep rule first next →
      ContextStep rule (.apply head tail first argument) (.apply head tail next argument)
  | applyArg {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
      {bodyType : Small domain.family.total} (head : Derivation context domain)
      (tail : Derivation _ bodyType) (function : ParameterRaw scope) {first next : ParameterRaw scope} :
      ContextStep rule first next →
      ContextStep rule (.apply head tail function first) (.apply head tail function next)
  | pairLeft {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
      {bodyType : Small domain.family.total} (head : Derivation context domain)
      (tail : Derivation _ bodyType) (right : ParameterRaw scope) {first next : ParameterRaw scope} :
      ContextStep rule first next → ContextStep rule (.pair head tail first right) (.pair head tail next right)
  | pairRight {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
      {bodyType : Small domain.family.total} (head : Derivation context domain)
      (tail : Derivation _ bodyType) (left : ParameterRaw scope) {first next : ParameterRaw scope} :
      ContextStep rule first next → ContextStep rule (.pair head tail left first) (.pair head tail left next)
  | projectFirst {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
      {bodyType : Small domain.family.total} (head : Derivation context domain)
      (tail : Derivation _ bodyType) {first next : ParameterRaw scope} :
      ContextStep rule first next → ContextStep rule (.first head tail first) (.first head tail next)
  | projectSecond {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
      {bodyType : Small domain.family.total} (head : Derivation context domain)
      (tail : Derivation _ bodyType) {first next : ParameterRaw scope} :
      ContextStep rule first next → ContextStep rule (.second head tail first) (.second head tail next)
  | glueBase {context : Presheaf.{0}} {scope : Telescope context count}
      (formed : DependentGlue.Formation context) (agreement : DependentGlue.BoundaryCheck formed.input)
      (part : ParameterRaw (.face scope formed.input.face)) {first next : ParameterRaw scope} :
      ContextStep rule first next → ContextStep rule (.glue formed agreement first part) (.glue formed agreement next part)
  | gluePart {context : Presheaf.{0}} {scope : Telescope context count}
      (formed : DependentGlue.Formation context) (agreement : DependentGlue.BoundaryCheck formed.input)
      (base : ParameterRaw scope) {first next : ParameterRaw (.face scope formed.input.face)} :
      ContextStep rule first next → ContextStep rule (.glue formed agreement base first) (.glue formed agreement base next)
  | unglue {context : Presheaf.{0}} {scope : Telescope context count} {first next : ParameterRaw scope} :
      ContextStep rule first next → ContextStep rule (.unglue first) (.unglue next)
  | russellCode {context : Presheaf.{0}} {scope : Telescope context count} {carrier : Small context}
      (formed : Derivation context carrier) (meaning : Map carrier.family.total russellUniverse.{0})
      (value : ParameterRaw scope) {first next : ParameterRaw scope} :
      ContextStep rule first next →
      ContextStep rule (.ascribeRussell formed meaning first value) (.ascribeRussell formed meaning next value)
  | russellValue {context : Presheaf.{0}} {scope : Telescope context count} {carrier : Small context}
      (formed : Derivation context carrier) (meaning : Map carrier.family.total russellUniverse.{0})
      (code : ParameterRaw scope) {first next : ParameterRaw scope} :
      ContextStep rule first next →
      ContextStep rule (.ascribeRussell formed meaning code first) (.ascribeRussell formed meaning code next)

private theorem written_path_observation_eq {context : Presheaf.{0}} {scope : Telescope context count}
    {first next : Typed scope} (same : first.inferredMember = next.inferredMember)
    (position : WrittenPosition scope) : first.pathApplyWritten position = next.pathApplyWritten position :=
  congrArg (fun (seen : InferredMember context) => (seen.restore scope).pathApplyWritten position) same

private theorem composition_result_eq {context : Presheaf.{0}} {scope : Telescope context count} {arity : Nat}
    (written : CodedComposition scope arity)
    {firstCap nextCap : TypedAt scope written.capType}
    {firstWalls nextWalls : (index : Fin arity) → TypedAt (written.sideScope index) (written.sideType index)}
    (sameCap : firstCap.member = nextCap.member)
    (sameWalls : (fun i => (firstWalls i).member) = fun i => (nextWalls i).member)
    (fits : written.boundary.test firstCap.member (fun i => (firstWalls i).member) = true)
    (nextFits : written.boundary.test nextCap.member (fun i => (nextWalls i).member) = true) :
    written.result firstCap firstWalls fits = written.result nextCap nextWalls nextFits := by
  let assemble := fun (cap : Section written.capType) (walls : (index : Fin arity) → Section (written.sideType index))
      (valid : written.boundary.test cap walls = true) =>
    Typed.given (scope := scope) written.resultFormation
      (DependentKan.compose ((written.boundary.exact _ _).mp valid))
  change assemble _ _ fits = assemble _ _ nextFits
  generalize firstCap.member = left at *
  generalize nextCap.member = right at *
  generalize (fun i => (firstWalls i).member) = walls at *
  generalize (fun i => (nextWalls i).member) = replacement at *
  cases sameCap
  cases sameWalls
  rfl

namespace ContextStep

set_option maxHeartbeats 1400000 in
theorem preserve {context : Presheaf.{0}} {scope : Telescope context count}
    {first next : ParameterRaw scope} {rule : RootRule} (step : ContextStep rule first next) {registry : Conversions}
    (rootChecks : CheckPreserving rule registry) :
    ∀ {input : Typed scope}, ParameterElaborates registry first input →
      ∃ output, ParameterElaborates registry next output ∧ input.inferredMember = output.inferredMember := by
  induction step with
  | root move => exact rootChecks move
  | lambda formed _ inductionHypothesis =>
    intro input checked
    cases checked with
    | lambda _ body =>
      obtain ⟨nextBody, read, same⟩ := inductionHypothesis body
      exact ⟨Typed.lambda formed nextBody, .lambda formed read, Typed.lambda_observation_eq formed same⟩
  | abstract _ inductionHypothesis =>
    intro input checked
    cases checked with
    | pathAbstract body =>
      obtain ⟨nextBody, read, same⟩ := inductionHypothesis body
      exact ⟨Typed.pathAbstract nextBody, .pathAbstract read, Typed.pathAbstract_observation_eq same⟩
  | declaredLower written _ _ _ inductionHypothesis =>
    intro input checked
    cases checked with
    | pathAbstractAt _ lowerRead upperRead bodyRead lowerFits upperFits bodyFits boundary =>
      rename_i rawLower rawUpper rawBody lowerChecked upperChecked bodyChecked
      obtain ⟨_, newLower, same⟩ := inductionHypothesis lowerRead
      obtain ⟨replacement, coercion, outputSame⟩ := Typed.replayConversion same lowerFits
      have sameLower := TypedAt.observed_member_eq outputSame
      have newBoundary : written.boundary.test bodyChecked.member
          (written.endpoints replacement.member upperChecked.member) = true := sameLower ▸ boundary
      exact ⟨_, .pathAbstractAt written newLower upperRead bodyRead coercion upperFits bodyFits newBoundary,
        congrArg Typed.inferredMember (Typed.pathAbstractAt_eq_of_members written sameLower rfl rfl boundary newBoundary)⟩
  | declaredUpper written _ _ _ inductionHypothesis =>
    intro input checked
    cases checked with
    | pathAbstractAt _ lowerRead upperRead bodyRead lowerFits upperFits bodyFits boundary =>
      rename_i rawLower rawUpper rawBody lowerChecked upperChecked bodyChecked
      obtain ⟨_, newUpper, same⟩ := inductionHypothesis upperRead
      obtain ⟨replacement, coercion, outputSame⟩ := Typed.replayConversion same upperFits
      have sameUpper := TypedAt.observed_member_eq outputSame
      have newBoundary : written.boundary.test bodyChecked.member
          (written.endpoints lowerChecked.member replacement.member) = true := sameUpper ▸ boundary
      exact ⟨_, .pathAbstractAt written lowerRead newUpper bodyRead lowerFits coercion bodyFits newBoundary,
        congrArg Typed.inferredMember (Typed.pathAbstractAt_eq_of_members written rfl sameUpper rfl boundary newBoundary)⟩
  | declaredBody written _ _ _ inductionHypothesis =>
    intro input checked
    cases checked with
    | pathAbstractAt _ lowerRead upperRead bodyRead lowerFits upperFits bodyFits boundary =>
      rename_i rawLower rawUpper rawBody lowerChecked upperChecked bodyChecked
      obtain ⟨_, newBody, same⟩ := inductionHypothesis bodyRead
      obtain ⟨replacement, coercion, outputSame⟩ := Typed.replayConversion same bodyFits
      have sameBody := TypedAt.observed_member_eq outputSame
      have newBoundary : written.boundary.test replacement.member
          (written.endpoints lowerChecked.member upperChecked.member) = true := sameBody ▸ boundary
      exact ⟨_, .pathAbstractAt written lowerRead upperRead newBody lowerFits upperFits coercion newBoundary,
        congrArg Typed.inferredMember (Typed.pathAbstractAt_eq_of_members written rfl rfl sameBody boundary newBoundary)⟩
  | application position _ inductionHypothesis =>
    intro input checked
    cases checked with
    | pathApply _ path selected =>
      obtain ⟨newPath, read, same⟩ := inductionHypothesis path
      have selectedNext : newPath.pathApplyWritten position = some input :=
        (written_path_observation_eq same position).symm.trans selected
      exact ⟨input, .pathApply position read selectedNext, rfl⟩
  | substitute newScope written _ inductionHypothesis =>
    intro input checked
    cases checked with
    | substitute _ _ body =>
      obtain ⟨nextBody, read, same⟩ := inductionHypothesis body
      exact ⟨Typed.substitute newScope written nextBody, .substitute newScope written read,
        Typed.substitute_observation_eq newScope written same⟩
  | ascribe formed _ inductionHypothesis =>
    intro input checked
    cases checked with
    | ascribe _ body selected =>
      obtain ⟨_, read, same⟩ := inductionHypothesis body
      obtain ⟨_, coercion, outputSame⟩ := Typed.replayConversion same selected
      exact ⟨_, .ascribe formed read coercion, outputSame⟩
  | composeCap written walls _ inductionHypothesis =>
    intro input checked
    cases checked with
    | compose _ capRead wallReads capFits wallsFit boundary =>
      rename_i rawCap capChecked rawWalls wallChecks
      obtain ⟨_, newCap, same⟩ := inductionHypothesis capRead
      obtain ⟨replacement, coercion, outputSame⟩ := Typed.replayConversion same capFits
      have sameCap := TypedAt.observed_member_eq outputSame
      have newBoundary : written.boundary.test replacement.member (fun i => (wallChecks i).member) = true :=
        sameCap ▸ boundary
      exact ⟨_, .compose written newCap wallReads coercion wallsFit newBoundary,
        congrArg Typed.inferredMember (composition_result_eq written sameCap rfl boundary newBoundary)⟩
  | composeWall written cap index move others inductionHypothesis =>
    rename_i first next
    intro input checked
    cases checked with
    | compose _ capRead wallReads capFits wallsFit boundary =>
      rename_i rawCap capChecked rawWalls wallChecks
      have each : ∀ i, ∃ (raw : Typed (written.sideScope i)) (wall : TypedAt (written.sideScope i) (written.sideType i)),
          ParameterElaborates registry (next i) raw ∧
            raw.coerceTo registry (written.sideFormation i) = some wall ∧ (wallChecks i).member = wall.member := by
        intro i
        by_cases selected : i = index
        · subst i
          obtain ⟨typed, read, same⟩ := inductionHypothesis (wallReads index)
          obtain ⟨wall, fits, sameWall⟩ := Typed.replayConversion same (wallsFit index)
          exact ⟨typed, wall, read, fits, TypedAt.observed_member_eq sameWall⟩
        · exact ⟨rawWalls i, wallChecks i, others i selected ▸ wallReads i, wallsFit i, rfl⟩
      let rawReplacement i := Classical.choose (each i)
      let wallReplacement i := Classical.choose (Classical.choose_spec (each i))
      have properties i : ParameterElaborates registry (next i) (rawReplacement i) ∧
          (rawReplacement i).coerceTo registry (written.sideFormation i) = some (wallReplacement i) ∧
          (wallChecks i).member = (wallReplacement i).member :=
        Classical.choose_spec (Classical.choose_spec (each i))
      have reads i := (properties i).1
      have fits i := (properties i).2.1
      have agrees i := (properties i).2.2
      have sameWalls : (fun i => (wallChecks i).member) = fun i => (wallReplacement i).member := funext agrees
      have newBoundary : written.boundary.test capChecked.member (fun i => (wallReplacement i).member) = true :=
        sameWalls ▸ boundary
      exact ⟨_, .compose written capRead reads capFits fits newBoundary,
        congrArg Typed.inferredMember (composition_result_eq written rfl sameWalls boundary newBoundary)⟩
  | applyFn head tail _ _ inductionHypothesis =>
    intro input checked
    cases checked with
    | apply _ _ fnRead argRead fnFits argFits =>
      obtain ⟨_, read, same⟩ := inductionHypothesis fnRead
      obtain ⟨_, fits, observed⟩ := Typed.replayConversion same fnFits
      refine ⟨_, .apply head tail read argRead fits argFits, ?_⟩
      simp only [Typed.apply, Typed.inferredMember, Judgement.formation]
      rw [TypedAt.observed_member_eq observed]
  | applyArg head tail _ _ inductionHypothesis =>
    intro input checked
    cases checked with
    | apply _ _ fnRead argRead fnFits argFits =>
      obtain ⟨_, read, same⟩ := inductionHypothesis argRead
      obtain ⟨_, fits, observed⟩ := Typed.replayConversion same argFits
      refine ⟨_, .apply head tail fnRead read fnFits fits, ?_⟩
      simp only [Typed.apply, Typed.inferredMember, Judgement.formation]
      rw [TypedAt.observed_member_eq observed]
  | pairLeft head tail _ _ inductionHypothesis =>
    intro input checked
    cases checked with
    | pair _ _ leftRead rightRead leftFits rightFits =>
      rename_i rawFirst rawSecond firstChecked secondChecked
      obtain ⟨_, read, same⟩ := inductionHypothesis leftRead
      obtain ⟨replacement, fits, observed⟩ := Typed.replayConversion same leftFits
      have sameValue := TypedAt.observed_member_eq observed
      have sameFormation := TypedAt.observed_formation_eq observed
      cases firstChecked with
      | mk old oldTree =>
        cases replacement with
        | mk next nextTree =>
          change old = next at sameValue
          subst next
          refine ⟨_, .pair head tail read rightRead fits rightFits, ?_⟩
          simp only [Typed.pair, Typed.inferredMember, Judgement.formation] at *
          rw [sameFormation]
  | pairRight head tail _ _ inductionHypothesis =>
    intro input checked
    cases checked with
    | pair _ _ leftRead rightRead leftFits rightFits =>
      obtain ⟨_, read, same⟩ := inductionHypothesis rightRead
      obtain ⟨_, fits, observed⟩ := Typed.replayConversion same rightFits
      refine ⟨_, .pair head tail leftRead read leftFits fits, ?_⟩
      simp only [Typed.pair, Typed.inferredMember, Judgement.formation]
      rw [TypedAt.observed_member_eq observed]
  | projectFirst head tail _ inductionHypothesis =>
    intro input checked
    cases checked with
    | first _ _ source selected =>
      obtain ⟨_, read, same⟩ := inductionHypothesis source
      obtain ⟨_, fits, observed⟩ := Typed.replayConversion same selected
      refine ⟨_, .first head tail read fits, ?_⟩
      simp only [Typed.first, Typed.inferredMember, Judgement.formation]
      rw [TypedAt.observed_member_eq observed]
  | projectSecond head tail _ inductionHypothesis =>
    intro input checked
    cases checked with
    | second _ _ source selected =>
      obtain ⟨_, read, same⟩ := inductionHypothesis source
      obtain ⟨_, fits, observed⟩ := Typed.replayConversion same selected
      refine ⟨_, .second head tail read fits, ?_⟩
      simp only [Typed.second, Typed.inferredMember, Judgement.formation]
      rw [TypedAt.observed_member_eq observed]
  | glueBase formed agreement _ _ inductionHypothesis =>
    intro input checked
    cases checked with
    | glue _ _ baseRead partRead baseFits partFits old =>
      rename_i _ _ baseChecked partChecked
      obtain ⟨_, read, same⟩ := inductionHypothesis baseRead
      obtain ⟨replacement, fits, observed⟩ := Typed.replayConversion same baseFits
      have sameBase := TypedAt.observed_member_eq observed
      have new : agreement.test replacement.member partChecked.member = true := sameBase ▸ old
      exact ⟨_, .glue formed agreement read partRead fits partFits new,
        congrArg Typed.inferredMember (Typed.glueValue_eq_of_members formed sameBase rfl _ _)⟩
  | gluePart formed agreement _ _ inductionHypothesis =>
    intro input checked
    cases checked with
    | glue _ _ baseRead partRead baseFits partFits old =>
      rename_i _ _ baseChecked partChecked
      obtain ⟨_, read, same⟩ := inductionHypothesis partRead
      obtain ⟨replacement, fits, observed⟩ := Typed.replayConversion same partFits
      have samePart := TypedAt.observed_member_eq observed
      have new : agreement.test baseChecked.member replacement.member = true := samePart ▸ old
      exact ⟨_, .glue formed agreement baseRead read baseFits fits new,
        congrArg Typed.inferredMember (Typed.glueValue_eq_of_members formed rfl samePart _ _)⟩
  | unglue _ inductionHypothesis =>
    intro input checked
    cases checked with
    | unglue term selected =>
      obtain ⟨_, read, same⟩ := inductionHypothesis term
      have equal := Typed.unglueValue_observation_eq same
      exact ⟨input, .unglue read (equal.symm.trans selected), rfl⟩
  | russellCode formed meaning _ _ inductionHypothesis =>
    intro input checked
    cases checked with
    | ascribeRussell _ _ codeRead valueRead codeFits selected =>
      obtain ⟨_, read, same⟩ := inductionHypothesis codeRead
      obtain ⟨_, fits, observed⟩ := Typed.replayConversion same codeFits
      have new := selected
      unfold Typed.ascribeDecoded at new
      rw [TypedAt.observed_member_eq observed] at new
      exact ⟨input, .ascribeRussell formed meaning read valueRead fits new, rfl⟩
  | russellValue formed meaning _ _ inductionHypothesis =>
    intro input checked
    cases checked with
    | ascribeRussell _ _ codeRead valueRead codeFits selected =>
      obtain ⟨_, read, same⟩ := inductionHypothesis valueRead
      unfold Typed.ascribeDecoded at selected
      obtain ⟨_, old, rfl⟩ := Option.map_eq_some_iff.mp selected
      obtain ⟨_, fits, observed⟩ := Typed.replayConversion same old
      exact ⟨_, .ascribeRussell formed meaning codeRead read codeFits
        (Option.map_eq_some_iff.mpr ⟨_, fits, rfl⟩), observed⟩

theorem recheck {context : Presheaf.{0}} {scope : Telescope context count} {first next : ParameterRaw scope}
    {rule : RootRule} (step : ContextStep rule first next) {registry : Conversions}
    (rootChecks : CheckPreserving rule registry) {input : Typed scope}
    (accepted : first.infer registry = some input) :
    ∃ output, next.infer registry = some output ∧ input.inferredMember = output.inferredMember := by
  obtain ⟨output, elaborated, same⟩ := step.preserve rootChecks (ParameterRaw.infer_sound accepted)
  exact ⟨output, (ParameterRaw.infer_iff _ _ _).mpr elaborated, same⟩

end ContextStep

private def tableSize : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | _+1, sizes => sizes 0 + tableSize (fun index => sizes index.succ)

private theorem tableSize_lt_at {n : Nat} {before after : Fin n → Nat} (row : Fin n)
    (smaller : after row < before row) (others : ∀ i, i ≠ row → before i = after i) :
    tableSize after < tableSize before := by
  induction n with
  | zero => exact row.elim0
  | succ n ih =>
    cases row using Fin.cases with
    | zero =>
      have tail : (fun i : Fin n => before i.succ) = fun i => after i.succ :=
        funext fun i => others i.succ (Fin.succ_ne_zero i)
      simp only [tableSize, tail, Nat.add_lt_add_iff_right]
      exact smaller
    | succ row =>
      have head := others 0 (Ne.symm (Fin.succ_ne_zero row))
      have tail := ih (before := fun i => before i.succ) (after := fun i => after i.succ) row smaller
        (fun i different => others i.succ (fun same => different (Fin.succ_inj.mp same)))
      simp only [tableSize, head, Nat.add_lt_add_iff_left]
      exact tail

private theorem tableSize_ge_entry {n : Nat} (sizes : Fin n → Nat) (row : Fin n) :
    sizes row ≤ tableSize sizes := by
  induction n with
  | zero => exact row.elim0
  | succ n ih =>
    cases row using Fin.cases with
    | zero => exact Nat.le_add_right _ _
    | succ index =>
      exact Nat.le_trans (ih (fun i => sizes i.succ) index) (Nat.le_add_left _ _)

/-- Count every written term constructor, including the cap and each
whole wall under its own scopes. Formed type and substitution data
are carried by the syntax and contain no recursively reducible raw terms. -/
def reductionSize : {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    ParameterRaw scope → Nat
  | _, _, _, .given _ _ | _, _, _, .variable _ _ => 1
  | _, _, _, .lambda _ body => body.reductionSize + 1
  | _, _, _, .apply _ _ fn arg => fn.reductionSize + arg.reductionSize + 1
  | _, _, _, .pair _ _ left right => left.reductionSize + right.reductionSize + 1
  | _, _, _, .first _ _ term | _, _, _, .second _ _ term => term.reductionSize + 1
  | _, _, _, .substitute _ _ body => body.reductionSize + 1
  | _, _, _, .ascribe _ member => member.reductionSize + 1
  | _, _, _, .pathAbstract body => body.reductionSize + 1
  | _, _, _, .pathAbstractAt _ lower upper body =>
    lower.reductionSize + upper.reductionSize + body.reductionSize + 1
  | _, _, _, .pathApply path _ => path.reductionSize + 1
  | _, _, _, .glue _ _ base part => base.reductionSize + part.reductionSize + 1
  | _, _, _, .unglue term => term.reductionSize + 1
  | _, _, _, .ascribeRussell _ _ code value => code.reductionSize + value.reductionSize + 1
  | _, _, _, .compose _ cap walls => cap.reductionSize + tableSize (fun i => (walls i).reductionSize) + 1

theorem reductionSize_pos {context : Presheaf.{0}} {scope : Telescope context count} (term : ParameterRaw scope) :
    0 < term.reductionSize := by
  cases term <;> simp only [reductionSize] <;> omega

theorem wall_reductionSize_lt {context : Presheaf.{0}} {scope : Telescope context count}
    {arity : Nat} (written : CodedComposition scope arity) (cap : ParameterRaw scope)
    (walls : (i : Fin arity) → ParameterRaw (written.sideScope i)) (index : Fin arity) :
    (walls index).reductionSize < (ParameterRaw.compose written cap walls).reductionSize := by
  have upper := tableSize_ge_entry (fun row => (walls row).reductionSize) index
  simp only [reductionSize]
  omega

def RootDecreasing (rule : RootRule) : Prop :=
  ∀ {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count} {first next : ParameterRaw scope},
    rule.moves first next → next.reductionSize < first.reductionSize

theorem ContextStep.decreases {context : Presheaf.{0}} {scope : Telescope context count}
    {first next : ParameterRaw scope} {rule : RootRule} (move : ContextStep rule first next)
    (rootDecreases : RootDecreasing rule) : next.reductionSize < first.reductionSize := by
  induction move with
  | root move => exact rootDecreases move
  | composeWall written cap row move others ih =>
    have tableDecreases := tableSize_lt_at row ih
      (fun i different => congrArg reductionSize (others i different))
    simp only [reductionSize]
    omega
  | _ =>
    simp only [reductionSize]
    omega

theorem ContextStep.stronglyNormalizing {context : Presheaf.{0}} {scope : Telescope context count}
    {rule : RootRule} (rootDecreases : RootDecreasing rule) :
    WellFounded (fun next first : ParameterRaw scope => ContextStep rule first next) :=
  Subrelation.wf (fun move => move.decreases rootDecreases)
    (measure (reductionSize : ParameterRaw scope → Nat)).wf

abbrev ContextSteps {context : Presheaf.{0}} {scope : Telescope context count} (rule : RootRule) :
    ParameterRaw scope → ParameterRaw scope → Prop := ReductionPath (ContextStep rule)

def Terminal {context : Presheaf.{0}} {scope : Telescope context count} (rule : RootRule)
    (term : ParameterRaw scope) : Prop :=
  ∀ next, ¬ContextStep rule term next

theorem ContextSteps.recheck {context : Presheaf.{0}} {scope : Telescope context count}
    {rule : RootRule} {registry : Conversions} {source target : ParameterRaw scope}
    (steps : ContextSteps rule source target) (checks : CheckPreserving rule registry) :
    ∀ {input : Typed scope}, source.infer registry = some input →
      ∃ output, target.infer registry = some output ∧ input.inferredMember = output.inferredMember := by
  induction steps with
  | refl =>
    intro input accepted
    exact ⟨input, accepted, rfl⟩
  | more step _ ih =>
    intro input accepted
    obtain ⟨middle, checked, first⟩ := step.recheck checks accepted
    obtain ⟨output, result, last⟩ := ih checked
    exact ⟨output, result, first.trans last⟩

theorem terminal_reachable {context : Presheaf.{0}} {scope : Telescope context count}
    {rule : RootRule} (decreases : RootDecreasing rule) (source : ParameterRaw scope) :
    ∃ target, ContextSteps rule source target ∧ Terminal rule target := by
  classical
  induction source using (ContextStep.stronglyNormalizing decreases).induction with
  | h source smaller =>
    by_cases reducible : ∃ next, ContextStep rule source next
    · obtain ⟨next, step⟩ := reducible
      obtain ⟨target, path, terminal⟩ := smaller next step
      exact ⟨target, .more step path, terminal⟩
    · exact ⟨source, .refl source, fun next step => reducible ⟨next, step⟩⟩

structure FinishedReduction {context : Presheaf.{0}} {scope : Telescope context count}
    (rule : RootRule) (term : ParameterRaw scope) where
  normal : ParameterRaw scope
  path : ContextSteps rule term normal
  terminal : Terminal rule normal

/-- Iterate a checked one-step implementation. The count includes wall
operands, so the same termination argument applies under those binders. -/
def normalizeWith {context : Presheaf.{0}} {scope : Telescope context count}
    {rule : RootRule} (decreases : RootDecreasing rule)
    (next : (term : ParameterRaw scope) → Option {target : ParameterRaw scope // ContextStep rule term target})
    (exhausted : ∀ term, next term = none → Terminal rule term) (term : ParameterRaw scope) :
    FinishedReduction rule term :=
  match moved : next term with
  | none => ⟨term, .refl _, exhausted term moved⟩
  | some step =>
    let tail := normalizeWith decreases next exhausted step.val
    ⟨tail.normal, .more step.property tail.path, tail.terminal⟩
termination_by term.reductionSize
decreasing_by exact step.property.decreases decreases

end ParameterRaw

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma
