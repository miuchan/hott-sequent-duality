import CubicalRecursiveDynamicCut
import CubicalVertexLabelSigmaKernel

namespace NatCubical.Glue.Sections.RecursiveKanJudgements

open AnnotatedJudgementCheck (Language)
open BoundSides (CubeSub)
open ReadyCuts
open ScheduledRussellProducts (Small)

variable {target : Language} {type : Small target.family} {codes : Codes target type}

/-- The member stored by the compiled judgment, at its certified type. -/
def actualMember {field : codes.Field d} (judgment : Inferred field) : type.family.total.At d :=
  cast (congrArg (fun family : Small target.family => family.family.total.At d) judgment.atType)
    judgment.member

theorem actualMember_exact {field : codes.Field d} (judgment : Inferred field) :
    actualMember judgment = codes.denote field.code := by
  obtain ⟨_, member, _, rfl, same⟩ := judgment
  exact eq_of_heq same

/-- A later displayed family is evaluated at the member that was stored. -/
abbrev DynamicFibre (later : Small.{0} type.family.total) {field : codes.Field d}
    (judgment : Inferred field) : Type 1 :=
  ULift.{1} (later.family.fibre (actualMember judgment))

def dynamicTotal (later : Small.{0} type.family.total) {field : codes.Field d}
    (result : Sigma (DynamicFibre later (field := field))) : later.family.total.At d :=
  ⟨actualMember result.1, result.2.down⟩

/-- A section whose fibres are chosen uniformly under cubical substitution. -/
structure MemberSection (later : Small.{0} type.family.total) where
  value : ∀ {d} (member : type.family.total.At d), later.family.fibre member
  natural : ∀ {d e} (member : type.family.total.At d) (sub : CubeSub d e),
    later.family.restrict (value member) sub = value (type.family.total.restrict member sub)

def MemberSection.total {later : Small.{0} type.family.total} (rule : MemberSection later)
    (member : type.family.total.At d) : later.family.total.At d :=
  ⟨member, rule.value member⟩

theorem MemberSection.total_natural {later : Small.{0} type.family.total} (rule : MemberSection later)
    (member : type.family.total.At d) (sub : CubeSub d e) :
    later.family.total.restrict (rule.total member) sub =
      rule.total (type.family.total.restrict member sub) :=
  Sigma.ext rfl (heq_of_eq (rule.natural member sub))

variable {later : Small.{0} type.family.total}
variable (rule : MemberSection later) (formation : FormationCompiler.Derivation target.family type)

/-- The continuation may implement the section by any rooted graph. -/
abbrev Represents {field : codes.Field d}
    (next : (j : Inferred field) → Rooted (DynamicFibre later j)) : Prop :=
  (next (selected field)).canonical.down = rule.value (codes.denote field.code)

theorem dynamicTotal_terminal {field : codes.Field d}
    {next : (j : Inferred field) → Rooted (DynamicFibre later j)}
    (represents : Represents rule next)
    {state : DynamicCut.Configuration (compileField formation field) next}
    (terminal : DynamicCut.Terminal (compileField formation field) next state) :
    dynamicTotal later (DynamicCut.result (compileField formation field) next terminal) =
      rule.total (codes.denote field.code) := by
  rw [dynamicCut_terminal field formation next terminal]
  exact Sigma.ext rfl (heq_of_eq represents)

theorem dynamicTotal_run {field : codes.Field d}
    {next : (j : Inferred field) → Rooted (DynamicFibre later j)}
    (represents : Represents rule next) :
    dynamicTotal later (dynamicCut field formation next).value =
      rule.total (codes.denote field.code) :=
  dynamicTotal_terminal rule formation represents (dynamicCut field formation next).terminal

theorem dynamicTotal_terminal_reindex {field : codes.Field d} {pulled : codes.Field e}
    (sub : CubeSub d e)
    (pulledMember : codes.denote pulled.code = type.family.total.restrict (codes.denote field.code) sub)
    {next : (j : Inferred field) → Rooted (DynamicFibre later j)}
    {nextPulled : (j : Inferred pulled) → Rooted (DynamicFibre later j)}
    (represents : Represents rule next) (representsPulled : Represents rule nextPulled)
    {state : DynamicCut.Configuration (compileField formation field) next}
    {pulledState : DynamicCut.Configuration (compileField formation pulled) nextPulled}
    (terminal : DynamicCut.Terminal (compileField formation field) next state)
    (pulledTerminal : DynamicCut.Terminal (compileField formation pulled) nextPulled pulledState) :
    dynamicTotal later (DynamicCut.result (compileField formation pulled) nextPulled pulledTerminal) =
      later.family.total.restrict
        (dynamicTotal later (DynamicCut.result (compileField formation field) next terminal)) sub := by
  rw [dynamicTotal_terminal rule formation represents terminal,
    dynamicTotal_terminal rule formation representsPulled pulledTerminal,
    rule.total_natural, pulledMember]

/-- Rechecking a signed substitution supplies the actual pulled member.
The two runs may select continuations with distinct dependencies. -/
theorem infer_dynamicTotal_reindex (kernel : Kernel codes) (term : Term codes d)
    (sub : CubeSub d e) {field : codes.Field d} (accepted : term.infer kernel = some field)
    (next : (j : Inferred field) → Rooted (DynamicFibre later j))
    (represents : Represents rule next) :
    ∃ pulled, (term.reindex sub).infer kernel = some pulled ∧
      ∀ (nextPulled : (j : Inferred pulled) → Rooted (DynamicFibre later j)),
        Represents rule nextPulled →
        dynamicTotal later (dynamicCut pulled formation nextPulled).value =
          later.family.total.restrict (dynamicTotal later (dynamicCut field formation next).value) sub := by
  obtain ⟨pulled, acceptedPulled, pulledMember⟩ := Term.infer_reindex kernel term sub accepted
  refine ⟨pulled, acceptedPulled, ?_⟩
  intro nextPulled representsPulled
  exact dynamicTotal_terminal_reindex rule formation sub pulledMember represents representsPulled
    (dynamicCut field formation next).terminal (dynamicCut pulled formation nextPulled).terminal

/-- Direct and successive signed substitutions recheck independently.
Their terminal dependent totals coincide when the permitted continuations
represent the same section. -/
theorem infer_dynamicTotal_reindex_compose (kernel : Kernel codes) (term : Term codes d)
    (first : CubeSub d e) (second : CubeSub e f)
    {field : codes.Field d} (accepted : term.infer kernel = some field) :
    ∃ successive direct,
      ((term.reindex first).reindex second).infer kernel = some successive ∧
      (term.reindex (first.thenDo second)).infer kernel = some direct ∧
      ∀ (nextSuccessive : (j : Inferred successive) → Rooted (DynamicFibre later j))
        (nextDirect : (j : Inferred direct) → Rooted (DynamicFibre later j)),
        Represents rule nextSuccessive → Represents rule nextDirect →
        dynamicTotal later (dynamicCut successive formation nextSuccessive).value =
          dynamicTotal later (dynamicCut direct formation nextDirect).value := by
  obtain ⟨middle, middleChecked, middleMember⟩ := Term.infer_reindex kernel term first accepted
  obtain ⟨successive, successiveChecked, successiveMember⟩ :=
    Term.infer_reindex kernel (term.reindex first) second middleChecked
  obtain ⟨direct, directChecked, directMember⟩ :=
    Term.infer_reindex kernel term (first.thenDo second) accepted
  refine ⟨successive, direct, successiveChecked, directChecked, ?_⟩
  intro nextSuccessive nextDirect representsSuccessive representsDirect
  rw [dynamicTotal_run rule formation representsSuccessive,
    dynamicTotal_run rule formation representsDirect,
    successiveMember, middleMember, directMember, type.family.total.compose]

end NatCubical.Glue.Sections.RecursiveKanJudgements

namespace NatCubical.Glue.Sections.RecursiveKanJudgements.DynamicCutReindexExample

open BoundSides (CubeSub)
open ReadyCuts
open VertexLabelKernel (Vertex codes family inferCode kernel)

noncomputable section

private abbrev Grade (flag : Bool) := Fin (if flag then 4 else 2)

private def defaultGrade : (flag : Bool) → Grade flag
  | false => 0
  | true => 3

private abbrev later := VertexLabelSigmaKernel.tail Grade defaultGrade

private def sectionRule : MemberSection (type := family Bool) later where
  value member vertex := defaultGrade (member.2 vertex)
  natural _ _ := rfl

private def source : Term (codes Bool) 1 :=
  .compose () (.compose () (.given (fun _ => false)) .nil)
    (.cons (.literal 0 true) (.compose () (.given (fun v => v 0)) .nil) .nil)

private def reversed : Term (codes Bool) 1 :=
  .compose () (.compose () (.given (fun _ => false)) .nil)
    (.cons (.literal 0 false) (.compose () (.given (fun v => v 0)) .nil) .nil)

private def reverse : CubeSub 1 1 := fun name => .literal name false

private theorem reversed_exact : reversed = source.reindex reverse := rfl

private def vertex (flag : Bool) : Vertex 1 := fun _ => flag

private def continuationLength (flag : Bool) : Nat :=
  if flag then 2 else 1

-- The two finite box checks predict different allocations.
#guard (inferCode Bool source).map (fun labels => continuationLength (labels (vertex false))) == some 1
#guard (inferCode Bool reversed).map
  (fun labels => continuationLength (labels (vertex false))) == some 2

private def field : (codes Bool).Field 1 := (source.infer (kernel Bool)).get (by rfl)

private def pulled : (codes Bool).Field 1 :=
  (reversed.infer (kernel Bool)).get (by rfl)

private abbrev formation : FormationCompiler.Derivation
    AnnotatedJudgementCheck.terminalLanguage.family (family Bool) :=
  .given (family Bool)

-- The true branch stores a proof-carrying intermediate, then reads its value.
private def next {input : (codes Bool).Field 1} (judgment : Inferred input) :
    Rooted (DynamicFibre later judgment) :=
  let result : DynamicFibre later judgment := ⟨sectionRule.value (actualMember judgment)⟩
  if (actualMember judgment).2 (vertex false) then
    (Rooted.atom (⟨result, rfl⟩ : { stored : DynamicFibre later judgment // stored = result })).map Subtype.val
  else
    Rooted.atom result

private theorem next_represents {input : (codes Bool).Field 1} :
    Represents sectionRule (next (input := input)) := by
  unfold Represents next
  dsimp only
  split <;> simp only [Rooted.canonical_map, Rooted.canonical_atom] <;> rfl

private theorem next_count {input : (codes Bool).Field 1} (judgment : Inferred input) :
    (next judgment).program.count = continuationLength ((actualMember judgment).2 (vertex false)) := by
  unfold next continuationLength
  dsimp only
  split <;> rfl

private theorem run_next_count (input : (codes Bool).Field 1) :
    (dynamicCut input formation next).nextNodes.length = continuationLength (input.code (vertex false)) := by
  let executed := dynamicCut input formation next
  change executed.nextNodes.length = _
  have length := executed.nextTrace.pending_length
  rw [terminal_eq_finished executed.tail.reachable executed.tail.terminal] at length
  simp only [initial, finished, List.length_nil, Nat.zero_add, List.length_finRange] at length
  rw [length, next_count, actualMember_exact]

/-- Reversal changes the actual continuation allocation in this nested open box. -/
theorem changed_allocation :
    (dynamicCut field formation next).nextNodes.length = 1 ∧
    (dynamicCut pulled formation next).nextNodes.length = 2 := by
  constructor <;> rw [run_next_count] <;> rfl

/-- The whole dependent output of the reversed run is the restriction of the original output. -/
theorem reverse_dynamicTotal :
    dynamicTotal (type := family Bool) later (dynamicCut pulled formation next).value =
      later.family.total.restrict (dynamicTotal (type := family Bool) later (dynamicCut field formation next).value) reverse := by
  have accepted : source.infer (kernel Bool) = some field := rfl
  obtain ⟨actualPulled, acceptedPulled, natural⟩ :=
    infer_dynamicTotal_reindex sectionRule formation (kernel Bool) source reverse accepted
      next next_represents
  have pulledChecked : (source.reindex reverse).infer (kernel Bool) = some pulled := by
    rw [← reversed_exact]
    rfl
  have same : actualPulled = pulled := Option.some.inj (acceptedPulled.symm.trans pulledChecked)
  subst actualPulled
  exact natural next next_represents

private def values (member : later.family.total.At 1) (flag : Bool) : Bool × Nat :=
  (member.1.2 (vertex flag), (member.2 (vertex flag)).val)

/-- The terminal pair keeps both the actual labels and their grade-indexed payloads. -/
theorem reverse_payload :
    values (dynamicTotal (type := family Bool) later (dynamicCut pulled formation next).value) false = (true, 3) ∧
    values (dynamicTotal (type := family Bool) later (dynamicCut pulled formation next).value) true = (false, 0) := by
  rw [dynamicTotal_run sectionRule formation next_represents]
  exact ⟨rfl, rfl⟩

end

end NatCubical.Glue.Sections.RecursiveKanJudgements.DynamicCutReindexExample
