import CubicalLexicalDirectResidualCompletion

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open FormationCompiler (Derivation)
open PresheafNat (terminal fibrantNat)
open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionPath)

namespace PrimitiveNameComputability

variable {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}

private def natAt (base : Presheaf.{0}) : Small base :=
  fibrantNat.reindex ⟨fun _ => (), fun _ _ => rfl⟩

private def functionBody (context : Presheaf.{0}) (value : Nat → Nat) :
    Section (natAt (natAt context).family.total) :=
  ⟨⟨fun point => ⟨point, value point.2⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

/-- Each natural input probes the section of an ordinary dependent
product at that argument, with no selection from the registry. -/
def functionReading (scope : Telescope context count) (value : Nat → Nat) : SurfaceReading scope :=
  .ofDecorated (.lambda (.given (natAt context)) (.given (.given _) (functionBody context value)))

theorem functionReading_eq_iff (point : context.At 0) (left right : Nat → Nat) :
    (functionReading scope left).inferredMember = (functionReading scope right).inferredMember ↔ left = right := by
  constructor
  · intro exactRead
    change InferredMember.mk _ (DependentPiSigma.lambda (functionBody context left)) _ =
      InferredMember.mk _ (DependentPiSigma.lambda (functionBody context right)) _ at exactRead
    have sections : DependentPiSigma.lambda (functionBody context left) = DependentPiSigma.lambda (functionBody context right) :=
      eq_of_heq ((InferredMember.mk.injEq ..).mp exactRead).2.1
    have bodies : (functionBody context left).member = (functionBody context right).member :=
      (pi_beta_open (functionBody context left)).symm.trans
        ((congrArg (fun applied => (openBody applied).member) sections).trans
          (pi_beta_open (functionBody context right)))
    funext input
    exact congrArg (fun map : Map (natAt context).family.total (natAt (natAt context).family.total).family.total =>
      (map.apply (d := 0) ⟨point, input⟩).2) bodies
  · intro same
    cases same
    rfl

def value (predicate : Nat → Nat → Bool) : Nat → Nat → Nat
  | 0, _ => 0
  | index + 1, time => if predicate index time then 1 else 0

/-- Each lookup is defined uniformly in the actual telescope. The
primitive term family takes only a bounded probe when evaluated at a
particular input. There are no conversion or boundary lookups. -/
def host (predicate : Nat → Nat → Bool) : Host where
  lexical := {
    conversions := ⟨fun _ _ => none⟩
    typeName _ _ := none
    termName whereScope label := some (functionReading whereScope (value predicate label))
    pathHead _ := none
    pathBoundary _ := none
    glueBoundary _ := none
    kanBoundary _ _ := none }
  name _ _ := none
  meaning _ _ _ := none
  extension := fun {_} {_} _ {_} {_} _ _ => none

theorem checkedName (predicate : Nat → Nat → Bool) (label : Nat) :
    Derives (host predicate) (.name (decls := decls) label) (functionReading scope (value predicate label)) :=
  .name rfl

private abbrev IncludesNameAliases (predicate : Nat → Nat → Bool) (rule : RootRelation) : Prop :=
  ∀ {c n} {s : Telescope c n} {ds : VariableDeclarations s} {first next : CutSource s ds},
    CheckedNameAliasRoot (host predicate) first next → rule.moves first next

private theorem alias_conversion {predicate : Nat → Nat → Bool} {rule : RootRelation}
    (aliases : IncludesNameAliases predicate rule)
    {left right : Nat} (exactRead : (functionReading scope (value predicate left)).inferredMember =
      (functionReading scope (value predicate right)).inferredMember) :
    ScriptClassConversion rule (scriptClass (.name (decls := decls) left)) (scriptClass (.name right)) := by
  rcases Nat.lt_trichotomy left right with smaller | same | larger
  · exact .single (.inr ⟨_, _, .root (aliases (.alias smaller (checkedName predicate right)
      (checkedName predicate left) exactRead.symm)), rfl, rfl⟩)
  · subst right
    exact .refl _
  · exact .single (.inl ⟨_, _, .root (aliases (.alias larger (checkedName predicate left)
      (checkedName predicate right) exactRead)), rfl, rfl⟩)

theorem name_conversion_iff_pointwise (predicate : Nat → Nat → Bool) (rule : RootRelation)
    (sound : RootSound rule (host predicate)) (aliases : IncludesNameAliases predicate rule)
    (point : context.At 0) (left right : Nat) :
    ScriptClassConversion rule (scriptClass (.name (decls := decls) left)) (scriptClass (.name right)) ↔
      value predicate left = value predicate right := by
  constructor
  · intro converts
    have same := ScriptClassConversion.observe_eq converts sound
    simp only [observeScriptClass_written, ← observe_exact, (checkedName predicate left).accepts,
      (checkedName predicate right).accepts, Option.map_some] at same
    exact (functionReading_eq_iff (scope := scope) point _ _).mp (Option.some.inj same)
  · intro same
    exact alias_conversion aliases ((functionReading_eq_iff (scope := scope) point _ _).mpr same)

theorem value_zero_iff (predicate : Nat → Nat → Bool) (index : Nat) :
    value predicate (index + 1) = value predicate 0 ↔ ∀ time, predicate index time = false := by
  constructor
  · intro same time
    have inspected := congrFun same time
    cases works : predicate index time
    · rfl
    · simp [value, works] at inspected
  · intro always
    funext time
    simp [value, always time]

/-- Testing conversion of these two actual checked written names
decides the universal negative proposition about the chosen process. -/
theorem name_conversion_iff_no_success (predicate : Nat → Nat → Bool) (rule : RootRelation)
    (sound : RootSound rule (host predicate)) (aliases : IncludesNameAliases predicate rule)
    (point : context.At 0) (index : Nat) :
    ScriptClassConversion rule (scriptClass (.name (decls := decls) (index + 1))) (scriptClass (.name 0)) ↔
      ∀ time, predicate index time = false :=
  (name_conversion_iff_pointwise (decls := decls) predicate rule sound aliases point _ _).trans (value_zero_iff _ _)

section FiniteSupport

variable {predicate : Nat → Nat → Bool}

/-- A computable upper bound for the possibly nonzero part of each
name reading. Labels need not share a uniform bound. -/
structure FiniteSupport (predicate : Nat → Nat → Bool) where
  bound : Nat → Nat
  outside : ∀ label time, bound label ≤ time → value predicate label time = 0

def compareNames (finite : FiniteSupport predicate) (left right : Nat) : Bool :=
  (List.range (max (finite.bound left) (finite.bound right))).all
    (fun time => value predicate left time == value predicate right time)

theorem compareNames_exact (finite : FiniteSupport predicate) (left right : Nat) :
    compareNames finite left right = true ↔ value predicate left = value predicate right := by
  simp only [compareNames, List.all_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · intro checked
    funext time
    by_cases inside : time < max (finite.bound left) (finite.bound right)
    · exact checked time inside
    · have outside := Nat.le_of_not_gt inside
      exact (finite.outside left time (Nat.le_trans (Nat.le_max_left _ _) outside)).trans
        (finite.outside right time (Nat.le_trans (Nat.le_max_right _ _) outside)).symm
  · intro equal time _
    exact congrFun equal time

def leastName (finite : FiniteSupport predicate) (label : Nat) : Nat :=
  ((List.range (label + 1)).find? (compareNames finite label)).getD label

theorem leastName_spec (finite : FiniteSupport predicate) (label : Nat) :
    leastName finite label ≤ label ∧ value predicate label = value predicate (leastName finite label) ∧
      ∀ other, value predicate label = value predicate other → leastName finite label ≤ other := by
  unfold leastName
  cases found : (List.range (label + 1)).find? (compareNames finite label) with
  | none =>
    have fail := List.find?_eq_none.mp found label (List.mem_range.mpr (Nat.lt_succ_self label))
    have yes := (compareNames_exact finite label label).mpr rfl
    rw [yes] at fail
    exact (fail rfl).elim
  | some chosen =>
    obtain ⟨read, member, earlier⟩ := List.find?_range_eq_some.mp found
    have small := Nat.le_of_lt_succ (List.mem_range.mp member)
    refine ⟨small, (compareNames_exact finite _ _).mp read, ?_⟩
    intro other equivalent
    change chosen ≤ other
    apply Nat.le_of_not_gt
    intro tooEarly
    have denied := earlier other tooEarly
    rw [(compareNames_exact finite _ _).mpr equivalent] at denied
    cases denied

theorem leastName_reaches (finite : FiniteSupport predicate) (label : Nat) :
    ContextSteps (checkedNameAliasRules (host predicate))
      (.name (decls := decls) label) (.name (leastName finite label)) := by
  obtain ⟨bound, checked, _⟩ := leastName_spec finite label
  rcases Nat.lt_or_eq_of_le bound with smaller | same
  · exact .single (.root (.alias smaller (checkedName predicate _) (checkedName predicate _)
      (congrArg (fun fn => (functionReading scope fn).inferredMember) checked)))
  · rw [same]
    exact .refl _

theorem leastName_terminal (finite : FiniteSupport predicate) (label : Nat) (point : context.At 0) :
    ∀ next, ¬ ContextStep (checkedNameAliasRules (host predicate)) (.name (decls := decls) (leastName finite label)) next := by
  intro next step
  cases step with
  | root move =>
    cases move with
    | alias smaller firstAt nextAt same =>
      have exactRead := (congrArg SurfaceReading.inferredMember (sameReading (checkedName predicate _) firstAt)).trans
        (same.trans (congrArg SurfaceReading.inferredMember (sameReading nextAt (checkedName predicate _))))
      have equivalent := (functionReading_eq_iff (scope := scope) point _ _).mp exactRead
      have least := (leastName_spec finite label).2.2 _ ((leastName_spec finite label).2.1.trans equivalent)
      exact Nat.not_lt_of_ge least smaller

theorem leastName_conversion_iff (finite : FiniteSupport predicate) (rule : RootRelation)
    (sound : RootSound rule (host predicate)) (aliases : IncludesNameAliases predicate rule)
    (point : context.At 0) (left right : Nat) :
    leastName finite left = leastName finite right ↔
      ScriptClassConversion rule (scriptClass (.name (decls := decls) left)) (scriptClass (.name right)) := by
  rw [name_conversion_iff_pointwise predicate rule sound aliases point]
  obtain ⟨_, leftReads, leftLeast⟩ := leastName_spec finite left
  obtain ⟨_, rightReads, rightLeast⟩ := leastName_spec finite right
  constructor
  · intro equal
    exact leftReads.trans ((congrArg (value predicate) equal).trans rightReads.symm)
  · intro equal
    exact Nat.le_antisymm (leftLeast _ (equal.trans rightReads)) (rightLeast _ (equal.symm.trans leftReads))

structure LocalPointTests where
  test : ∀ {localContext : Presheaf.{0}} {n : Nat} (_site : Telescope localContext n),
    Decidable (Nonempty (localContext.At 0))

private theorem functionReading_eq_of_no_point (empty : ¬ Nonempty (context.At 0))
    (left right : Nat → Nat) :
    (functionReading scope left).inferredMember = (functionReading scope right).inferredMember := by
  have sections : DependentPiSigma.lambda (functionBody context left) =
      DependentPiSigma.lambda (functionBody context right) := by
    apply section_eq_of_member
    apply Map.equal_of_apply_eq
    intro dimension cube
    exact (empty ⟨context.restrict cube (fun _ => .bottom)⟩).elim
  change InferredMember.mk _ (DependentPiSigma.lambda (functionBody context left)) _ =
    InferredMember.mk _ (DependentPiSigma.lambda (functionBody context right)) _
  exact (InferredMember.mk.injEq ..).mpr ⟨rfl, heq_of_eq sections, HEq.rfl⟩

def scopedLeastName (points : LocalPointTests) (finite : FiniteSupport predicate)
    (site : Telescope context count) (label : Nat) : Nat :=
  if @decide _ (points.test site) then leastName finite label else 0

theorem scopedLeastName_spec (points : LocalPointTests) (finite : FiniteSupport predicate) (label : Nat) :
    scopedLeastName points finite scope label ≤ label ∧
      (functionReading scope (value predicate label)).inferredMember =
        (functionReading scope (value predicate (scopedLeastName points finite scope label))).inferredMember ∧
      ∀ other, (functionReading scope (value predicate label)).inferredMember =
        (functionReading scope (value predicate other)).inferredMember → scopedLeastName points finite scope label ≤ other := by
  unfold scopedLeastName
  cases points.test scope with
  | isFalse empty =>
    exact ⟨Nat.zero_le _, functionReading_eq_of_no_point empty _ _, fun _ _ => Nat.zero_le _⟩
  | isTrue found =>
    obtain ⟨point⟩ := found
    have spec := leastName_spec finite label
    exact ⟨spec.1, (functionReading_eq_iff point _ _).mpr spec.2.1,
      fun _ exactRead => spec.2.2 _ ((functionReading_eq_iff point _ _).mp exactRead)⟩

private def selectName (points : LocalPointTests) (finite : FiniteSupport predicate) :
    (source : CutSource scope decls) → Option {target // CheckedNameAliasRoot (host predicate) source target}
  | .name label =>
    let chosen := scopedLeastName points finite scope label
    if smaller : chosen < label then
      some ⟨.name chosen, .alias smaller (checkedName predicate label) (checkedName predicate chosen)
        (scopedLeastName_spec points finite label).2.1⟩
    else none
  | _ => none

def nameSelector (points : LocalPointTests) (finite : FiniteSupport predicate) :
    RootSelector (checkedNameAliasRules (host predicate)) where
  next := selectName points finite
  exhausted source missing target edge := by
    cases edge with
    | alias smaller first next exactRead =>
      have reads := (congrArg SurfaceReading.inferredMember (sameReading (checkedName predicate _) first)).trans
        (exactRead.trans (congrArg SurfaceReading.inferredMember (sameReading next (checkedName predicate _))))
      have minimum := (scopedLeastName_spec points finite _).2.2 _ reads
      have strict := Nat.lt_of_le_of_lt minimum smaller
      simp [selectName, strict] at missing

/-- Use the checked least labels in the actual recursive scopes of
cuts, binders, Path endpoints, Glue faces and Kan walls. -/
def normalizeAliasTerms (points : LocalPointTests) (finite : FiniteSupport predicate)
    (source : CutSource scope decls) : FinishedReduction (checkedNameAliasRules (host predicate)) source :=
  match found : (nameSelector points finite).locate source with
  | none => ⟨source, .refl _, ((nameSelector points finite).locate_none_iff source).mp found⟩
  | some chosen =>
    let rest := normalizeAliasTerms points finite chosen.val
    ⟨rest.normal, .more chosen.property rest.path, rest.terminal⟩
termination_by source.nameCost
decreasing_by exact chosen.property.checkedNameAlias_cost_lt

theorem normalizeAliasTerms_readback (points : LocalPointTests) (finite : FiniteSupport predicate)
    (source : CutSource scope decls) (receiver : Conversions) :
    (compile (host predicate) source).bind (ParameterSurface.infer receiver) =
      (compile (host predicate) (normalizeAliasTerms points finite source).normal).bind (ParameterSurface.infer receiver) := by
  rw [observe_compiled, observe_compiled]
  exact ((normalizeAliasTerms points finite source).path.toEquality (checkedNameAliasRules_sound _)).observe_eq

private theorem normalizeAliasTerms_script_terminal (points : LocalPointTests) (finite : FiniteSupport predicate)
    (source : CutSource scope decls) :
    ∀ next, ¬ QuotientScriptStep (checkedNameAliasRules (host predicate))
      (scriptClass (normalizeAliasTerms points finite source).normal) next := by
  intro _ ⟨written, _, move, same, _⟩
  obtain ⟨after, step, _⟩ := move.replayScriptRepresentative (checkedNameAliasRules_replay _)
    (Quotient.exact (s := scriptSetoid scope decls) same)
  exact (normalizeAliasTerms points finite source).terminal after step

theorem normalizeAliasTerms_script_iff (points : LocalPointTests) (finite : FiniteSupport predicate)
    (first next : CutSource scope decls) :
    scriptClass (normalizeAliasTerms points finite first).normal =
      scriptClass (normalizeAliasTerms points finite next).normal ↔
      ScriptClassConversion (checkedNameAliasRules (host predicate)) (scriptClass first) (scriptClass next) := by
  have lifted {a b : CutSource scope decls} (path : ContextSteps (checkedNameAliasRules (host predicate)) a b) :
      ReductionPath (QuotientScriptStep (checkedNameAliasRules (host predicate))) (scriptClass a) (scriptClass b) :=
    path.lift scriptClass (fun move => .single ⟨_, _, move, rfl, rfl⟩)
  let fromFirst := lifted (normalizeAliasTerms points finite first).path
  let fromNext := lifted (normalizeAliasTerms points finite next).path
  rw [scriptConversion_iff_join_of_confluence (checkedNameAliasRules_confluent _) (scriptClass first) (scriptClass next)]
  constructor
  · intro equal
    exact ⟨_, fromFirst, equal.symm ▸ fromNext⟩
  · rintro ⟨middle, left, right⟩
    obtain ⟨further, fromNormal, fromMiddle⟩ := checkedNameAliasRules_confluent _ fromFirst left
    have exactFirst := ReductionPath.eq_of_normal (normalizeAliasTerms_script_terminal points finite first) fromNormal
    obtain ⟨last, fromOther, fromFurther⟩ := checkedNameAliasRules_confluent _ fromNext (right.trans fromMiddle)
    have exactOther := ReductionPath.eq_of_normal (normalizeAliasTerms_script_terminal points finite next) fromOther
    rw [← exactFirst] at fromFurther
    exact (ReductionPath.eq_of_normal (normalizeAliasTerms_script_terminal points finite first) fromFurther).trans exactOther.symm

end FiniteSupport

/-- A terminating adaptive test with Boolean answers to queries at
natural arguments. Each branch records its subsequent test. -/
inductive QueryTree : Type
  | answer (result : Bool)
  | ask (position : Nat) (respond : Bool → QueryTree)

def QueryTree.evaluate (tree : QueryTree) (stream : Nat → Bool) : Bool :=
  match tree with
  | .answer result => result
  | .ask position respond => (respond (stream position)).evaluate stream

def QueryTree.indices (tree : QueryTree) (stream : Nat → Bool) : List Nat :=
  match tree with
  | .answer _ => []
  | .ask position respond => position :: (respond (stream position)).indices stream

theorem QueryTree.evaluate_congr (tree : QueryTree) (first next : Nat → Bool)
    (agrees : ∀ position ∈ tree.indices first, first position = next position) :
    tree.evaluate first = tree.evaluate next := by
  induction tree with
  | answer => rfl
  | ask position respond subordinate =>
    have response := agrees position (.head _)
    simp only [QueryTree.evaluate]
    rw [← response]
    exact subordinate (first position) (fun index member => agrees index (.tail _ member))

private theorem le_sum_of_mem (position : Nat) {indices : List Nat} (member : position ∈ indices) :
    position ≤ indices.sum := by
  induction indices with
  | nil => cases member
  | cons first rest ih =>
    rcases List.mem_cons.mp member with equal | inRest
    · subst first
      simp
    · have bounded := ih inRest
      simp only [List.sum_cons]
      omega

/-- An all-zero function and a single late nonzero value look
identical on every query in the test's all-zero execution. -/
theorem QueryTree.no_zero_test_on_eventuallyZero (tree : QueryTree) :
    ¬ (∀ stream : Nat → Bool, (∃ bound, ∀ index, bound ≤ index → stream index = false) →
      (tree.evaluate stream = true ↔ ∀ index, stream index = false)) := by
  intro decides
  let zero : Nat → Bool := fun _ => false
  let late := (tree.indices zero).sum + 1
  let planted : Nat → Bool := fun index => decide (index = late)
  have same : tree.evaluate zero = tree.evaluate planted := by
    apply tree.evaluate_congr
    intro index member
    have smaller := Nat.lt_succ_of_le (le_sum_of_mem index member)
    have different : index ≠ late := Nat.ne_of_lt smaller
    simp [zero, planted, different]
  have zeroSupported : ∃ bound, ∀ index, bound ≤ index → zero index = false := ⟨0, fun _ _ => rfl⟩
  have plantedSupported : ∃ bound, ∀ index, bound ≤ index → planted index = false := by
    refine ⟨late + 1, ?_⟩
    intro index bigger
    have different : index ≠ late := by omega
    simp [planted, different]
  have agrees := (decides planted plantedSupported).mp (same ▸ (decides zero zeroSupported).mpr (fun _ => rfl))
  simpa [planted] using agrees late

private abbrev closed := Telescope.empty terminal
private abbrev closedDecls := VariableDeclarations.default closed

/-- No such finite probe tree decides the checked name conversion
for all presented Boolean streams, even in the empty telescope. -/
theorem QueryTree.no_uniform_name_test (tree : QueryTree) :
    ¬ (∀ stream : Nat → Bool,
      tree.evaluate stream = true ↔
        ScriptClassConversion (checkedNameAliasRules (host (fun _ => stream)))
          (scriptClass (.name (decls := closedDecls) 1)) (scriptClass (.name 0))) := by
  intro decides
  apply tree.no_zero_test_on_eventuallyZero
  intro stream _
  exact (decides stream).trans (name_conversion_iff_no_success (decls := closedDecls) (fun _ => stream)
    (checkedNameAliasRules (host (fun _ => stream))) (checkedNameAliasRules_sound _) (fun move => move) () 0)

end PrimitiveNameComputability

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
