import CubicalLexicalDirectRankedWallMerges

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open SimpleFunctions (ReductionJoin ReductionPath)

variable {host : Host} {context : Presheaf.{0}} {scope : Telescope context n} {decls : VariableDeclarations scope}

/-- A bounded executable tag for an actual typed source. The tag may
inspect the entire syntax, including a finite table of literal terms. -/
abbrev WallTags (width : Nat) :=
  ∀ {c k} {site : Telescope c k} {variables : VariableDeclarations site}, CutSource site variables → Fin (width + 1)

namespace WallTagWord

variable {width : Nat}

def value : List (Fin (width + 1)) → Nat
  | [] => 0
  | digit :: tail => digit.val * (width + 1) ^ tail.length + value tail

theorem value_append (first next : List (Fin (width + 1))) :
    value (first ++ next) = value first * (width + 1) ^ next.length + value next := by
  induction first with
  | nil => simp [value]
  | cons digit rest ih =>
    simp only [List.cons_append, value, List.length_append, ih, Nat.pow_add, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

theorem value_lt (word : List (Fin (width + 1))) : value word < (width + 1) ^ word.length := by
  induction word with
  | nil => simp [value]
  | cons digit tail ih =>
    have below : digit.val * (width + 1) ^ tail.length + value tail <
        (digit.val + 1) * (width + 1) ^ tail.length := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_lt_add_left ih _
    exact Nat.lt_of_lt_of_le below (by
      rw [List.length_cons, Nat.pow_succ']
      exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt digit.isLt))

theorem value_inj_of_length {first next : List (Fin (width + 1))}
    (length : first.length = next.length) (equal : value first = value next) : first = next := by
  induction first generalizing next with
  | nil => exact (List.length_eq_zero_iff.mp length.symm).symm
  | cons before rest ih =>
    cases next with
    | nil => simp at length
    | cons after tail =>
      have tailLength : rest.length = tail.length := Nat.succ.inj length
      have firstBound := value_lt rest
      have nextBound := value_lt tail
      have numbers : before.val * (width + 1) ^ rest.length + value rest =
          after.val * (width + 1) ^ rest.length + value tail := by
        simpa only [value, ← tailLength] using equal
      have digit : before.val = after.val := by
        rcases Nat.lt_trichotomy before.val after.val with left | same | right
        · have separated := Nat.mul_le_mul_right ((width + 1) ^ rest.length) (Nat.succ_le_of_lt left)
          rw [Nat.succ_mul] at separated
          omega
        · exact same
        · have separated := Nat.mul_le_mul_right ((width + 1) ^ rest.length) (Nat.succ_le_of_lt right)
          rw [Nat.succ_mul] at separated
          rw [← tailLength] at nextBound
          omega
      have sameDigit : before = after := Fin.ext digit
      subst after
      exact congrArg (List.cons before) (ih tailLength (Nat.add_left_cancel numbers))

/-- A smaller equal-size block stays smaller with any common prefix
and arbitrary two suffixes of the same length. -/
theorem value_replace (leading oldBlock newBlock beforeSuffix afterSuffix : List (Fin (width + 1)))
    (blockSize : newBlock.length = oldBlock.length) (suffixSize : afterSuffix.length = beforeSuffix.length)
    (strict : value newBlock < value oldBlock) :
    value (leading ++ newBlock ++ afterSuffix) < value (leading ++ oldBlock ++ beforeSuffix) := by
  have bounded := value_lt afterSuffix
  rw [suffixSize] at bounded
  have gap := Nat.mul_le_mul_right ((width + 1) ^ beforeSuffix.length) (Nat.succ_le_of_lt strict)
  rw [Nat.succ_mul] at gap
  simp only [value_append, blockSize, suffixSize, Nat.add_mul]
  omega

private def collect : {arity : Nat} → (Fin arity → List (Fin (width + 1))) → List (Fin (width + 1))
  | 0, _ => []
  | _ + 1, rows => rows 0 ++ collect (fun i => rows i.succ)

private theorem collect_length {arity : Nat} (rows : Fin arity → List (Fin (width + 1))) (weights : Fin arity → Nat)
    (lengths : ∀ i, (rows i).length = weights i) : (collect rows).length = wallWeight weights := by
  induction arity with
  | zero => rfl
  | succ arity ih =>
    simp only [collect, wallWeight, List.length_append, lengths 0,
      ih (fun i => rows i.succ) (fun i => weights i.succ) (fun i => lengths i.succ)]

/-- The tag of a parent is read *after* its children. This keeps the
first changed digit inside the edited block even if the parent's
whole-term lookup changes. Kan's four positions retain its weight. -/
def word (tags : WallTags width) : {c : Presheaf.{0}} → {k : Nat} → {site : Telescope c k} →
    {variables : VariableDeclarations site} → CutSource site variables → List (Fin (width + 1))
  | _, _, _, _, term =>
    (match term with
    | .ascribe _ _ | .ascribeCode _ _ | .name _ | .variable _ => []
    | .ascribeBuilt _ child | .ascribeBuiltCode _ child | .cut _ child | .lambda _ child
    | .first child | .second child | .pathAbstract child | .pathApply child _ | .unglue child => word tags child
    | .apply leftTerm rightTerm | .pair _ _ leftTerm rightTerm | .glue _ leftTerm rightTerm =>
      word tags leftTerm ++ word tags rightTerm
    | .pathAt _ lower upper body => word tags lower ++ word tags upper ++ word tags body
    | .compose _ cap _ rows => word tags cap ++ collect (fun row => word tags (rows row)) ++ [0, 0, 0]) ++ [tags term]

theorem word_length (tags : WallTags width) (term : CutSource scope decls) : (word tags term).length = term.reductionWeight := by
  induction term with
  | compose family cap guards rows capLength rowLengths =>
    simp only [word, reductionWeight, List.length_append, List.length_cons, List.length_nil, capLength,
      collect_length (fun i => word tags (rows i)) (fun i => (rows i).reductionWeight) rowLengths]
  | _ => simp_all only [word, reductionWeight, List.length_append, List.length_nil, List.length_cons, Nat.zero_add]

theorem word_last (tags : WallTags width) (term : CutSource scope decls) : (word tags term).getLast? = some (tags term) := by
  cases term <;> simp [word, List.getLast?_append]

def Decrease (new old : List (Fin (width + 1))) : Prop := new.length = old.length ∧ value new < value old

private theorem Decrease.withSuffix {new old : List (Fin (width + 1))} (drop : Decrease new old)
    (tail : List (Fin (width + 1))) : Decrease (new ++ tail) (old ++ tail) := by
  refine ⟨by simp only [List.length_append, drop.1], ?_⟩
  exact value_replace [] old new tail tail drop.1 rfl drop.2

private theorem Decrease.withPrefix {new old : List (Fin (width + 1))} (drop : Decrease new old)
    (leading : List (Fin (width + 1))) : Decrease (leading ++ new) (leading ++ old) := by
  refine ⟨by simp only [List.length_append, drop.1], ?_⟩
  simpa only [List.append_nil] using value_replace leading old new [] [] drop.1 rfl drop.2

private theorem Decrease.withLast {new old : List (Fin (width + 1))} (drop : Decrease new old)
    (after before : Fin (width + 1)) : Decrease (new ++ [after]) (old ++ [before]) := by
  refine ⟨by simp only [List.length_append, List.length_cons, List.length_nil, drop.1], ?_⟩
  exact value_replace [] old new [before] [after] drop.1 rfl drop.2

private theorem collect_decrease {arity : Nat} (before after : Fin arity → List (Fin (width + 1))) (index : Fin arity)
    (unchanged : ∀ row, row ≠ index → before row = after row) (drop : Decrease (after index) (before index)) :
    Decrease (collect after) (collect before) := by
  induction arity with
  | zero => exact index.elim0
  | succ arity ih =>
    cases index using Fin.cases with
    | zero =>
      have tails : (fun row : Fin arity => after row.succ) = fun row => before row.succ :=
        funext fun row => (unchanged row.succ (Fin.succ_ne_zero _)).symm
      simp only [collect, tails]
      exact drop.withSuffix _
    | succ index =>
      have headEq : after 0 = before 0 := (unchanged 0 (fun same => Fin.succ_ne_zero index same.symm)).symm
      have middle := ih (fun row => before row.succ) (fun row => after row.succ) index
        (fun row different => unchanged row.succ (fun same => different (Fin.succ_inj.mp same))) drop
      simp only [collect, headEq]
      exact middle.withPrefix _

/-- Postorder comparison is stable at every compatible position,
even if replacing a child changes all enclosing whole-term tags. -/
theorem contextual_decrease (tags : WallTags width) {rule : RootRelation}
    (roots : ∀ {c k} {site : Telescope c k} {variables : VariableDeclarations site} {first next : CutSource site variables},
      rule.moves first next → Decrease (word tags next) (word tags first))
    {first next : CutSource scope decls} (step : ContextStep rule first next) :
    Decrease (word tags next) (word tags first) := by
  induction step with
  | root edge => exact roots edge
  | ascribeBuilt _ _ ih | ascribeBuiltCode _ _ ih | cut _ _ ih | lambda _ _ ih
  | first _ ih | second _ ih | pathAbstract _ ih | pathApply _ _ ih | unglue _ ih =>
    simp only [word]
    exact ih.withLast _ _
  | applyFn arg _ ih =>
    simp only [word]
    exact (ih.withSuffix (word tags arg)).withLast _ _
  | applyArg fn _ ih =>
    simp only [word]
    exact (ih.withPrefix (word tags fn)).withLast _ _
  | pairLeft _ _ right _ ih =>
    simp only [word]
    exact (ih.withSuffix (word tags right)).withLast _ _
  | pairRight _ _ left _ ih =>
    simp only [word]
    exact (ih.withPrefix (word tags left)).withLast _ _
  | pathLower _ upper body _ ih =>
    simp only [word]
    exact ((ih.withSuffix (word tags upper)).withSuffix (word tags body)).withLast _ _
  | pathUpper _ lower body _ ih =>
    simp only [word]
    exact ((ih.withPrefix (word tags lower)).withSuffix (word tags body)).withLast _ _
  | pathBody _ lower upper _ ih =>
    simp only [word]
    exact (ih.withPrefix (word tags lower ++ word tags upper)).withLast _ _
  | glueBase _ part _ ih =>
    simp only [word]
    exact (ih.withSuffix (word tags part)).withLast _ _
  | gluePart _ base _ ih =>
    simp only [word]
    exact (ih.withPrefix (word tags base)).withLast _ _
  | composeCap _ _ rows _ ih =>
    simp only [word]
    exact ((ih.withSuffix (collect (fun row => word tags (rows row)))).withSuffix [0, 0, 0]).withLast _ _
  | @composeWall _ _ _ _ _ _ cap _ before after index _ unchanged ih =>
    have changed := collect_decrease (fun row => word tags (before row)) (fun row => word tags (after row)) index
      (fun row other => congrArg (word tags) (unchanged row other)) ih
    simp only [word]
    exact ((changed.withPrefix (word tags cap)).withSuffix [0, 0, 0]).withLast _ _

end WallTagWord

abbrev LiteralWallTable (width : Nat) :=
  ∀ {c k} {site : Telescope c k} {variables : VariableDeclarations site}, Fin (width + 1) → Option (CutSource site variables)

/-- Compare a query only to an actual registered literal entry. -/
abbrev LiteralWallTests {width : Nat} (table : LiteralWallTable width) :=
  ∀ {c k} {site : Telescope c k} {variables : VariableDeclarations site}
    (query : CutSource site variables) (digit : Fin (width + 1)) (entry : CutSource site variables),
    table digit = some entry → Decidable (query = entry)

namespace LiteralWallTable

variable {width : Nat} (table : LiteralWallTable width) (tests : LiteralWallTests table)

private def checkDigit (query : CutSource scope decls) (digit : Fin (width + 1)) :
    Option {code : Fin (width + 1) // table code = some query} :=
  match entryAt : table digit with
  | none => none
  | some entry =>
    @dite _ _ (tests query digit entry entryAt)
      (fun exact => some ⟨digit, entryAt.trans (congrArg some exact.symm)⟩) (fun _ => none)

private def checkedDigit (query : CutSource scope decls) : Option {code : Fin (width + 1) // table code = some query} :=
  (List.finRange (width + 1)).findSome? (table.checkDigit tests query)

private theorem checkDigit_present {query : CutSource scope decls} {digit : Fin (width + 1)}
    (entry : table digit = some query) : (table.checkDigit tests query digit).isSome = true := by
  unfold checkDigit
  split
  · rename_i missing
    rw [missing] at entry
    cases entry
  · rename_i value visible
    have literal := Option.some.inj (visible.symm.trans entry)
    subst value
    split
    · rfl
    · rename_i different
      exact (different rfl).elim

def tags : WallTags width := fun query => ((table.checkedDigit tests query).map Subtype.val).getD 0

def registered (query : CutSource scope decls) : Bool := (table.checkedDigit tests query).isSome

theorem registered_exact (query : CutSource scope decls) :
    table.registered tests query = true ↔ ∃ digit, table digit = some query := by
  constructor
  · intro present
    obtain ⟨found, _⟩ := Option.isSome_iff_exists.mp present
    exact ⟨found.val, found.property⟩
  · rintro ⟨digit, entry⟩
    have here := table.checkDigit_present tests entry
    unfold registered checkedDigit
    cases selected : (List.finRange (width + 1)).findSome? (table.checkDigit tests query) with
    | none =>
      have denied := List.findSome?_eq_none_iff.mp selected digit (List.mem_finRange _)
      rw [denied] at here
      cases here
    | some _ => rfl

theorem tag_checked {term : CutSource scope decls} (registered : ∃ digit, table digit = some term) :
    table (table.tags tests term) = some term := by
  cases checked : table.checkedDigit tests term with
  | none =>
    obtain ⟨digit, entry⟩ := registered
    have denied := List.findSome?_eq_none_iff.mp checked digit (List.mem_finRange _)
    have present := table.checkDigit_present tests entry
    rw [denied] at present
    cases present
  | some read =>
    simpa only [tags, checked, Option.map_some, Option.getD_some] using read.property

theorem tags_separate {first next : CutSource scope decls}
    (left : ∃ digit, table digit = some first) (right : ∃ digit, table digit = some next)
    (same : table.tags tests first = table.tags tests next) : first = next :=
  Option.some.inj ((table.tag_checked tests left).symm.trans
    ((congrArg table same).trans (table.tag_checked tests right)))

end LiteralWallTable

private theorem ContextStep.preserves_labels {rule : RootRelation} {first next : CutSource scope decls}
    (step : ContextStep rule first next)
    (keeps : ∀ {c k} {site : Telescope c k} {variables : VariableDeclarations site} {a b : CutSource site variables},
      rule.moves a b → primitiveLabelSum b = primitiveLabelSum a) : primitiveLabelSum next = primitiveLabelSum first := by
  induction step with
  | root edge => exact keeps edge
  | @composeWall _ _ _ _ _ _ _ _ prior next index _ unchanged ih =>
    have equal : (fun row => primitiveLabelSum (next row)) = fun row => primitiveLabelSum (prior row) := by
      funext row
      by_cases selected : row = index
      · subst row
        exact ih
      · exact congrArg primitiveLabelSum (unchanged row selected).symm
    simp only [primitiveLabelSum, equal]
  | _ => simp_all only [primitiveLabelSum]

def taggedWallRank {width : Nat} (tags : WallTags width) (source : CutSource scope decls) : (Nat × Nat × Nat) × Nat :=
  (fullWallResidualRank source, WallTagWord.value (WallTagWord.word tags source))

structure TaggedWallMerge {width : Nat} (tags : WallTags width) (walls : RootRelation)
    (first next : CutSource scope decls) : Prop where
  fork : FullWallResidualFork walls first next
  tied : fullWallResidualRank next = fullWallResidualRank first
  lower : (taggedWallRank tags next).2 < (taggedWallRank tags first).2

def taggedWallMergeRules {width : Nat} (tags : WallTags width) (walls : RootRelation) : RootRelation :=
  ⟨TaggedWallMerge tags walls⟩

def rankedOrTaggedWallRules {width : Nat} (tags : WallTags width) (walls : RootRelation) : RootRelation :=
  ⟨fun source target => (rankedWallMergeRules walls).moves source target ∨ (taggedWallMergeRules tags walls).moves source target⟩

theorem ContextStep.liftTaggedWallTie {width : Nat} (tags : WallTags width) {rule : RootRelation}
    (drops : ∀ {c k} {site : Telescope c k} {variables : VariableDeclarations site} {a b : CutSource site variables},
      rule.moves a b → fullWallResidualRank b = fullWallResidualRank a ∧
        (taggedWallRank tags b).2 < (taggedWallRank tags a).2)
    {first next : CutSource scope decls} (step : ContextStep rule first next) :
    Prod.Lex WallRankLt Nat.lt (taggedWallRank tags next) (taggedWallRank tags first) := by
  have tagged := WallTagWord.contextual_decrease tags (rule := rule)
    (fun edge => ⟨by rw [WallTagWord.word_length, WallTagWord.word_length]; exact congrArg Prod.fst (drops edge).1, (drops edge).2⟩) step
  have size := tagged.1
  rw [WallTagWord.word_length, WallTagWord.word_length] at size
  have cost := step.preserves_ascriptionCost (fun edge => congrArg (fun rank => rank.2.1) (drops edge).1)
  have labels := step.preserves_labels (fun edge => congrArg (fun rank => rank.2.2) (drops edge).1)
  exact Prod.lex_def.mpr (.inr ⟨Prod.ext size (Prod.ext cost labels), tagged.2⟩)

/-- The four-part order lifts through compatible positions. For a
tied root the entire lower-order comparison stays inside its block. -/
theorem ContextStep.liftTaggedWallRank {width : Nat} (tags : WallTags width) {rule : RootRelation}
    (drops : ∀ {c k} {site : Telescope c k} {variables : VariableDeclarations site} {a b : CutSource site variables},
      rule.moves a b → Prod.Lex WallRankLt Nat.lt (taggedWallRank tags b) (taggedWallRank tags a))
    {first next : CutSource scope decls} (step : ContextStep rule first next) :
    Prod.Lex WallRankLt Nat.lt (taggedWallRank tags next) (taggedWallRank tags first) := by
  let strict : RootRelation := ⟨fun a b => rule.moves a b ∧ WallRankLt (fullWallResidualRank b) (fullWallResidualRank a)⟩
  let tied : RootRelation := ⟨fun a b => rule.moves a b ∧ fullWallResidualRank b = fullWallResidualRank a ∧
    (taggedWallRank tags b).2 < (taggedWallRank tags a).2⟩
  have divided : ContextStep ⟨fun a b => strict.moves a b ∨ tied.moves a b⟩ first next :=
    step.weakenRoots (fun edge => ((Prod.lex_def.mp (drops edge))).imp (fun drop => ⟨edge, drop⟩) (fun drop => ⟨edge, drop⟩))
  rcases ContextStep.splitRootUnion (left := strict) (right := tied) divided with senior | sibling
  · exact .left _ _ (senior.liftWallRank (rule := strict) (fun edge => edge.2))
  · exact sibling.liftTaggedWallTie tags (rule := tied) (fun edge => edge.2)

theorem TaggedWallMerge.contextual_rank {width : Nat} {tags : WallTags width} {walls : RootRelation}
    {first next : CutSource scope decls} (step : ContextStep (taggedWallMergeRules tags walls) first next) :
    Prod.Lex WallRankLt Nat.lt (taggedWallRank tags next) (taggedWallRank tags first) :=
  step.liftTaggedWallTie tags (rule := taggedWallMergeRules tags walls) (fun edge => ⟨edge.tied, edge.lower⟩)

theorem tag_eq_of_rank_eq {width : Nat} (tags : WallTags width) {first next : CutSource scope decls}
    (same : taggedWallRank tags first = taggedWallRank tags next) : tags first = tags next := by
  have size : (WallTagWord.word tags first).length = (WallTagWord.word tags next).length := by
    rw [WallTagWord.word_length, WallTagWord.word_length]
    exact congrArg (fun rank => rank.1.1) same
  have words := WallTagWord.value_inj_of_length size (congrArg Prod.snd same)
  have last := congrArg List.getLast? words
  exact Option.some.inj (by simpa only [WallTagWord.word_last] using last)

theorem LiteralWallTable.taggedRank_separates {width : Nat} (table : LiteralWallTable width)
    (tests : LiteralWallTests table) {first next : CutSource scope decls}
    (left : ∃ digit, table digit = some first) (right : ∃ digit, table digit = some next)
    (same : taggedWallRank (table.tags tests) first = taggedWallRank (table.tags tests) next) : first = next :=
  table.tags_separate tests left right (tag_eq_of_rank_eq (table.tags tests) same)

namespace GuardedKanProfile

variable (profile : GuardedKanProfile host) (least : AscriptionGoalTests host)
variable (graphs : NamedWallGraphs (profile.canonicalRoot least)) (records : ErasureSlideCatalogue (profile.canonicalRoot least))
variable {width : Nat} (tags : WallTags width)

local notation "Earlier" => profile.selectedWithRankedWallMerges least graphs records

def selectedWithTaggedWallMerges : RootRelation :=
  ⟨fun first next => (Earlier).moves first next ∨ (taggedWallMergeRules tags (profile.canonicalRoot least)).moves first next⟩

local notation "Extended" => profile.selectedWithTaggedWallMerges least graphs records tags

theorem taggedWallMerges_conversion_iff (first next : CutSource scope decls) :
    SourceConversion Extended first next ↔ SourceConversion Earlier first next := by
  constructor
  · intro path
    apply path.convert_via_roots
    intro _ _ _ _ _ _ edge
    rcases edge with old | merge
    · exact .single (.inl (.root old))
    · exact merge.fork.convert.convert_via_roots (fun root =>
        (profile.canonicalRoot_expands_in_components least graphs records root).map id
          (fun step => step.weakenRoots (nextRule := Earlier) Or.inl))
  · intro path
    exact path.map id (fun step => step.weakenRoots Or.inl)

theorem taggedWallMerges_stronglyNormalizing :
    WellFounded (fun next first : CutSource scope decls => ContextStep Extended first next) := by
  let wallRank := Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel Nat.lt_wfRel)
  refine Subrelation.wf ?_ (InvImage.wf (taggedWallRank tags) (Prod.lex wallRank Nat.lt_wfRel).wf)
  intro _ _ step
  rcases ContextStep.splitRootUnion (left := Earlier)
    (right := taggedWallMergeRules tags (profile.canonicalRoot least)) step with old | merge
  · exact Prod.Lex.left _ _ (profile.rankedWallMerges_rank least graphs records old)
  · exact TaggedWallMerge.contextual_rank merge

theorem taggedWallFork_join {first next : CutSource scope decls}
    (fork : FullWallResidualFork (profile.canonicalRoot least) first next)
    (ties : taggedWallRank tags first = taggedWallRank tags next → first = next) :
    ReductionJoin (ContextStep Extended) first next := by
  by_cases original : fullWallResidualRank first = fullWallResidualRank next
  · rcases Nat.lt_trichotomy (taggedWallRank tags first).2 (taggedWallRank tags next).2 with smaller | same | larger
    · exact ⟨first, .refl _, .single (.root (.inr ⟨fork.reverse, original, smaller⟩))⟩
    · cases ties (Prod.ext original same)
      exact ReductionJoin.refl _ _
    · exact ⟨next, .single (.root (.inr ⟨fork, original.symm, larger⟩)), .refl _⟩
  · exact (profile.rankedWallFork_join least graphs records fork (fun same => (original same).elim)).map id
      (fun step => step.weakenRoots (nextRule := Extended) Or.inl)

theorem taggedWallFork_join_registered (table : LiteralWallTable width) (tests : LiteralWallTests table)
    {first next : CutSource scope decls} (fork : FullWallResidualFork (profile.canonicalRoot least) first next)
    (left : ∃ digit, table digit = some first) (right : ∃ digit, table digit = some next) :
    ReductionJoin (ContextStep (profile.selectedWithTaggedWallMerges least graphs records (table.tags tests))) first next :=
  profile.taggedWallFork_join least graphs records (table.tags tests) fork (table.taggedRank_separates tests left right)

section FiniteChoice

variable (table : LiteralWallTable width) (tests : LiteralWallTests table)

def allWallTargetsRegistered (source : CutSource scope decls) : Bool :=
  ((profile.canonicalWallEnumerator least).roots source).all fun candidate => table.registered tests candidate.val

theorem allWallTargetsRegistered_exact (source : CutSource scope decls) :
    profile.allWallTargetsRegistered least table tests source = true ↔
      ∀ target, profile.canonicalMoves least source target → ∃ digit, table digit = some target := by
  constructor
  · intro checked target step
    obtain ⟨candidate, listed, literal⟩ := (profile.canonicalWallEnumerator least).complete step
    rw [← literal]
    exact (table.registered_exact tests _).mp (List.all_eq_true.mp checked candidate listed)
  · intro checked
    exact List.all_eq_true.mpr (fun entry _ => (table.registered_exact tests _).mpr (checked entry.val entry.property))

/-- Select within the original minimum-rank rows after checking
literal table coverage of every actual candidate. With incomplete
coverage this optimization declines to choose. -/
def taggedWallTarget (source : CutSource scope decls) : Option {target // profile.canonicalMoves least source target} :=
  if profile.allWallTargetsRegistered least table tests source then
    (profile.rankedWallTarget least source).bind fun primary =>
      (((profile.canonicalWallEnumerator least).roots source).filter fun row =>
        fullWallResidualRank row.val == fullWallResidualRank primary.val).minOn?
        (fun row => (taggedWallRank (table.tags tests) row.val).2)
  else none

theorem taggedWallTarget_reached {source target : CutSource scope decls}
    {chosen : {result // profile.canonicalMoves least source result}}
    (choice : profile.taggedWallTarget least table tests source = some chosen)
    (candidate : profile.canonicalMoves least source target) :
    ContextSteps (rankedOrTaggedWallRules (table.tags tests) (profile.canonicalRoot least)) target chosen.val := by
  unfold taggedWallTarget at choice
  split at choice
  · rename_i checked
    obtain ⟨primary, picked, chosenAt⟩ := Option.bind_eq_some_iff.mp choice
    have chosenEntry := List.minOn?_mem chosenAt
    have primaryRank : fullWallResidualRank chosen.val = fullWallResidualRank primary.val :=
      beq_iff_eq.mp (List.mem_filter.mp chosenEntry).2
    have fork : FullWallResidualFork (profile.canonicalRoot least) target chosen.val := by
      cases source <;> try exact candidate.elim
      case compose family guards cap walls =>
        exact ⟨⟨_, family, cap, guards, walls, candidate, chosen.property⟩⟩
    rcases profile.rankedWallTarget_minimal least picked candidate with tie | smaller
    · obtain ⟨row, listed, literal⟩ := (profile.canonicalWallEnumerator least).complete candidate
      have inMinimum : row ∈ ((profile.canonicalWallEnumerator least).roots source).filter
          (fun result => fullWallResidualRank result.val == fullWallResidualRank primary.val) := by
        apply List.mem_filter.mpr
        exact ⟨listed, beq_iff_eq.mpr ((congrArg fullWallResidualRank literal).trans tie.symm)⟩
      have atLeast := List.minOn_eq_of_minOn?_eq_some chosenAt
      have bound : (taggedWallRank (table.tags tests) chosen.val).2 ≤ (taggedWallRank (table.tags tests) target).2 := by
        rw [← literal, ← atLeast]
        exact List.apply_minOn_le_of_mem (β := Nat) (f := fun cand => (taggedWallRank (table.tags tests) cand.val).2) inMinimum
      rcases Nat.lt_or_eq_of_le bound with drop | same
      · exact .single (.root (.inr ⟨fork, primaryRank.trans tie, drop⟩))
      · have registers := (profile.allWallTargetsRegistered_exact least table tests source).mp checked
        have equal := table.taggedRank_separates tests (registers _ chosen.property) (registers _ candidate)
          (Prod.ext (primaryRank.trans tie) same)
        cases equal
        exact .refl _
    · have drop : WallRankLt (fullWallResidualRank chosen.val) (fullWallResidualRank target) := primaryRank.symm ▸ smaller
      exact .single (.root (.inl ⟨fork, drop⟩))
  · cases choice

def taggedFilteredMoves (source target : CutSource scope decls) : Prop :=
  match profile.taggedWallTarget least table tests source with
  | some chosen => target = chosen.val
  | none => profile.canonicalMoves least source target

def taggedFilteredRules : RootRelation := ⟨profile.taggedFilteredMoves least table tests⟩

theorem taggedFiltered_canonical {source target : CutSource scope decls}
    (step : profile.taggedFilteredMoves least table tests source target) : profile.canonicalMoves least source target := by
  cases choice : profile.taggedWallTarget least table tests source with
  | none => simpa only [taggedFilteredMoves, choice] using step
  | some chosen =>
    have targetEq : target = chosen.val := by simpa only [taggedFilteredMoves, choice] using step
    exact targetEq.symm ▸ chosen.property

def taggedFilteredEnumerator : FiniteRootEnumerator (profile.taggedFilteredRules least table tests) where
  roots source :=
    match choice : profile.taggedWallTarget least table tests source with
    | none => ((profile.canonicalWallEnumerator least).roots source).map fun row =>
      ⟨row.val, by simpa only [taggedFilteredRules, taggedFilteredMoves, canonicalRoot, choice] using row.property⟩
    | some chosen => [⟨chosen.val, by simp only [taggedFilteredRules, taggedFilteredMoves, choice]⟩]
  complete := by
    intro _ _ _ _ source target edge
    split
    · rename_i choice
      have canonical : (profile.canonicalRoot least).moves source target := by simpa only
        [taggedFilteredRules, taggedFilteredMoves, canonicalRoot, choice] using edge
      obtain ⟨row, listed, same⟩ := (profile.canonicalWallEnumerator least).complete canonical
      exact ⟨_, List.mem_map.mpr ⟨row, listed, rfl⟩, same⟩
    · rename_i chosen choice
      have same : target = chosen.val := by simpa only [taggedFilteredRules, taggedFilteredMoves, choice] using edge
      exact ⟨_, List.mem_singleton_self _, same.symm⟩

/-- In the presence of the two genuine rank orientations, choosing
the checked tagged minimum retains every original canonical equation. -/
theorem taggedFiltered_conversion_iff_with (extra : RootRelation)
    (includes : ∀ {c k} {site : Telescope c k} {variables : VariableDeclarations site} {a b : CutSource site variables},
      (rankedOrTaggedWallRules (table.tags tests) (profile.canonicalRoot least)).moves a b → extra.moves a b)
    (first next : CutSource scope decls) :
    SourceConversion ⟨fun a b => extra.moves a b ∨ profile.taggedFilteredMoves least table tests a b⟩ first next ↔
      SourceConversion ⟨fun a b => extra.moves a b ∨ profile.canonicalMoves least a b⟩ first next := by
  let filtered : RootRelation := ⟨fun a b => extra.moves a b ∨ profile.taggedFilteredMoves least table tests a b⟩
  constructor
  · intro path
    exact path.map id (fun step => step.weakenRoots (firstRule := filtered)
      (nextRule := ⟨fun a b => extra.moves a b ∨ profile.canonicalMoves least a b⟩)
      (fun root => root.imp id (profile.taggedFiltered_canonical least table tests)))
  · intro path
    apply path.convert_via_roots
    intro _ _ _ _ source target edge
    rcases edge with retained | canonical
    · exact .single (.inl (.root (.inl retained)))
    · cases choice : profile.taggedWallTarget least table tests source with
      | none =>
        have kept : profile.taggedFilteredMoves least table tests source target := by
          simpa only [taggedFilteredMoves, choice] using canonical
        exact .single (.inl (.root (.inr kept)))
      | some chosen =>
        have kept : profile.taggedFilteredMoves least table tests source chosen.val := by
          simp only [taggedFilteredMoves, choice]
        have chosenPath : SourceConversion filtered source chosen.val := .single (.inl (.root (.inr kept)))
        have actual : SourceConversion filtered target chosen.val := (profile.taggedWallTarget_reached least table tests choice canonical).lift id
          (fun step => .single (.inl (step.weakenRoots (nextRule := filtered) (fun root => .inl (includes root)))))
        exact chosenPath.trans actual.reverse

end FiniteChoice

end GuardedKanProfile

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
