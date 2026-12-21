import CubicalLexicalAnchoredIdentityRepair

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.AnchoredNames

open CutSource
open SimpleFunctions (ReductionPath)

variable {parameters : Presheaf.{0}} {names : AnchoredNames parameters} {host : Host}
variable {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}

/-- Admit a canonical merge at this occurrence only if its equation
already has a finite written witness in the retained calculus. -/
structure EndpointMergeTicket (base : RootRelation) (host : Host) (source : CutSource scope decls) where
  target : CutSource scope decls
  merge : CanonicalEndpointMerge host source target
  expands : SourceConversion base source target

namespace EndpointMergeTicket

variable {base : RootRelation} {beta : CutSource scope decls} {goal : ExpectedType context}

def ascribed (left right : EndpointSpelling host beta goal) (least : LeastWrittenAnnotation host decls goal)
    (lower : right.endpoint.label < left.endpoint.label)
    (expands : SourceConversion base (left.canonicalTerm least) (right.canonicalTerm least)) :
    EndpointMergeTicket base host (left.canonicalTerm least) :=
  ⟨right.canonicalTerm least, .ascribed left right least lower, expands⟩

def bare (left right : EndpointSpelling host beta goal) (least : LeastWrittenAnnotation host decls goal)
    (erases : IdentityAscriptionRoot host right.term (.name right.endpoint.label))
    (expands : SourceConversion base (left.canonicalTerm least) (.name right.endpoint.label)) :
    EndpointMergeTicket base host (left.canonicalTerm least) :=
  ⟨.name right.endpoint.label, .bare left right least erases, expands⟩

/-- Recheck whether the candidate really has its ordinary identity
erasure. The catalogue need only supply its original written equation. -/
def tryBare (profile : PrincipalSelectionProfile host)
    (left right : EndpointSpelling host beta goal) (least : LeastWrittenAnnotation host decls goal)
    (expands : SourceConversion base (left.canonicalTerm least) (.name right.endpoint.label)) :
    Option (EndpointMergeTicket base host (left.canonicalTerm least)) :=
  (profile.selectedAscriptionSelector.next right.term).map fun chosen =>
    bare left right least (LostEndpointProposal.selectedErasure profile chosen.property).2 expands

theorem tryBare_present_iff (profile : PrincipalSelectionProfile host)
    (left right : EndpointSpelling host beta goal) (least : LeastWrittenAnnotation host decls goal)
    (expands : SourceConversion base (left.canonicalTerm least) (.name right.endpoint.label)) :
    (tryBare profile left right least expands).isSome = true ↔
      IdentityAscriptionRoot host right.term (.name right.endpoint.label) := by
  cases chosen : profile.selectedAscriptionSelector.next right.term with
  | none =>
    simp only [tryBare, chosen, Option.map_none, Option.isSome_none, Bool.false_eq_true, false_iff]
    intro erases
    exact profile.selectedAscriptionSelector.exhausted right.term chosen _
      (profile.selectedAscription_moves_iff.mpr (.inr (.inl (.inl erases))))
  | some found =>
    simp only [tryBare, chosen, Option.map_some, Option.isSome_some, true_iff]
    exact (LostEndpointProposal.selectedErasure profile found.property).2

def tryAscribed (left right : EndpointSpelling host beta goal) (least : LeastWrittenAnnotation host decls goal)
    (expands : SourceConversion base (left.canonicalTerm least) (right.canonicalTerm least)) :
    Option (EndpointMergeTicket base host (left.canonicalTerm least)) :=
  if lower : right.endpoint.label < left.endpoint.label then some (ascribed left right least lower expands)
  else none

private def score {source : CutSource scope decls}
    (bound : Nat) (ticket : EndpointMergeTicket base host source) : Nat :=
  bound * ticket.target.reductionWeight + (canonicalEndpointMergeRank ticket.target).2

/-- Prefer the least target weight and then the least primitive label
among the finite rows. At a tie the original row order breaks ties. -/
def select {source : CutSource scope decls} (rows : List (EndpointMergeTicket base host source))
    (nonempty : rows ≠ []) : {ticket : EndpointMergeTicket base host source // ticket ∈ rows} :=
  let bound := (rows.map (fun row => (canonicalEndpointMergeRank row.target).2)).sum + 1
  ⟨rows.minOn (score bound) nonempty, List.minOn_mem⟩

theorem select_minimal {source : CutSource scope decls} (rows : List (EndpointMergeTicket base host source))
    (nonempty : rows ≠ []) {candidate : EndpointMergeTicket base host source} (listed : candidate ∈ rows) :
    let bound := (rows.map (fun row => (canonicalEndpointMergeRank row.target).2)).sum + 1
    score bound (select rows nonempty).val ≤ score bound candidate :=
  List.apply_minOn_le_of_mem listed

private theorem label_below_sum {source : CutSource scope decls} {rows : List (EndpointMergeTicket base host source)}
    {ticket : EndpointMergeTicket base host source} (listed : ticket ∈ rows) :
    (canonicalEndpointMergeRank ticket.target).2 <
      (rows.map (fun row => (canonicalEndpointMergeRank row.target).2)).sum + 1 := by
  induction rows with
  | nil => exact (List.not_mem_nil listed).elim
  | cons head remaining ih =>
    rcases List.mem_cons.mp listed with rfl | later
    · simp only [List.map_cons, List.sum_cons]
      omega
    · have contained := ih later
      simp only [List.map_cons, List.sum_cons]
      omega

/-- The chosen row has least weight. In that weight class it has
least label among the listed checked rows. -/
theorem select_weight_and_label {source : CutSource scope decls}
    (rows : List (EndpointMergeTicket base host source)) (nonempty : rows ≠ [])
    {candidate : EndpointMergeTicket base host source} (listed : candidate ∈ rows) :
    let winner := (select rows nonempty).val.target
    winner.reductionWeight ≤ candidate.target.reductionWeight ∧
      (winner.reductionWeight = candidate.target.reductionWeight →
        winner.primitiveLabelSum ≤ candidate.target.primitiveLabelSum) := by
  let bound := (rows.map (fun row => (canonicalEndpointMergeRank row.target).2)).sum + 1
  let winner := (select rows nonempty).val.target
  have minimal : bound * winner.reductionWeight + winner.primitiveLabelSum ≤
      bound * candidate.target.reductionWeight + candidate.target.primitiveLabelSum :=
    select_minimal rows nonempty listed
  refine ⟨Nat.le_of_not_gt ?_, ?_⟩
  · intro greater
    have inside : candidate.target.primitiveLabelSum < bound := label_below_sum listed
    have cap : bound * candidate.target.reductionWeight + candidate.target.primitiveLabelSum <
        bound * (candidate.target.reductionWeight + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      exact Nat.add_lt_add_left inside _
    have above := Nat.mul_le_mul_left bound greater
    exact (Nat.not_lt_of_ge minimal) (Nat.lt_of_lt_of_le cap (Nat.le_trans above (Nat.le_add_right _ _)))
  · intro equal
    have labels : bound * candidate.target.reductionWeight + winner.primitiveLabelSum ≤
      bound * candidate.target.reductionWeight + candidate.target.primitiveLabelSum :=
      (congrArg (fun weight => bound * weight + winner.primitiveLabelSum ≤
        bound * candidate.target.reductionWeight + candidate.target.primitiveLabelSum) equal).mp minimal
    exact Nat.le_of_add_le_add_left labels

end EndpointMergeTicket

/-- Every row belongs to the dependent scope of the `CutSource`
occurrence currently visited by the contextual selector. -/
abbrev EndpointMergeCatalogue (base : RootRelation) (host : Host) :=
  ∀ {context : Presheaf.{0}} {n : Nat} {scope : Telescope context n}
    {decls : VariableDeclarations scope} (source : CutSource scope decls), List (EndpointMergeTicket base host source)

namespace EndpointMergeCatalogue

variable {base : RootRelation} (table : EndpointMergeCatalogue base host)

def mergeRules : RootRelation :=
  ⟨fun first next => ∃ ticket ∈ table first, ticket.target = next⟩

def selector : RootSelector table.mergeRules where
  next first :=
    if empty : (table first).isEmpty = true then none
    else
      let best := EndpointMergeTicket.select (table first) (fun absent => empty (by simp [absent]))
      some ⟨best.val.target, ⟨best.val, best.property, rfl⟩⟩
  exhausted first missing _ step := by
    obtain ⟨ticket, listed, _⟩ := step
    split at missing
    · rename_i empty
      have absent := List.isEmpty_iff.mp empty
      rw [absent] at listed
      exact List.not_mem_nil listed
    · cases missing

theorem selector_next_absent (source : CutSource scope decls) :
    table.selector.next source = none ↔ table source = [] := by
  change (if empty : (table source).isEmpty = true then none
    else some _) = none ↔ table source = []
  split
  · rename_i empty
    exact ⟨fun _ => List.isEmpty_iff.mp empty, fun _ => rfl⟩
  · rename_i notEmpty
    constructor
    · intro impossible
      cases impossible
    · exact fun absent => (notEmpty (List.isEmpty_iff.mpr absent)).elim

theorem merge_checked {first next : CutSource scope decls} (step : table.mergeRules.moves first next) :
    CanonicalEndpointMerge host first next := by
  obtain ⟨ticket, _, rfl⟩ := step
  exact ticket.merge

theorem merge_expands {first next : CutSource scope decls} (step : table.mergeRules.moves first next) :
    SourceConversion base first next := by
  obtain ⟨ticket, _, rfl⟩ := step
  exact ticket.expands

end EndpointMergeCatalogue

private def decreasesStructure : RootRelation := ⟨fun first next => LexRankLt next first⟩

private def keepsStructure : RootRelation :=
  ⟨fun first next => next.preorderWord = first.preorderWord ∧ next.primitiveLabelSum = first.primitiveLabelSum⟩

private theorem context_keepsStructure {first next : CutSource scope decls}
    (step : ContextStep keepsStructure first next) :
    next.preorderWord = first.preorderWord ∧ next.primitiveLabelSum = first.primitiveLabelSum := by
  induction step with
  | root kept => exact kept
  | @composeWall _ _ _ _ beforeDecls _ _ guards before after index _ other ih =>
    have words : (fun i => (after i).preorderWord) = fun i => (before i).preorderWord := by
      funext i
      by_cases chosen : i = index
      · subst i
        exact ih.1
      · rw [other i chosen]
    have labels : (fun i => (after i).primitiveLabelSum) = fun i => (before i).primitiveLabelSum := by
      funext i
      by_cases chosen : i = index
      · subst i
        exact ih.2
      · rw [other i chosen]
    simp only [preorderWord, primitiveLabelSum, words, labels, and_self]
  | _ => simp_all only [preorderWord, primitiveLabelSum, and_self]

private theorem rank_eq_of_word {first next : CutSource scope decls}
    (word : next.preorderWord = first.preorderWord) : next.lexRank = first.lexRank := by
  have weight := congrArg List.length word
  rw [preorderWord_length, preorderWord_length] at weight
  exact Prod.ext weight (congrArg preorderValue word)

private def keepsWord (host : Host) : RootRelation :=
  ⟨fun first next => CanonicalEndpointMerge host first next ∧ next.preorderWord = first.preorderWord⟩

private theorem context_keepsWord {first next : CutSource scope decls}
    (step : ContextStep (keepsWord host) first next) :
    next.preorderWord = first.preorderWord := by
  induction step with
  | root stable => exact stable.2
  | @composeWall _ _ _ _ _ _ _ _ before after index _ other ih =>
    have words : (fun i => (after i).preorderWord) = fun i => (before i).preorderWord := by
      funext i
      by_cases chosen : i = index
      · subst i
        exact ih
      · rw [other i chosen]
    simp only [preorderWord, words]
  | _ => simp_all only [preorderWord]

/-- A compatible canonical merge either drops its type ascription
or retains the whole cut preorder and strictly lowers the name sum. -/
theorem EndpointMergeCatalogue.contextRank {base : RootRelation} (table : EndpointMergeCatalogue base host)
    {first next : CutSource scope decls} (step : ContextStep table.mergeRules first next) :
    LexRankLt next first ∨
      (next.lexRank = first.lexRank ∧ (canonicalEndpointMergeRank next).2 < (canonicalEndpointMergeRank first).2) := by
  let selected : RootRelation := ⟨fun source target => decreasesStructure.moves source target ∨
    (keepsWord host).moves source target⟩
  have recorded : ContextStep selected first next := step.weakenRoots (nextRule := selected) (by
    intro _ _ _ _ _ _ edge
    have merge := table.merge_checked edge
    cases merge with
    | ascribed first next least smaller => exact .inr ⟨.ascribed first next least smaller, rfl⟩
    | bare first next least erase => exact .inl (.inl (by decide : 1 < 2)))
  rcases ContextStep.splitRootUnion (left := decreasesStructure) (right := keepsWord host) recorded with strict | same
  · exact .inl (strict.decreasesLex (fun descended => descended))
  · have sameRank := rank_eq_of_word (context_keepsWord same)
    have canonical : ContextStep (canonicalEndpointMergeRules host) first next := by
      refine same.weakenRoots (nextRule := canonicalEndpointMergeRules host) ?_
      intro _ _ _ _ _ _ edge
      exact edge.1
    have grade := Prod.lex_def.mp (canonicalEndpointMerge_rank_lt canonical)
    have weight : next.reductionWeight = first.reductionWeight := congrArg Prod.fst sameRank
    refine .inr ⟨sameRank, ?_⟩
    rcases grade with smaller | ⟨_, smaller⟩
    · exact (Nat.not_lt_of_ge (Nat.le_of_eq weight.symm) smaller).elim
    · exact smaller

section Joint

variable (names : AnchoredNames parameters) (host : Host)
variable (catalogue : LostEndpointCatalogue) (profile : PrincipalSelectionProfile (names.install host))
variable (offers : IdentityCatalogue) (tests : names.ParameterTests)

private theorem repairedRank {first next : CutSource scope decls}
    (step : ContextStep (names.repairedRules host catalogue profile offers tests) first next) :
    LexRankLt next first ∨ next.lexRank = first.lexRank ∧ next.primitiveLabelSum = first.primitiveLabelSum := by
  let combined : RootRelation :=
    ⟨fun before after => decreasesStructure.moves before after ∨ keepsStructure.moves before after⟩
  have seen : ContextStep combined first next := step.weakenRoots (nextRule := combined) (by
    intro _ _ _ _ _ _ root
    rcases root with (anchored | selected | endpoint) | identity
    · exact .inl (.inl (names.eraseRules_decrease host anchored))
    · rcases profile.selectedAscription_moves_iff.mp selected with principal | administrative
      · exact .inl (.inl (profile.selected_decreases principal))
      · rcases administrative with (erases | code) | exposure
        · exact .inl (.inl erases.decreases)
        · cases code
          exact .inl (.inl (Nat.lt_succ_self _))
        · cases exposure
          exact .inr ⟨rfl, rfl⟩
    · exact .inl (catalogue.recovered_sound profile endpoint).decreases
    · obtain ⟨_, _, result, _, rfl⟩ := identity
      exact .inl result.property.decreases)
  rcases ContextStep.splitRootUnion (left := decreasesStructure) (right := keepsStructure) seen with smaller | stable
  · exact .inl (smaller.decreasesLex (fun descended => descended))
  · exact .inr ⟨rank_eq_of_word (context_keepsStructure stable).1, (context_keepsStructure stable).2⟩

def repairedWithLabelExtension (extension : RootRelation) : RootRelation :=
  ⟨fun first next => (names.repairedRules host catalogue profile offers tests).moves first next ∨ extension.moves first next⟩

/-- Extend the repaired calculus using its weakened structural rank
and a strict primitive-label decrease at a structural tie. Contextual
steps of the old rules at a tie preserve the entire label sum. -/
theorem repairedWith_labelExtension_stronglyNormalizing (extension : RootRelation)
    (rank : ∀ {first next : CutSource scope decls}, ContextStep extension first next →
      LexRankLt next first ∨
        (next.lexRank = first.lexRank ∧ (canonicalEndpointMergeRank next).2 < (canonicalEndpointMergeRank first).2)) :
    WellFounded (fun next first : CutSource scope decls =>
      ContextStep (names.repairedWithLabelExtension host catalogue profile offers tests extension) first next) := by
  let structureRank := Prod.lex Nat.lt_wfRel Nat.lt_wfRel
  let prior : WellFoundedRelation (CutSource scope decls) :=
    ⟨fun next first => ContextStep (names.repairedRules host catalogue profile offers tests) first next,
      names.repairedStrongNormalization host catalogue profile offers tests⟩
  let tail := Prod.lex Nat.lt_wfRel prior
  refine Subrelation.wf ?_ (InvImage.wf (fun term => (term.lexRank, (term.primitiveLabelSum, term)))
    (Prod.lex structureRank tail).wf)
  intro next first step
  rcases ContextStep.splitRootUnion (left := names.repairedRules host catalogue profile offers tests)
    (right := extension) step with earlier | added
  · rcases names.repairedRank host catalogue profile offers tests earlier with smaller | ⟨same, labels⟩
    · exact .left _ _ smaller.toProdLex
    · change Prod.Lex structureRank.rel tail.rel
        (next.lexRank, (next.primitiveLabelSum, next)) (first.lexRank, (first.primitiveLabelSum, first))
      rw [same, labels]
      exact .right _ (.right _ earlier)
  · rcases rank added with smaller | ⟨same, labels⟩
    · exact .left _ _ smaller.toProdLex
    · change Prod.Lex structureRank.rel tail.rel
        (next.lexRank, (next.primitiveLabelSum, next)) (first.lexRank, (first.primitiveLabelSum, first))
      rw [same]
      exact .right _ (.left _ _ labels)

/-- Prefer the repaired anchored phase before consulting the
additional exact root selector at the current occurrence. -/
def repairedWithLabelSelector {extension : RootRelation} (additional : RootSelector extension) :
    RootSelector (names.repairedWithLabelExtension host catalogue profile offers tests extension) where
  next source :=
    (((names.repairedSelector host catalogue profile offers tests).next source).map
      (fun chosen => ⟨chosen.val, .inl chosen.property⟩)).orElse fun _ =>
      (additional.next source).map (fun chosen => ⟨chosen.val, .inr chosen.property⟩)
  exhausted first absent next step := by
    cases found : (names.repairedSelector host catalogue profile offers tests).next first with
    | some chosen => simp [found] at absent
    | none =>
      have rejected : additional.next first = none := by simpa [found] using absent
      exact step.elim ((names.repairedSelector host catalogue profile offers tests).exhausted first found next)
        (additional.exhausted first rejected next)

theorem repairedWithLabelConversion_iff {extension : RootRelation}
    (expand : ∀ {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {ds : VariableDeclarations s}
      {a b : CutSource s ds}, extension.moves a b →
        SourceConversion (names.repairedRules host catalogue profile offers tests) a b)
    (first next : CutSource scope decls) :
    SourceConversion (names.repairedWithLabelExtension host catalogue profile offers tests extension) first next ↔
      SourceConversion (names.repairedRules host catalogue profile offers tests) first next := by
  constructor
  · apply SourceConversion.convert_via_roots
    intro _ _ _ _ _ _ edge
    exact edge.elim (fun old => .single (.inl (.root old))) expand
  · exact SourceConversion.convert_via_roots (rule := names.repairedRules host catalogue profile offers tests)
      (targetRule := names.repairedWithLabelExtension host catalogue profile offers tests extension)
      (fun earlier => .single (.inl (.root (.inl earlier))))

/-- The generic wrapper preserves the real contextual traversal of
the repaired phase and uses the additional positions certified by its
root selector. -/
def repairedWithLabelNormalize {extension : RootRelation} (additional : RootSelector extension)
    (rank : ∀ {first next : CutSource scope decls}, ContextStep extension first next →
      LexRankLt next first ∨
        (next.lexRank = first.lexRank ∧ (canonicalEndpointMergeRank next).2 < (canonicalEndpointMergeRank first).2))
    (source : CutSource scope decls) :
    FinishedReduction (names.repairedWithLabelExtension host catalogue profile offers tests extension) source :=
  (names.repairedWith_labelExtension_stronglyNormalizing host catalogue profile offers tests extension rank).fix
    (C := fun term => FinishedReduction (names.repairedWithLabelExtension host catalogue profile offers tests extension) term)
    (fun term descend =>
      let selector := names.repairedWithLabelSelector host catalogue profile offers tests additional
      match found : selector.locate term with
      | none => ⟨term, .refl _, (selector.locate_none_iff term).mp found⟩
      | some hit =>
        let rest := descend hit.val hit.property
        ⟨rest.normal, .more hit.property rest.path, rest.terminal⟩) source

variable (table : EndpointMergeCatalogue (names.repairedRules host catalogue profile offers tests) (names.install host))

def endpointMergeNormalize (source : CutSource scope decls) :
    FinishedReduction
      (names.repairedWithLabelExtension host catalogue profile offers tests table.mergeRules) source :=
  names.repairedWithLabelNormalize host catalogue profile offers tests table.selector table.contextRank source

theorem endpointMergeNormalize_conversion (source : CutSource scope decls) :
    SourceConversion (names.repairedRules host catalogue profile offers tests) source
      (names.endpointMergeNormalize host catalogue profile offers tests table source).normal := by
  let finished := names.endpointMergeNormalize host catalogue profile offers tests table source
  exact (names.repairedWithLabelConversion_iff host catalogue profile offers tests table.merge_expands
    source finished.normal).mp (finished.path.lift id (fun step => .single (.inl step)))

theorem endpointMergeNormalize_observe (stable : CarrierConversions host.lexical.conversions)
    (source : CutSource scope decls) :
    observe (names.install host) (names.endpointMergeNormalize host catalogue profile offers tests table source).normal =
      observe (names.install host) source := by
  have retained := names.endpointMergeNormalize_conversion host catalogue profile offers tests table source
  have original := (names.repairedConversion_iff host catalogue profile offers tests _ _).mp retained
  exact (original.toEquality (names.jointSound host catalogue profile stable)).observe_eq.symm

end Joint

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.AnchoredNames
