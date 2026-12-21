import CubicalLexicalDirectEffectiveEmptyQuotation
import CubicalLexicalDirectFiniteKanSelection
import CubicalLexicalDirectEndpointAscriptionClosure

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open SimpleFunctions (ReductionJoin ReductionPath)

variable {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
variable {decls : VariableDeclarations scope} {host : Host} {base : RootRelation}

abbrev HasWrittenAnnotation (host : Host) (decls : VariableDeclarations scope)
    (goal : ExpectedType context) :=
  (code : Expr .formation count scope.dimensionCount) × AnnotationAt host scope decls code goal

/-- The least checked spelling of this literal formed type in the
actual scope. Other checking metadata may vary. -/
structure LeastWrittenAnnotation (host : Host) (decls : VariableDeclarations scope) (goal : ExpectedType context) where
  selected : HasWrittenAnnotation host decls goal
  least : ∀ other : HasWrittenAnnotation host decls goal,
    writtenFormationRank selected.1 ≤ writtenFormationRank other.1

theorem LeastWrittenAnnotation.same_spelling {goal : ExpectedType context}
    (first next : LeastWrittenAnnotation host decls goal) :
    first.selected.1 = next.selected.1 :=
  writtenFormationRank_inj (Nat.le_antisymm (first.least next.selected) (next.least first.selected))

private def annotationAtReading {goal : ExpectedType context}
    {code : Expr .formation count scope.dimensionCount} {reading : Lexical.TypeReading context}
    (accepted : infer host scope decls code = some reading) (same : reading.expected = goal) :
    AnnotationAt host scope decls code goal := by
  cases reading with
  | mk expected metadata =>
    change expected = goal at same
    cases same
    exact ⟨metadata, (infer_iff host scope decls code _).mp accepted⟩

private def annotationAtKey {goal : ExpectedType context} (test : FormationGoalTest host decls goal) (key : Nat) :
    Option (HasWrittenAnnotation host decls goal) :=
  match SyntaxKey.decodeExprBodyNumber .formation count scope.dimensionCount key with
  | none => none
  | some code =>
    (infer host scope decls code).attach.bind fun read =>
      letI := test code read.val read.property
      if same : read.val.expected = goal then some ⟨code, annotationAtReading read.property same⟩ else none

private theorem annotationAtKey_exact {goal : ExpectedType context} (test : FormationGoalTest host decls goal)
    {key : Nat} {selected : HasWrittenAnnotation host decls goal} (found : annotationAtKey test key = some selected) :
    (SyntaxKey.exprTree selected.1).number = key := by
  unfold annotationAtKey at found
  cases decoded : SyntaxKey.decodeExprBodyNumber .formation count scope.dimensionCount key with
  | none => simp [decoded] at found
  | some code =>
    rw [decoded] at found
    obtain ⟨read, _, selected⟩ := Option.bind_eq_some_iff.mp found
    split at selected
    · cases selected
      exact (SyntaxKey.decodeExprBodyNumber_exact.mp decoded).symm
    · contradiction

private theorem annotationAtKey_complete {goal : ExpectedType context} (test : FormationGoalTest host decls goal)
    (known : HasWrittenAnnotation host decls goal) :
    (annotationAtKey test (SyntaxKey.exprTree known.1).number).isSome = true := by
  unfold annotationAtKey
  rw [SyntaxKey.decodeExprBodyNumber_encode]
  dsimp only
  rw [Option.attach_eq_some _ ⟨_, known.2.accepts.accepts⟩]
  simp

private theorem firstRange_exact {α : Type _} {test : Nat → Option α} {limit : Nat} {selected : α}
    (picked : (List.range limit).findSome? test = some selected) :
    ∃ key, key < limit ∧ test key = some selected ∧ ∀ k, k < key → test k = none := by
  obtain ⟨before, key, after, layout, found, reject⟩ := List.findSome?_eq_some_iff.mp picked
  have appears : key ∈ List.range limit := by rw [layout]; simp
  have upper := List.mem_range.mp appears
  refine ⟨key, upper, found, fun k small => ?_⟩
  have inRange := List.mem_range.mpr (Nat.lt_trans small upper)
  rw [layout, List.mem_append, List.mem_cons] at inRange
  rcases inRange with prior | equal | later
  · exact reject k prior
  · omega
  · have increasing : List.Pairwise (· < ·) (List.range limit) := List.pairwise_lt_range
    rw [layout, List.pairwise_append] at increasing
    have tooLarge := (List.pairwise_cons.mp increasing.2.1).1 _ later
    omega

/-- Read at most the keys below the previously accepted spelling.
Every checked candidate is decoded from its actual scoped key. -/
def leastWrittenAnnotation {goal : ExpectedType context} (known : HasWrittenAnnotation host decls goal)
    (test : FormationGoalTest host decls goal) : LeastWrittenAnnotation host decls goal :=
  let bound := (SyntaxKey.exprTree known.1).number
  match picked : (List.range bound).findSome? (annotationAtKey test) with
  | none =>
    ⟨known, fun other => Nat.le_of_not_gt (fun less => by
      have keyLess := (SyntaxKey.exprNumber_lt_iff_body_lt other.1 known.1).mp less
      have denied := List.findSome?_eq_none_iff.mp picked _ (List.mem_range.mpr keyLess)
      have succeeds := annotationAtKey_complete test other
      rw [denied] at succeeds
      contradiction)⟩
  | some found =>
    ⟨found, fun other => Nat.le_of_not_gt (fun less => by
      obtain ⟨key, _, selected, rejects⟩ := firstRange_exact picked
      have foundKey := annotationAtKey_exact test selected
      have keyLess := (SyntaxKey.exprNumber_lt_iff_body_lt other.1 found.1).mp less
      rw [foundKey] at keyLess
      have denied := rejects _ keyLess
      have succeeds := annotationAtKey_complete test other
      rw [denied] at succeeds
      contradiction)⟩

abbrev AscriptionGoalTests (host : Host) :=
  ∀ {c : Presheaf.{0}} {n : Nat} {s : Telescope c n}
    (decls : VariableDeclarations s) (goal : ExpectedType c), FormationGoalTest host decls goal

/-- Only strict aliases to the least accepted written spelling. -/
inductive CanonicalTypeAliasRoot (host : Host) : {c : Presheaf.{0}} → {n : Nat} →
    {s : Telescope c n} → {ds : VariableDeclarations s} → CutSource s ds → CutSource s ds → Prop
  | rename {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {ds : VariableDeclarations s}
      {written : Expr .formation n s.dimensionCount} {goal : ExpectedType c}
      {body : CutSource s ds} {raw : SurfaceReading s} {chosen : SurfaceAt s goal.form}
      (old : AnnotationAt host s ds written goal) (least : LeastWrittenAnnotation host ds goal)
      (child : Derives host body raw) (coercion : raw.coerce host.lexical.conversions goal.form = some chosen)
      (smaller : writtenFormationRank least.selected.1 < writtenFormationRank written) :
      CanonicalTypeAliasRoot host (.ascribeBuilt written body) (.ascribeBuilt least.selected.1 body)

theorem CanonicalTypeAliasRoot.as_alias {first next : CutSource scope decls}
    (move : CanonicalTypeAliasRoot host first next) : AscriptionAliasRoot host writtenFormationRank first next := by
  cases move with
  | rename old least child coercion smaller =>
    exact .changeType old.accepts least.selected.2.accepts child coercion smaller

theorem CanonicalTypeAliasRoot.targets_equal {first left right : CutSource scope decls}
    (one : CanonicalTypeAliasRoot host first left) (two : CanonicalTypeAliasRoot host first right) : left = right := by
  cases one with
  | rename old first _ _ _ =>
    cases two with
    | rename next second _ _ _ =>
      have expected := congrArg (fun read : Lexical.TypeReading context => read.expected)
        (Option.some.inj (old.accepts.accepts.symm.trans next.accepts.accepts))
      cases expected
      exact congrArg (fun written => CutSource.ascribeBuilt written _) (first.same_spelling second)

theorem CanonicalTypeAliasRoot.replay_body
    {old new : Expr .formation count scope.dimensionCount} {body next : CutSource scope decls}
    (step : CanonicalTypeAliasRoot host (.ascribeBuilt old body) (.ascribeBuilt new body))
    (moved : ContextualEquality host body next) :
    CanonicalTypeAliasRoot host (.ascribeBuilt old next) (.ascribeBuilt new next) := by
  cases step with
  | rename original least checked coercion smaller =>
    have ascribed := ContextualEquality.ascribeBuilt old moved
    obtain ⟨_, reached, _⟩ := ascribed.transport (.ascribeBuilt original.accepts checked coercion)
    obtain ⟨_, _, bodyAt, chose⟩ := Derives.ascribed_operand original.accepts reached
    exact .rename original least bodyAt chose smaller

def canonicalTypeAliasRules (host : Host) : RootRelation := ⟨CanonicalTypeAliasRoot host⟩

theorem canonicalTypeAlias_sound (host : Host) : RootSound (canonicalTypeAliasRules host) host := by
  intro _ _ _ _ _ _ move
  obtain ⟨checked⟩ := (CanonicalTypeAliasRoot.as_alias move).exact
  exact .principal checked

theorem LeastWrittenAnnotation.alias_from {goal : ExpectedType context}
    (least : LeastWrittenAnnotation host decls goal)
    {old : Expr .formation count scope.dimensionCount} (known : AnnotationAt host scope decls old goal)
    {body : CutSource scope decls} {raw : SurfaceReading scope} {chosen : SurfaceAt scope goal.form}
    (checked : Derives host body raw) (coercion : raw.coerce host.lexical.conversions goal.form = some chosen) :
    ContextSteps (canonicalTypeAliasRules host) (.ascribeBuilt old body) (.ascribeBuilt least.selected.1 body) := by
  rcases Nat.lt_or_eq_of_le (least.least ⟨old, known⟩) with smaller | same
  · exact .single (.root (.rename known least checked coercion smaller))
  · have equal := writtenFormationRank_inj same
    rw [equal]
    exact .refl _

/-- Every old checked alias has a directed join using only
canonical spelling changes. -/
theorem AscriptionAliasRoot.join_at_least (test : AscriptionGoalTests host)
    {first next : CutSource scope decls}
    (alias : AscriptionAliasRoot host writtenFormationRank first next) :
    ReductionJoin (ContextStep (canonicalTypeAliasRules host)) first next := by
  cases alias with
  | changeType oldAt newAt child chosen _ =>
    let canonical := leastWrittenAnnotation ⟨_, ⟨_, oldAt⟩⟩ (test decls _)
    exact ⟨_, canonical.alias_from ⟨_, oldAt⟩ child chosen, canonical.alias_from ⟨_, newAt⟩ child chosen⟩

def withCanonicalTypeAliases (host : Host) (base : RootRelation) : RootRelation :=
  ⟨fun first next => base.moves first next ∨ CanonicalTypeAliasRoot host first next⟩

/-- Replacing all checked aliases by the least-spelling policy
preserves exactly the old literal written conversion under every
compatible context and every retained base rule. -/
theorem canonicalTypeAliases_conservative (test : AscriptionGoalTests host) (first next : CutSource scope decls) :
    SourceConversion (withCanonicalTypeAliases host base) first next ↔
      SourceConversion (withAscriptionAliases base host writtenFormationRank) first next := by
  constructor
  · exact SourceConversion.convert_via_roots (rule := withCanonicalTypeAliases host base)
      (targetRule := withAscriptionAliases base host writtenFormationRank)
      (fun step => .single (.inl (.root (step.imp id CanonicalTypeAliasRoot.as_alias))))
  · apply SourceConversion.convert_via_roots
    intro _ _ localScope localDecls _ _ step
    rcases step with retained | alias
    · exact .single (.inl (.root (.inl retained)))
    · obtain ⟨_, fromFirst, fromNext⟩ := alias.join_at_least test
      have original {a b : CutSource localScope localDecls} (path : ContextSteps (canonicalTypeAliasRules host) a b) :
          SourceConversion (withCanonicalTypeAliases host base) a b :=
        path.lift id (fun move => .single (.inl (move.weakenRoots
          (nextRule := withCanonicalTypeAliases host base) Or.inr)))
      exact (original fromFirst).trans (original fromNext).reverse

theorem withCanonicalTypeAliases_sound (sound : RootSound base host) :
    RootSound (withCanonicalTypeAliases host base) host :=
  fun move => move.elim sound (canonicalTypeAlias_sound host)

theorem withCanonicalTypeAliases_terminating (decreases : RootLexDecreasing base) :
    WellFounded (fun next first : CutSource scope decls => ContextStep (withCanonicalTypeAliases host base) first next) :=
  Subrelation.wf
    (fun step => step.weakenRoots (firstRule := withCanonicalTypeAliases host base)
      (nextRule := withAscriptionAliases base host writtenFormationRank)
      (fun move => move.imp id CanonicalTypeAliasRoot.as_alias))
    (withAscriptionAliases_stronglyNormalizing writtenFormationRank decreases)

theorem CanonicalTypeAliasRoot.join_body
    {old new : Expr .formation count scope.dimensionCount} {body next : CutSource scope decls}
    (alias : CanonicalTypeAliasRoot host (.ascribeBuilt old body) (.ascribeBuilt new body))
    (sound : RootSound base host)
    (includes : ∀ {first after : CutSource scope decls}, CanonicalTypeAliasRoot host first after → base.moves first after)
    (moves : ContextSteps base body next) :
    ReductionJoin (ContextStep base) (.ascribeBuilt new body) (.ascribeBuilt old next) :=
  ⟨.ascribeBuilt new next, moves.lift (CutSource.ascribeBuilt new) (fun step => .single (ContextStep.ascribeBuilt new step)),
    .single (.root (includes (alias.replay_body (moves.toEquality sound))))⟩

theorem CanonicalTypeAliasRoot.join_identity {source renamed bare : CutSource scope decls}
    (alias : CanonicalTypeAliasRoot host source renamed) (erase : IdentityAscriptionRoot host source bare)
    (includes : IncludesIdentityAscription base host) :
    ReductionJoin (ContextStep base) renamed bare :=
  (erase.alias_join alias.as_alias includes).symm

/-- The exact endpoint repair continues after a least-spelling
change, provided the ambient reduction retains the existing
closure of repairs under checked outer aliases. -/
theorem CanonicalTypeAliasRoot.join_endpoint_repair {source renamed repaired : CutSource scope decls}
    (alias : CanonicalTypeAliasRoot host source renamed)
    (repair : (endpointRepairAfterAscriptionRules host).moves source repaired)
    (includes : ∀ {first next : CutSource scope decls},
      (endpointRepairAfterAscriptionRules host).moves first next → base.moves first next) :
    ReductionJoin (ContextStep base) renamed repaired :=
  ⟨repaired, .single (.root (includes (endpointRepairAfterAscription_append repair (.alias alias.as_alias)))),
    .refl _⟩

private def typeIdentityRules (host : Host) : RootRelation := ⟨IdentityAscriptionRoot host⟩

def canonicalIdentityTypeRules (host : Host) : RootRelation :=
  withCanonicalTypeAliases host (typeIdentityRules host)

private theorem canonicalIdentityType_sound (host : Host) : RootSound (canonicalIdentityTypeRules host) host := by
  apply withCanonicalTypeAliases_sound
  intro _ _ _ _ _ _ erase
  exact withIdentityAscriptions_sound (prior := principalRules_sound host) (.inr erase)

theorem canonicalIdentityType_rootPeaks (host : Host) : RootContextPeaks (canonicalIdentityTypeRules host) := by
  intro _ _ _ _ _ _ _ original competing
  rcases original with erase | alias
  · cases erase with
    | erase formed checked chosen =>
      cases competing with
      | root next =>
        rcases next with same | spelled
        · cases same
          exact ReductionJoin.refl _ _
        · exact (spelled.join_identity (base := canonicalIdentityTypeRules host)
            (.erase formed checked chosen) (fun root => .inl root)).symm
      | ascribeBuilt _ inner =>
        exact (IdentityAscriptionRoot.erase formed checked chosen).child_join
          (canonicalIdentityType_sound host) (fun root => .inl root) (.single inner)
  · cases alias with
    | rename old least child coercion smaller =>
      have chosen := CanonicalTypeAliasRoot.rename old least child coercion smaller
      cases competing with
      | root next =>
        rcases next with erase | same
        · exact chosen.join_identity erase (fun root => .inl root)
        · have equal := chosen.targets_equal same
          exact equal ▸ ReductionJoin.refl _ _
      | ascribeBuilt _ inner =>
        exact chosen.join_body (canonicalIdentityType_sound host) (fun root => .inr root) (.single inner)

theorem canonicalIdentityType_confluent (host : Host) {source first next : CutSource scope decls}
    (left : ContextSteps (canonicalIdentityTypeRules host) source first)
    (right : ContextSteps (canonicalIdentityTypeRules host) source next) :
    ReductionJoin (ContextStep (canonicalIdentityTypeRules host)) first next :=
  ContextSteps.confluent_of_rootPeaks (canonicalIdentityType_rootPeaks host)
    (withCanonicalTypeAliases_terminating (fun root => .inl (IdentityAscriptionRoot.decreases root))) left right

private def chooseCheckedAlias {goal : ExpectedType context}
    {original : Expr .formation count scope.dimensionCount} (known : AnnotationAt host scope decls original goal)
    {body : CutSource scope decls} {raw : SurfaceReading scope} {chosen : SurfaceAt scope goal.form}
    (checked : Derives host body raw) (coercion : raw.coerce host.lexical.conversions goal.form = some chosen)
    (test : FormationGoalTest host decls goal) :
    Option {target : CutSource scope decls // CanonicalTypeAliasRoot host (.ascribeBuilt original body) target} :=
  let least := leastWrittenAnnotation ⟨original, known⟩ test
  if smaller : writtenFormationRank least.selected.1 < writtenFormationRank original then
    some ⟨.ascribeBuilt least.selected.1 body, .rename known least checked coercion smaller⟩
  else none

/-- Recheck the written type, actual child and original conversion
before selecting a smaller spelling. -/
def selectCanonicalTypeAlias (test : AscriptionGoalTests host) (input : CutSource scope decls) :
    Option {target : CutSource scope decls // CanonicalTypeAliasRoot host input target} :=
  match input with
  | .ascribeBuilt original body => do
    let formed ← (infer host scope decls original).attach
    let child ← (eliminate host body).attach
    let chosen ← (child.val.coerce host.lexical.conversions formed.val.expected.form).attach
    chooseCheckedAlias (annotationAtReading formed.property rfl) (eliminate_reflects host body child.val child.property)
      chosen.property (test decls formed.val.expected)
  | _ => none

theorem selectCanonicalTypeAlias_complete (test : AscriptionGoalTests host)
    {first next : CutSource scope decls} (move : CanonicalTypeAliasRoot host first next) :
    (selectCanonicalTypeAlias test first).isSome = true := by
  cases move with
  | rename known least checked coercion smaller =>
    rename_i original goal body raw selected
    simp only [selectCanonicalTypeAlias]
    rw [Option.attach_eq_some _ ⟨⟨goal, known.metadata⟩, known.accepts.accepts⟩]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [Option.attach_eq_some _ ⟨raw, checked.accepts⟩]
    simp only [Option.bind_some]
    rw [Option.attach_eq_some _ ⟨selected, coercion⟩]
    simp only [Option.bind_some, chooseCheckedAlias]
    have computed := (leastWrittenAnnotation ⟨original, known⟩ (test decls goal)).same_spelling least
    split
    · rfl
    · rename_i rejected
      have actual : annotationAtReading known.accepts.accepts (rfl : goal = goal) = known := by
        cases known
        rfl
      simp only [actual, computed] at rejected
      exact (rejected smaller).elim

def canonicalTypeAliasSelector (test : AscriptionGoalTests host) : RootSelector (canonicalTypeAliasRules host) where
  next := selectCanonicalTypeAlias test
  exhausted input absent target allowed := by
    have available := selectCanonicalTypeAlias_complete test allowed
    rw [absent] at available
    cases available

/-- Iterate the actual selector under all compatible contexts,
including ordered dependent walls, using the old alias cost. -/
def normalizeCanonicalTypeAliases (test : AscriptionGoalTests host) (input : CutSource scope decls) :
    FinishedReduction (canonicalTypeAliasRules host) input :=
  let selector := canonicalTypeAliasSelector test
  match found : selector.locate input with
  | none => ⟨input, .refl _, (selector.locate_none_iff input).mp found⟩
  | some step =>
    let rest := normalizeCanonicalTypeAliases test step.val
    ⟨rest.normal, .more step.property rest.path, rest.terminal⟩
termination_by ascriptionCost writtenFormationRank input
decreasing_by
  exact (step.property.weakenRoots (nextRule := ascriptionAliasRules host writtenFormationRank)
    CanonicalTypeAliasRoot.as_alias).ascriptionAlias_descends.2

theorem normalizeCanonicalTypeAliases_observe (test : AscriptionGoalTests host) (input : CutSource scope decls) :
    observe host input = observe host (normalizeCanonicalTypeAliases test input).normal :=
  ((normalizeCanonicalTypeAliases test input).path.toEquality (canonicalTypeAlias_sound host)).observe_eq

theorem canonicalTypeAliases_rootPeaks (host : Host) : RootContextPeaks (canonicalTypeAliasRules host) := by
  intro _ _ _ _ _ _ _ original competing
  cases original with
  | rename old least child coercion smaller =>
    have move := CanonicalTypeAliasRoot.rename old least child coercion smaller
    cases competing with
    | root another =>
      have same := move.targets_equal another
      exact same ▸ ReductionJoin.refl _ _
    | ascribeBuilt _ inside =>
      exact move.join_body (canonicalTypeAlias_sound host) id (.single inside)

theorem normalizeCanonicalTypeAliases_unique (test : AscriptionGoalTests host)
    {source normal : CutSource scope decls}
    (path : ContextSteps (canonicalTypeAliasRules host) source normal)
    (terminal : ∀ target, ¬ ContextStep (canonicalTypeAliasRules host) normal target) :
    (normalizeCanonicalTypeAliases test source).normal = normal := by
  apply ContextSteps.terminal_unique_of_rootPeaks (canonicalTypeAliases_rootPeaks host)
  · refine Subrelation.wf ?_ (measure (ascriptionCost writtenFormationRank : CutSource scope decls → Nat)).wf
    intro next before step
    exact (step.weakenRoots (nextRule := ascriptionAliasRules host writtenFormationRank)
      CanonicalTypeAliasRoot.as_alias).ascriptionAlias_descends.2
  · exact (normalizeCanonicalTypeAliases test source).path
  · exact path
  · exact (normalizeCanonicalTypeAliases test source).terminal
  · exact terminal

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
