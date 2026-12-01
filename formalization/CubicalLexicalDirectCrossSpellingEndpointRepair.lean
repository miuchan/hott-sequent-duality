import CubicalLexicalDirectEffectiveEndpointRepair
import CubicalLexicalDirectCanonicalAscriptionAliases

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open SimpleFunctions (ReductionJoin ReductionPath)
open BoundSides (Dimension)

variable {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
variable {decls : VariableDeclarations scope} {host : Host}

/-- Keep the genuine endpoint certificate and the result of checking
its old annotation against the common beta goal. -/
structure EndpointSpelling (host : Host) (beta : CutSource scope decls) (goal : ExpectedType context) where
  written : Expr .formation count scope.dimensionCount
  endpoint : NamedEndpointCertificate host beta written
  annotation : AnnotationAt host scope decls written goal

namespace EndpointSpelling

variable {beta : CutSource scope decls} {goal : ExpectedType context}

def term (entry : EndpointSpelling host beta goal) : CutSource scope decls := entry.endpoint.ascribed

def canonicalTerm (entry : EndpointSpelling host beta goal) (least : LeastWrittenAnnotation host decls goal) :
    CutSource scope decls :=
  .ascribeBuilt least.selected.1 (.name entry.endpoint.label)

private def formAtGoal {written : Expr .formation count scope.dimensionCount}
    {reading : Lexical.TypeReading context} (formed : infer host scope decls written = some reading)
    (same : reading.expected = goal) : AnnotationAt host scope decls written goal := by
  cases reading with
  | mk expected metadata =>
    change expected = goal at same
    cases same
    exact ⟨metadata, (infer_iff _ _ _ _ _).mp formed⟩

/-- Check the written annotation itself, including the literal
formation identity, at its occurrence. The common goal test is
called only on actual checker outputs. -/
def prepare {written : Expr .formation count scope.dimensionCount}
    (certificate : NamedEndpointCertificate host beta written) (test : FormationGoalTest host decls goal) :
    Option (EndpointSpelling host beta goal) := do
  let found ← (infer host scope decls written).attach
  letI := test written found.val found.property
  if same : found.val.expected = goal then
    some ⟨written, certificate, formAtGoal found.property same⟩
  else none

theorem annotation_from_checkedBeta {written : Expr .formation count scope.dimensionCount}
    (certificate : NamedEndpointCertificate host beta written) {read : SurfaceReading scope}
    (checked : Derives host beta read) :
    Nonempty (AnnotationAt host scope decls written (inferredExpected read.inferredMember)) := by
  obtain ⟨_, target, exactRead⟩ := (endpointRepairAfterAscription_sound host certificate.original_repair).transport checked
  change Derives host (.ascribeBuilt written (.name certificate.label)) _ at target
  cases target with
  | ascribeBuilt offered child selected =>
    rename_i formed raw used
    have same : formed.expected = inferredExpected read.inferredMember :=
      ((congrArg inferredExpected exactRead).trans (congrArg inferredExpected (SurfaceAt.literalReading used))).symm
    exact ⟨formAtGoal offered.accepts same⟩

theorem prepare_from_checkedBeta {written : Expr .formation count scope.dimensionCount}
    (certificate : NamedEndpointCertificate host beta written) {read : SurfaceReading scope}
    (checked : Derives host beta read) (test : FormationGoalTest host decls (inferredExpected read.inferredMember)) :
    (prepare certificate test).isSome = true := by
  obtain ⟨offered⟩ := annotation_from_checkedBeta certificate checked
  unfold prepare
  rw [Option.attach_eq_some _ ⟨_, offered.accepts.accepts⟩]
  simp only [Option.bind_eq_bind, Option.bind_some]
  split
  · rfl
  · contradiction

theorem alias_to_least (entry : EndpointSpelling host beta goal) (least : LeastWrittenAnnotation host decls goal) :
    ContextSteps (canonicalTypeAliasRules host) entry.term (entry.canonicalTerm least) := by
  obtain ⟨checked⟩ := entry.endpoint.fork.exact
  obtain ⟨_, _, operand, chosen⟩ := Derives.ascribed_operand entry.annotation.accepts checked.targetAt
  exact least.alias_from entry.annotation operand chosen

private theorem erase_at_spelling {old next : Expr .formation count scope.dimensionCount} {body : CutSource scope decls}
    (previous : AnnotationAt host scope decls old goal) (moved : AnnotationAt host scope decls next goal)
    (erase : IdentityAscriptionRoot host (.ascribeBuilt old body) body) :
    IdentityAscriptionRoot host (.ascribeBuilt next body) body := by
  cases erase with
  | erase actual bodyAt query =>
    have same := Option.some.inj (actual.accepts.symm.trans previous.accepts.accepts)
    cases same
    exact .erase moved.accepts bodyAt query

theorem canonicalErasure_iff (entry : EndpointSpelling host beta goal) (least : LeastWrittenAnnotation host decls goal) :
    IdentityAscriptionRoot host (entry.canonicalTerm least) (.name entry.endpoint.label) ↔
      IdentityAscriptionRoot host entry.term (.name entry.endpoint.label) :=
  ⟨erase_at_spelling least.selected.2 entry.annotation, erase_at_spelling entry.annotation least.selected.2⟩

/-- Changing the chosen beta script keeps the original certificate
and its checked annotation. -/
def rebaseBeta {next : CutSource scope decls} (scripts : ScriptEquivalent beta next)
    (entry : EndpointSpelling host beta goal) : EndpointSpelling host next goal :=
  ⟨entry.written, ⟨entry.endpoint.label, entry.endpoint.fromBeta, entry.endpoint.fork,
    entry.endpoint.scripts.trans scripts⟩, entry.annotation⟩

private theorem endpoint_at_spelling
    {old next : Expr .formation count scope.dimensionCount}
    (original : AnnotationAt host scope decls old goal) (offered : Forms host scope decls next ⟨goal, none⟩)
    {family : Expr .formation count (scope.dimensionCount + 1)}
    {lower upper child : CutSource scope decls} {line : CutSource scope.dimension decls.dimensionExtension}
    {position : Dimension scope.dimensionCount}
    (step : PrincipalRoot host (.pathApply (.pathAt family lower upper line) position) (.ascribeBuilt old child)) :
    PrincipalRoot host (.pathApply (.pathAt family lower upper line) position) (.ascribeBuilt next child) := by
  cases step with
  | endpoint familyAt lowerAt upperAt bodyAt boundary _ side endpoint found =>
    have same := congrArg Lexical.TypeReading.expected (Option.some.inj (found.accepts.symm.trans original.accepts.accepts))
    cases same
    exact .endpoint familyAt lowerAt upperAt bodyAt boundary position side endpoint offered

/-- When an alternate spelling is itself an eligible endpoint
formation, retain the full checked fork at the new spelling. -/
def retypeEndpoint (entry : EndpointSpelling host beta goal) {next : Expr .formation count scope.dimensionCount}
    (offered : Forms host scope decls next ⟨goal, none⟩) : EndpointSpelling host beta goal :=
  let old := entry.endpoint.fork
  ⟨next, ⟨entry.endpoint.label, entry.endpoint.fromBeta,
    ⟨old.family, old.lower, old.upper, old.line, old.position, old.betaStep,
      endpoint_at_spelling entry.annotation offered old.endpointStep, old.betaShape, ⟨_, _, rfl⟩⟩,
    entry.endpoint.scripts⟩, ⟨none, offered⟩⟩

end EndpointSpelling

/-- This rule bridges the normalized spellings; the stored checked
forks are still at their original annotations. In particular the
least spelling need not be admissible as a new Path endpoint root. -/
inductive CanonicalEndpointMerge (host : Host) : {c : Presheaf.{0}} → {n : Nat} →
    {s : Telescope c n} → {ds : VariableDeclarations s} → CutSource s ds → CutSource s ds → Prop
  | ascribed {c n} {s : Telescope c n} {ds : VariableDeclarations s}
      {beta : CutSource s ds} {goal : ExpectedType c}
      (first next : EndpointSpelling host beta goal) (least : LeastWrittenAnnotation host ds goal)
      (smaller : next.endpoint.label < first.endpoint.label) :
      CanonicalEndpointMerge host (first.canonicalTerm least) (next.canonicalTerm least)
  | bare {c n} {s : Telescope c n} {ds : VariableDeclarations s}
      {beta : CutSource s ds} {goal : ExpectedType c}
      (first next : EndpointSpelling host beta goal) (least : LeastWrittenAnnotation host ds goal)
      (erase : IdentityAscriptionRoot host next.term (.name next.endpoint.label)) :
      CanonicalEndpointMerge host (first.canonicalTerm least) (.name next.endpoint.label)

def canonicalEndpointMergeRules (host : Host) : RootRelation := ⟨CanonicalEndpointMerge host⟩

def primitiveLabelSum : {c : Presheaf.{0}} → {n : Nat} → {s : Telescope c n} →
    {ds : VariableDeclarations s} → CutSource s ds → Nat
  | _, _, _, _, .name label => label
  | _, _, _, _, .ascribe _ _ | _, _, _, _, .ascribeCode _ _ | _, _, _, _, .variable _ => 0
  | _, _, _, _, .ascribeBuilt _ child | _, _, _, _, .ascribeBuiltCode _ child
  | _, _, _, _, .first child | _, _, _, _, .second child | _, _, _, _, .pathApply child _
  | _, _, _, _, .unglue child | _, _, _, _, .cut _ child | _, _, _, _, .lambda _ child
  | _, _, _, _, .pathAbstract child => primitiveLabelSum child
  | _, _, _, _, .apply left right | _, _, _, _, .pair _ _ left right | _, _, _, _, .glue _ left right =>
    primitiveLabelSum left + primitiveLabelSum right
  | _, _, _, _, .pathAt _ lower upper body => primitiveLabelSum lower + primitiveLabelSum upper + primitiveLabelSum body
  | _, _, _, _, .compose _ cap _ walls => primitiveLabelSum cap + wallWeight (fun i => primitiveLabelSum (walls i))

private theorem mergeRank_cases {first next : CutSource scope decls}
    (step : ContextStep (canonicalEndpointMergeRules host) first next) :
    next.reductionWeight < first.reductionWeight ∨
      (next.reductionWeight = first.reductionWeight ∧ primitiveLabelSum next < primitiveLabelSum first) := by
  induction step with
  | root root =>
    cases root with
    | ascribed first next least strict => exact .inr ⟨rfl, strict⟩
    | bare first next least erase => exact .inl (by decide : 1 < 2)
  | @composeWall _ _ _ _ _ _ _ _ before after index _ others ih =>
    rcases ih with strict | ⟨same, strict⟩
    · have total := wallWeight_lt_at index strict (fun i different => congrArg reductionWeight (others i different))
      left
      simp only [reductionWeight]
      omega
    · have weights : (fun i => (after i).reductionWeight) = fun i => (before i).reductionWeight := by
        funext i
        by_cases selected : i = index
        · subst i
          exact same
        · exact congrArg reductionWeight (others i selected).symm
      have total := wallWeight_lt_at index strict (fun i different => congrArg primitiveLabelSum (others i different))
      right
      simp only [reductionWeight, primitiveLabelSum, weights, true_and]
      omega
  | _ =>
    rename_i ih
    rcases ih with strict | ⟨same, strict⟩
    · left
      simp only [reductionWeight]
      omega
    · right
      constructor <;> simp only [reductionWeight, primitiveLabelSum] <;> omega

def canonicalEndpointMergeRank (term : CutSource scope decls) : Nat × Nat :=
  (term.reductionWeight, primitiveLabelSum term)

theorem canonicalEndpointMerge_rank_lt {first next : CutSource scope decls}
    (step : ContextStep (canonicalEndpointMergeRules host) first next) :
    Prod.Lex Nat.lt Nat.lt (canonicalEndpointMergeRank next) (canonicalEndpointMergeRank first) := by
  rcases mergeRank_cases step with lower | ⟨weight, lower⟩
  · exact .left _ _ lower
  · change Prod.Lex Nat.lt Nat.lt (next.reductionWeight, primitiveLabelSum next) (first.reductionWeight, primitiveLabelSum first)
    rw [weight]
    exact .right _ lower

private theorem mergeRank_scripts {first next : CutSource scope decls} (scripts : ScriptEquivalent first next) :
    primitiveLabelSum first = primitiveLabelSum next := by
  induction scripts with
  | symm _ ih => exact ih.symm
  | trans _ _ one two => exact one.trans two
  | compose _ _ _ _ cap walls => simp only [primitiveLabelSum, cap, funext walls]
  | _ => simp_all only [primitiveLabelSum] <;> rfl

private def mergeClassRank : ScriptClass scope decls → Nat × Nat :=
  Quotient.lift canonicalEndpointMergeRank (fun _ _ scripts => Prod.ext scripts.weight_eq (mergeRank_scripts scripts))

theorem canonicalEndpointMerge_quotient_terminates (host : Host) :
    WellFounded (fun next first : ScriptClass scope decls => QuotientScriptStep (canonicalEndpointMergeRules host) first next) := by
  refine Subrelation.wf ?_ (InvImage.wf mergeClassRank (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf)
  rintro _ _ ⟨_, _, step, rfl, rfl⟩
  exact canonicalEndpointMerge_rank_lt step

namespace PrincipalSelectionProfile

variable (profile : PrincipalSelectionProfile host)

def withCanonicalEndpointMerges : RootRelation :=
  ⟨fun first next => profile.withOuterEndpointRepairs.moves first next ∨ CanonicalEndpointMerge host first next⟩

private theorem retains_alias_path {first next : CutSource scope decls}
    (path : ContextSteps (canonicalTypeAliasRules host) first next) :
    ContextSteps profile.withOuterEndpointRepairs first next :=
  path.lift id (fun move => .single (move.weakenRoots (nextRule := profile.withOuterEndpointRepairs)
    (fun alias => .inl (.inr alias))))

private theorem inserted_alias_path {first next : CutSource scope decls}
    (path : ContextSteps (canonicalTypeAliasRules host) first next) :
    ContextSteps profile.withCanonicalEndpointMerges first next :=
  (profile.retains_alias_path path).lift id (fun move => .single
    (move.weakenRoots (nextRule := profile.withCanonicalEndpointMerges) Or.inl))

private theorem alias_conversion {first next : CutSource scope decls}
    (path : ContextSteps (canonicalTypeAliasRules host) first next) :
    SourceConversion profile.withOuterEndpointRepairs first next :=
  (profile.retains_alias_path path).lift id (fun step => .single (.inl step))

private theorem originalEndpointConversion {beta : CutSource scope decls} {goal : ExpectedType context}
    (first next : EndpointSpelling host beta goal) : SourceConversion profile.withOuterEndpointRepairs first.term next.term :=
  .more (.inr (.root (.inr first.endpoint.original_repair))) (.single (.inl (.root (.inr next.endpoint.original_repair))))

/-- Expand the new edge to the original literal repair zigzag and
actual checked type-name changes. -/
theorem expandCanonicalEndpointMerge {first next : CutSource scope decls} (move : CanonicalEndpointMerge host first next) :
    SourceConversion profile.withOuterEndpointRepairs first next := by
  cases move with
  | ascribed left right least _ =>
    exact (profile.alias_conversion (left.alias_to_least least)).reverse.trans
      ((profile.originalEndpointConversion left right).trans (profile.alias_conversion (right.alias_to_least least)))
  | bare left right least erase =>
    have finish : SourceConversion profile.withOuterEndpointRepairs right.term (.name right.endpoint.label) :=
      .single (.inl (.root (.inl (.inl (.inl (profile.selectedAscription_moves_iff.mpr (.inr (.inl (.inl erase)))))))))
    exact (profile.alias_conversion (left.alias_to_least least)).reverse.trans
      ((profile.originalEndpointConversion left right).trans finish)

theorem canonicalEndpointMerges_conversion_iff (first next : CutSource scope decls) :
    SourceConversion profile.withCanonicalEndpointMerges first next ↔ SourceConversion profile.withOuterEndpointRepairs first next := by
  constructor
  · apply SourceConversion.convert_via_roots
    intro _ _ _ _ _ _ step
    rcases step with old | merged
    · exact .single (.inl (.root old))
    · exact profile.expandCanonicalEndpointMerge merged
  · exact SourceConversion.convert_via_roots (rule := profile.withOuterEndpointRepairs)
      (targetRule := profile.withCanonicalEndpointMerges) (fun old => .single (.inl (.root (.inl old))))

theorem canonicalEndpointMerges_scriptConversion_iff (first next : ScriptClass scope decls) :
    ScriptClassConversion profile.withCanonicalEndpointMerges first next ↔ ScriptClassConversion profile.withOuterEndpointRepairs first next := by
  apply scriptClassConversion_iff_of_root_expansions (old := profile.withOuterEndpointRepairs)
    (extended := profile.withCanonicalEndpointMerges)
  · intro _ _ _ _ _ _ move
    exact .inl move
  · intro _ _ _ _ _ _ move
    rcases move with earlier | merged
    · exact .single (.inl (.root (.inl earlier)))
    · exact SourceConversion.convert_via_roots (rule := profile.withOuterEndpointRepairs)
        (targetRule := withScriptChanges profile.withOuterEndpointRepairs)
        (fun old => .single (.inl (.root (.inl old)))) (profile.expandCanonicalEndpointMerge merged)

end PrincipalSelectionProfile

inductive EndpointSpellingChoice (host : Host) (beta : CutSource scope decls) (goal : ExpectedType context) where
  | ascribed (entry : EndpointSpelling host beta goal)
  | bare (entry : EndpointSpelling host beta goal)
      (erase : IdentityAscriptionRoot host entry.term (.name entry.endpoint.label))

namespace EndpointSpellingChoice

variable {beta : CutSource scope decls} {goal : ExpectedType context}

def term (least : LeastWrittenAnnotation host decls goal) : EndpointSpellingChoice host beta goal → CutSource scope decls
  | .ascribed entry => entry.canonicalTerm least
  | .bare entry _ => .name entry.endpoint.label

private def label : EndpointSpellingChoice host beta goal → Nat
  | .ascribed entry | .bare entry _ => entry.endpoint.label

private def originalCertificate {written : Expr .formation count scope.dimensionCount} :
    NamedEndpointRepresentative host beta written → NamedEndpointCertificate host beta written
  | .ascribed entry | .bare entry _ => entry

private theorem candidate_original {written : Expr .formation count scope.dimensionCount}
    (profile : PrincipalSelectionProfile host) (input : NamedEndpointCertificate host beta written) :
    originalCertificate (NamedEndpointRepresentative.candidate profile input) = input := by
  unfold NamedEndpointRepresentative.candidate
  split <;> rfl

/-- Reuse the actual identity decision at the original annotation.
Erasure remains valid after changing its exact type spelling. -/
def candidate (profile : PrincipalSelectionProfile host) (entry : EndpointSpelling host beta goal) :
    EndpointSpellingChoice host beta goal :=
  match found : NamedEndpointRepresentative.candidate profile entry.endpoint with
  | .ascribed _ => .ascribed entry
  | .bare original erased =>
    .bare entry (by
      have same := candidate_original profile entry.endpoint
      rw [found] at same
      change original = entry.endpoint at same
      exact (congrArg (fun certificate => IdentityAscriptionRoot host certificate.ascribed (.name certificate.label))
        same).mp erased)

theorem candidate_ifErased (profile : PrincipalSelectionProfile host) (entry : EndpointSpelling host beta goal)
    (erase : IdentityAscriptionRoot host entry.term (.name entry.endpoint.label)) :
    candidate profile entry = .bare entry erase := by
  unfold candidate
  split
  · rename_i original found
    rw [NamedEndpointRepresentative.candidate_ifErased profile entry.endpoint erase] at found
    cases found
  · rfl

private theorem candidate_ifAscribed (profile : PrincipalSelectionProfile host) (entry : EndpointSpelling host beta goal)
    (choice : NamedEndpointRepresentative.candidate profile entry.endpoint = .ascribed entry.endpoint) :
    candidate profile entry = .ascribed entry := by
  unfold candidate
  split
  · rfl
  · rename_i original erase found
    have incompatible := choice.symm.trans found
    cases incompatible

private def candidates (profile : PrincipalSelectionProfile host) (seed : EndpointSpelling host beta goal)
    (others : List (EndpointSpelling host beta goal)) : List (EndpointSpellingChoice host beta goal) :=
  (seed :: others).map (candidate profile)

private def ceiling (entries : List (EndpointSpellingChoice host beta goal)) : Nat :=
  (entries.map label).sum + 1

private theorem label_below_ceiling {entries : List (EndpointSpellingChoice host beta goal)}
    {choice : EndpointSpellingChoice host beta goal} (listed : choice ∈ entries) : choice.label < ceiling entries := by
  induction entries with
  | nil => cases listed
  | cons head tail ih =>
    rcases List.mem_cons.mp listed with rfl | inside
    · simp only [ceiling, List.map_cons, List.sum_cons]
      omega
    · have before := ih inside
      simp only [ceiling, List.map_cons, List.sum_cons] at *
      omega

private def score (bound : Nat) : EndpointSpellingChoice host beta goal → Nat
  | .ascribed entry => bound + entry.endpoint.label
  | .bare entry _ => entry.endpoint.label

/-- Choose the lowest label among genuinely erasable entries, if
there are any. Otherwise choose the lowest label with the common
least annotation. The list of actual certificates bounds the search. -/
def select (profile : PrincipalSelectionProfile host) (seed : EndpointSpelling host beta goal)
    (others : List (EndpointSpelling host beta goal)) : EndpointSpellingChoice host beta goal :=
  let entries := candidates profile seed others
  entries.minOn (score (ceiling entries)) (by simp [entries, candidates])

private theorem select_score (profile : PrincipalSelectionProfile host) (seed : EndpointSpelling host beta goal)
    (others : List (EndpointSpelling host beta goal)) {entry : EndpointSpelling host beta goal}
    (listed : entry ∈ seed :: others) :
    score (ceiling (candidates profile seed others)) (select profile seed others) ≤
      score (ceiling (candidates profile seed others)) (candidate profile entry) := by
  have appears : candidate profile entry ∈ candidates profile seed others := List.mem_map.mpr ⟨entry, listed, rfl⟩
  exact List.apply_minOn_le_of_mem appears

def selectTerm (profile : PrincipalSelectionProfile host) (seed : EndpointSpelling host beta goal)
    (others : List (EndpointSpelling host beta goal)) (test : FormationGoalTest host decls goal) : CutSource scope decls :=
  (select profile seed others).term (leastWrittenAnnotation ⟨seed.written, seed.annotation⟩ test)

/-- Start with each original spelling, replay its checked least
alias, and then move to the selected representative. -/
theorem select_directed (profile : PrincipalSelectionProfile host) (seed : EndpointSpelling host beta goal)
    (others : List (EndpointSpelling host beta goal)) (test : FormationGoalTest host decls goal) {entry : EndpointSpelling host beta goal}
    (listed : entry ∈ seed :: others) :
    ContextSteps profile.withCanonicalEndpointMerges entry.term (selectTerm profile seed others test) := by
  let least := leastWrittenAnnotation ⟨seed.written, seed.annotation⟩ test
  have alias := profile.inserted_alias_path (entry.alias_to_least least)
  have lower := select_score profile seed others listed
  have below := label_below_ceiling (entries := candidates profile seed others)
    (choice := candidate profile entry) (List.mem_map.mpr ⟨entry, listed, rfl⟩)
  change ContextSteps profile.withCanonicalEndpointMerges entry.term ((select profile seed others).term least)
  generalize winner : select profile seed others = picked at lower ⊢
  cases picked with
  | bare target erase => exact alias.trans (.single (.root (.inr (.bare entry target least erase))))
  | ascribed target =>
    have smaller : target.endpoint.label ≤ entry.endpoint.label := by
      unfold candidate at lower below
      split at lower <;> simp only [score] at lower
      · exact Nat.le_of_add_le_add_left lower
      · simp only [label] at below
        omega
    rcases Nat.lt_or_eq_of_le smaller with strict | equal
    · exact alias.trans (.single (.root (.inr (.ascribed entry target least strict))))
    · have same := congrArg (fun label => CutSource.ascribeBuilt (decls := decls) least.selected.1 (.name label)) equal
      change target.canonicalTerm least = entry.canonicalTerm least at same
      change ContextSteps profile.withCanonicalEndpointMerges entry.term (target.canonicalTerm least)
      rwa [same]

theorem select_joins_list (profile : PrincipalSelectionProfile host) (seed : EndpointSpelling host beta goal)
    (others : List (EndpointSpelling host beta goal)) (test : FormationGoalTest host decls goal)
    {left right : EndpointSpelling host beta goal} (first : left ∈ seed :: others) (next : right ∈ seed :: others) :
    ReductionJoin (ContextStep profile.withCanonicalEndpointMerges) left.term right.term :=
  ⟨_, select_directed profile seed others test first, select_directed profile seed others test next⟩

private theorem identity_equality {first next : CutSource scope decls} (erase : IdentityAscriptionRoot host first next) :
    ContextualEquality host first next := by
  obtain ⟨computation⟩ := erase.exact
  exact .principal computation

/-- Even when ordinary identity erasure wins before renaming,
the bare name still reaches the selected bare representative.
The checked name step is justified by the original endpoint
certificates and their actual erasures. -/
theorem select_after_original_erasure (profile : PrincipalSelectionProfile host) (seed : EndpointSpelling host beta goal)
    (others : List (EndpointSpelling host beta goal)) (test : FormationGoalTest host decls goal)
    {entry : EndpointSpelling host beta goal} (listed : entry ∈ seed :: others)
    (erase : IdentityAscriptionRoot host entry.term (.name entry.endpoint.label)) :
    ContextSteps profile.withCanonicalEndpointMerges (.name entry.endpoint.label) (selectTerm profile seed others test) := by
  let least := leastWrittenAnnotation ⟨seed.written, seed.annotation⟩ test
  have lower := select_score profile seed others listed
  have below := label_below_ceiling (entries := candidates profile seed others)
    (choice := candidate profile entry) (List.mem_map.mpr ⟨entry, listed, rfl⟩)
  rw [candidate_ifErased profile entry erase] at lower below
  change ContextSteps profile.withCanonicalEndpointMerges (.name entry.endpoint.label) ((select profile seed others).term least)
  generalize selected : select profile seed others = picked at lower ⊢
  cases picked with
  | ascribed target =>
    simp only [score, label] at below lower
    omega
  | bare target finalErase =>
    have labels : target.endpoint.label ≤ entry.endpoint.label := lower
    rcases Nat.lt_or_eq_of_le labels with smaller | equal
    · have old := (profile.originalEndpointConversion entry target).toEquality profile.outerEndpointRepairs_sound
      have identity := (identity_equality erase).symm.trans (old.trans (identity_equality finalErase))
      obtain ⟨initial⟩ := erase.exact
      obtain ⟨_, accepted, same⟩ := identity.transport initial.targetAt
      exact .single (.root (.inl (.inl (.inl (.inr (.alias smaller initial.targetAt accepted same))))))
    · simp only [term, equal]
      exact .refl _

theorem select_after_canonical_erasure (profile : PrincipalSelectionProfile host) (seed : EndpointSpelling host beta goal)
    (others : List (EndpointSpelling host beta goal)) (test : FormationGoalTest host decls goal)
    {entry : EndpointSpelling host beta goal} (listed : entry ∈ seed :: others)
    (erase : IdentityAscriptionRoot host (entry.canonicalTerm (leastWrittenAnnotation ⟨seed.written, seed.annotation⟩ test))
      (.name entry.endpoint.label)) :
    ContextSteps profile.withCanonicalEndpointMerges (.name entry.endpoint.label) (selectTerm profile seed others test) :=
  select_after_original_erasure profile seed others test listed ((entry.canonicalErasure_iff _).mp erase)

def rebaseBeta {next : CutSource scope decls} (scripts : ScriptEquivalent beta next) :
    EndpointSpellingChoice host beta goal → EndpointSpellingChoice host next goal
  | .ascribed entry => .ascribed (entry.rebaseBeta scripts)
  | .bare entry erase => .bare (entry.rebaseBeta scripts) erase

private theorem rebase_label {next : CutSource scope decls} (scripts : ScriptEquivalent beta next)
    (entry : EndpointSpellingChoice host beta goal) :
    (entry.rebaseBeta scripts).label = entry.label := by
  cases entry <;> rfl

private theorem rebase_score {next : CutSource scope decls} (scripts : ScriptEquivalent beta next)
    (entry : EndpointSpellingChoice host beta goal) (bound : Nat) :
    score bound (entry.rebaseBeta scripts) = score bound entry := by
  cases entry <;> rfl

private theorem ascribed_only (profile : PrincipalSelectionProfile host) (entry : EndpointSpelling host beta goal)
    {target : CutSource scope decls} (move : profile.selectedAscriptionRules.moves entry.term target) :
    IdentityAscriptionRoot host entry.term (.name entry.endpoint.label) := by
  change profile.selectedAscriptionRules.moves (.ascribeBuilt entry.written (.name entry.endpoint.label)) target at move
  rcases profile.selectedAscription_moves_iff.mp move with principal | admin
  · cases profile.selected_principal principal
  · rcases admin with (identity | code) | exposure
    · cases identity with
      | erase formed checked chosen => exact .erase formed checked chosen
    · cases code
    · cases exposure

private theorem candidate_rebase {next : CutSource scope decls} (scripts : ScriptEquivalent beta next)
    (profile : PrincipalSelectionProfile host) (entry : EndpointSpelling host beta goal) :
    candidate profile (entry.rebaseBeta scripts) = (candidate profile entry).rebaseBeta scripts := by
  cases selected : profile.selectedAscriptionSelector.next entry.endpoint.ascribed with
  | none =>
    have recoded : profile.selectedAscriptionSelector.next (entry.rebaseBeta scripts).endpoint.ascribed = none := selected
    have fromOld : NamedEndpointRepresentative.candidate profile entry.endpoint = .ascribed entry.endpoint := by
      unfold NamedEndpointRepresentative.candidate
      rw [selected]
    have fromNew : NamedEndpointRepresentative.candidate profile (entry.rebaseBeta scripts).endpoint =
        .ascribed (entry.rebaseBeta scripts).endpoint := by
      unfold NamedEndpointRepresentative.candidate
      rw [recoded]
    rw [candidate_ifAscribed profile entry fromOld, candidate_ifAscribed profile (entry.rebaseBeta scripts) fromNew]
    rfl
  | some found =>
    have erase := (ascribed_only profile entry found.property)
    exact (candidate_ifErased profile (entry.rebaseBeta scripts) erase).trans
      (congrArg (rebaseBeta scripts) (candidate_ifErased profile entry erase)).symm

private theorem foldMin_map {A : Type u} {B : Type v} (entries : List A) (map : A → B)
    (first : A → Nat) (next : B → Nat) (same : ∀ item, next (map item) = first item) (seed : A) :
    (entries.map map).foldl (minOn next) (map seed) = map (entries.foldl (minOn first) seed) := by
  induction entries generalizing seed with
  | nil => rfl
  | cons entry rest ih =>
    simp only [List.map_cons, List.foldl_cons]
    have one : minOn next (map seed) (map entry) = map (minOn first seed entry) := by
      simp only [minOn, same]
      split <;> rfl
    rw [one]
    exact ih _

private theorem minOn_map {A : Type u} {B : Type v} (entries : List A) (nonempty : entries ≠ []) (map : A → B)
    (first : A → Nat) (next : B → Nat) (same : ∀ item, next (map item) = first item) :
    (entries.map map).minOn next (by simpa using nonempty) = map (entries.minOn first nonempty) := by
  cases entries with
  | nil => contradiction
  | cons head tail => exact foldMin_map tail map first next same head

private theorem select_rebase {next : CutSource scope decls} (scripts : ScriptEquivalent beta next)
    (profile : PrincipalSelectionProfile host) (seed : EndpointSpelling host beta goal)
    (others : List (EndpointSpelling host beta goal)) :
    select profile (seed.rebaseBeta scripts) (others.map (EndpointSpelling.rebaseBeta scripts)) =
      (select profile seed others).rebaseBeta scripts := by
  let entries := candidates profile seed others
  have mapped : candidates profile (seed.rebaseBeta scripts) (others.map (EndpointSpelling.rebaseBeta scripts)) =
      entries.map (rebaseBeta scripts) := by
    simp [entries, candidates, List.map_map, Function.comp_def, candidate_rebase]
  have bounds : ceiling (entries.map (rebaseBeta scripts)) = ceiling entries := by
    simp [ceiling, List.map_map, Function.comp_def, rebase_label]
  let packedOld : {list : List (EndpointSpellingChoice host next goal) // list ≠ []} :=
    ⟨candidates profile (seed.rebaseBeta scripts) (others.map (EndpointSpelling.rebaseBeta scripts)), by simp [candidates]⟩
  let packedMapped : {list : List (EndpointSpellingChoice host next goal) // list ≠ []} :=
    ⟨entries.map (rebaseBeta scripts), by simp [entries, candidates]⟩
  have agreement : packedOld = packedMapped := Subtype.ext mapped
  calc
    select profile (seed.rebaseBeta scripts) (others.map (EndpointSpelling.rebaseBeta scripts)) =
        (entries.map (rebaseBeta scripts)).minOn (score (ceiling (entries.map (rebaseBeta scripts))))
          (by simp [entries, candidates]) :=
      congrArg (fun table : {list : List (EndpointSpellingChoice host next goal) // list ≠ []} =>
        table.val.minOn (score (ceiling table.val)) table.property) agreement
    _ = (select profile seed others).rebaseBeta scripts := by
      rw [bounds]
      exact minOn_map entries (by simp [entries, candidates]) (rebaseBeta scripts)
        (score (ceiling entries)) (score (ceiling entries)) (fun item => rebase_score scripts item _)

/-- Evaluating the selector before or after changing the common
beta script produces the identical written target. -/
theorem selectTerm_rebaseBeta {next : CutSource scope decls} (scripts : ScriptEquivalent beta next)
    (profile : PrincipalSelectionProfile host) (seed : EndpointSpelling host beta goal)
    (others : List (EndpointSpelling host beta goal)) (test : FormationGoalTest host decls goal) :
    selectTerm profile (seed.rebaseBeta scripts) (others.map (EndpointSpelling.rebaseBeta scripts)) test =
      selectTerm profile seed others test := by
  unfold selectTerm
  rw [select_rebase scripts]
  cases select profile seed others <;> rfl

end EndpointSpellingChoice

private noncomputable def exampleProfile (host : Host) : PrincipalSelectionProfile host := by
  classical
  exact ⟨⟨⟨fun _ _ => inferInstance, fun _ _ _ => inferInstance⟩, fun _ => none, fun _ _ _ _ => []⟩, fun _ => []⟩

private theorem nameFormation_has_no_path {code : Nat} {result : Lexical.TypeReading context}
    (offered : Forms host scope decls (.name (kind := .formation) code) result) : result.canonicalPath = none := by
  cases offered
  rfl

private theorem name_two_same_formation {beta : CutSource scope decls} {goal : ExpectedType context}
    (entry : EndpointSpelling host beta goal)
    (same : infer host scope decls (.name (kind := .formation) 2) = infer host scope decls entry.written)
    (noPath : entry.annotation.metadata = none) :
    Forms host scope decls (.name (kind := .formation) 2) ⟨goal, none⟩ := by
  apply (infer_iff _ _ _ (.name (kind := .formation) 2) _).mp
  rw [same]
  exact (congrArg (fun metadata => (some (⟨goal, metadata⟩ : Lexical.TypeReading context))) noPath) ▸ entry.annotation.accepts.accepts

/-- Replay the actual second old endpoint with a different checked
written type, then run the finite cross-spelling selector. -/
theorem actual_sharedBeta_distinct_spellings_join :
    ∃ (host : Host) (profile : PrincipalSelectionProfile host)
      (ds : VariableDeclarations (Telescope.empty PresheafNat.terminal))
      (beta : CutSource (Telescope.empty PresheafNat.terminal) ds)
      (goal : ExpectedType PresheafNat.terminal)
      (first next : EndpointSpelling host beta goal),
      first.written ≠ next.written ∧ first.endpoint.label = 7 ∧ next.endpoint.label = 8 ∧
      ReductionJoin (ContextStep profile.withCanonicalEndpointMerges) first.term next.term := by
  obtain ⟨left, right, _, _⟩ := EndpointRepairSharedBetaExample.actual_shared_beta_nonconfluence (exampleProfile _)
  obtain ⟨oldFirst, firstName⟩ := namedEndpointCertificate_fromQuotient (exampleProfile _) _ left
  obtain ⟨oldNext, nextName⟩ := namedEndpointCertificate_fromQuotient (exampleProfile _) _ right
  obtain ⟨checked⟩ := oldFirst.fork.exact
  have accepted := oldFirst.scripts.recheck checked.sourceAt
  obtain ⟨firstType⟩ := EndpointSpelling.annotation_from_checkedBeta oldFirst accepted
  obtain ⟨nextType⟩ := EndpointSpelling.annotation_from_checkedBeta oldNext accepted
  let first : EndpointSpelling _ _ (inferredExpected checked.before.inferredMember) := ⟨_, oldFirst, firstType⟩
  let oldSpelling : EndpointSpelling _ _ (inferredExpected checked.before.inferredMember) := ⟨_, oldNext, nextType⟩
  have otherSpelling := name_two_same_formation oldSpelling (by
    have oldCode : oldSpelling.written = .name 1 := rfl
    rw [oldCode]
    simp only [infer]
    apply congrArg (Option.map (fun expected => (⟨expected, none⟩ : Lexical.TypeReading _)))
    conv => lhs; whnf
    conv => rhs; whnf)
    (nameFormation_has_no_path nextType.accepts)
  let next := oldSpelling.retypeEndpoint otherSpelling
  refine ⟨_, exampleProfile _, _, _, _, first, next, ?_, firstName, nextName, ?_⟩
  · intro same
    change (Expr.name (kind := .formation) 1 : Expr .formation 0 0) = .name 2 at same
    cases same
  · classical
    exact EndpointSpellingChoice.select_joins_list (exampleProfile _) first [next]
      (fun _ _ _ => inferInstance) (by simp) (by simp)

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
