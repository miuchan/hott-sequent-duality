import CubicalLexicalDirectAnnotatedEquality
import CubicalLexicalDirectCanonicalEmptyConversion

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open SimpleFunctions (ReductionPath)

variable {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}
variable {host : Host}

def observeScriptClass (host : Host) (value : ScriptClass scope decls) : Option (InferredMember context) :=
  (compileScriptClass host value).bind (ParameterSurface.infer host.lexical.conversions)

@[simp] theorem observeScriptClass_written (host : Host) (written : CutSource scope decls) :
    observeScriptClass host (scriptClass written) = observe host written :=
  observe_compiled host written host.lexical.conversions

private theorem observe_representatives {first next : CutSource scope decls}
    (same : observeScriptClass host (Quotient.mk (scriptSetoid scope decls) first) =
      observeScriptClass host (Quotient.mk (scriptSetoid scope decls) next)) :
    observe host first = observe host next := by
  change observeScriptClass host (scriptClass first) = observeScriptClass host (scriptClass next) at same
  simpa only [observeScriptClass_written] using same

theorem canonicalStep_observe_eq {first next : ScriptClass scope decls}
    (step : canonicalMultipleCheckedEmpty host first next) :
    observeScriptClass host first = observeScriptClass host next :=
  step.reading_eq (checkedWithNameAliasRules_sound host) host.lexical.conversions

theorem canonicalPath_observe_eq {first next : ScriptClass scope decls}
    (path : ReductionPath (canonicalMultipleCheckedEmpty host) first next) :
    observeScriptClass host first = observeScriptClass host next := by
  induction path with
  | refl => rfl
  | more step _ tail => exact (canonicalStep_observe_eq step).trans tail

theorem canonicalConversion_observe_eq {first next : ScriptClass scope decls}
    (path : CanonicalWrittenEmptyConversion host first next) :
    observeScriptClass host first = observeScriptClass host next := by
  induction path with
  | refl => rfl
  | more step _ tail =>
    exact (step.elim canonicalStep_observe_eq (fun back => (canonicalStep_observe_eq back).symm)).trans tail

private theorem checkedContextual_of_observe {first next : CutSource scope decls}
    {reading : SurfaceReading scope} (firstAt : Derives host first reading)
    (same : observe host first = observe host next) :
    ContextualEquality host first next := by
  rw [← observe_exact, ← observe_exact, firstAt.accepts] at same
  obtain ⟨result, accepted, reads⟩ := Option.map_eq_some_iff.mp same.symm
  exact (ContextualEquality.iff_inferredMember_eq firstAt (eliminate_reflects host next result accepted)).mpr reads.symm

private theorem ascribedContextual_of_observe {written : Expr .formation count scope.dimensionCount}
    {first next : CutSource scope decls} {reading : SurfaceReading scope}
    (firstAt : Derives host (.ascribeBuilt written first) reading) (same : observe host first = observe host next) :
    ContextualEquality host (.ascribeBuilt written first) (.ascribeBuilt written next) := by
  cases firstAt with
  | ascribeBuilt annotation operand selected =>
    exact .ascribeBuilt written (checkedContextual_of_observe operand same)

private theorem ascribed_checked_of_observe {written : Expr .formation count scope.dimensionCount}
    {first next : CutSource scope decls} (same : observe host first = observe host next) :
    (∃ reading, Derives host (.ascribeBuilt written first) reading) →
    (∃ result, Derives host (.ascribeBuilt written next) result) := by
  rintro ⟨reading, checked⟩
  obtain ⟨result, transported, _⟩ := (ascribedContextual_of_observe checked same).transport checked
  exact ⟨result, transported⟩

private theorem checkAnnotatedEquality_isSome_iff {written : Expr .formation count scope.dimensionCount}
    {first next : CutSource scope decls} (generators : FiniteGenerators context)
    (tests : ∀ checked : PreparedEquality host written first next,
      ∀ site ∈ generators.sites, DecidableEq (checked.formed.expected.type.family.total.At site.1)) :
    (checkAnnotatedEquality host written first next generators tests).isSome = true ↔
      (∃ left, Derives host (.ascribeBuilt written first) left) ∧
      (∃ right, Derives host (.ascribeBuilt written next) right) := by
  unfold checkAnnotatedEquality
  rw [Option.isSome_map]
  exact prepareEquality_isSome_iff

/-- Literal typechecking, affirmative equality, and checked rejection
are all invariant under replacement by the same actual observations.
The concrete fibre decision procedures need not be the same. -/
theorem checkAnnotatedEquality_congr_of_observe {written : Expr .formation count scope.dimensionCount}
    {first next movedFirst movedNext : CutSource scope decls}
    (left : observe host first = observe host movedFirst) (right : observe host next = observe host movedNext)
    (generators : FiniteGenerators context)
    (tests : ∀ checked : PreparedEquality host written first next,
      ∀ site ∈ generators.sites, DecidableEq (checked.formed.expected.type.family.total.At site.1))
    (movedTests : ∀ checked : PreparedEquality host written movedFirst movedNext,
      ∀ site ∈ generators.sites, DecidableEq (checked.formed.expected.type.family.total.At site.1)) :
    checkAnnotatedEquality host written first next generators tests =
      checkAnnotatedEquality host written movedFirst movedNext generators movedTests := by
  have equality_iff {l r : SurfaceReading scope} (atL : Derives host (.ascribeBuilt written first) l)
      (atR : Derives host (.ascribeBuilt written next) r) :
      ContextualEquality host (.ascribeBuilt written first) (.ascribeBuilt written next) ↔
        ContextualEquality host (.ascribeBuilt written movedFirst) (.ascribeBuilt written movedNext) := by
    have firstEq := ascribedContextual_of_observe atL left
    have nextEq := ascribedContextual_of_observe atR right
    exact ⟨fun same => firstEq.symm.trans (same.trans nextEq), fun same => firstEq.trans (same.trans nextEq.symm)⟩
  cases verdict : checkAnnotatedEquality host written first next generators tests with
  | none =>
    cases moved : checkAnnotatedEquality host written movedFirst movedNext generators movedTests with
    | none => rfl
    | some verdict' =>
      have present := (checkAnnotatedEquality_isSome_iff generators movedTests).mp (by rw [moved]; rfl)
      have old := (checkAnnotatedEquality_isSome_iff generators tests).mpr
        ⟨ascribed_checked_of_observe left.symm present.1, ascribed_checked_of_observe right.symm present.2⟩
      rw [verdict] at old
      cases old
  | some answer =>
    cases answer
    · obtain ⟨⟨_, atL⟩, ⟨_, atR⟩, unequal⟩ := (checkAnnotatedEquality_rejects_iff generators tests).mp verdict
      exact ((checkAnnotatedEquality_rejects_iff generators movedTests).mpr
        ⟨ascribed_checked_of_observe left ⟨_, atL⟩, ascribed_checked_of_observe right ⟨_, atR⟩,
          fun same => unequal ((equality_iff atL atR).mpr same)⟩).symm
    · obtain ⟨⟨_, atL⟩, ⟨_, atR⟩, matched⟩ := (checkAnnotatedEquality_exact generators tests).mp verdict
      exact ((checkAnnotatedEquality_exact generators movedTests).mpr
        ⟨ascribed_checked_of_observe left ⟨_, atL⟩, ascribed_checked_of_observe right ⟨_, atR⟩,
          (equality_iff atL atR).mp matched⟩).symm

/-- Admissible implementations of the fibre comparisons at the
chosen annotation, for each actual pair of representatives. -/
abbrev AnnotatedEqualityTests (host : Host) (written : Expr .formation count scope.dimensionCount)
    (generators : FiniteGenerators context) : Type 1 :=
  ∀ (first next : CutSource scope decls) (ready : PreparedEquality host written first next),
    ∀ site ∈ generators.sites, DecidableEq (ready.formed.expected.type.family.total.At site.1)

def checkAnnotatedEqualityOnScripts (host : Host) (written : Expr .formation count scope.dimensionCount)
    (generators : FiniteGenerators context) (tests : AnnotatedEqualityTests (decls := decls) host written generators)
    (first next : ScriptClass scope decls) : Option Bool :=
  Quotient.liftOn first (fun left =>
    Quotient.liftOn next (fun right => checkAnnotatedEquality host written left right generators (tests left right))
      (fun right changed same => checkAnnotatedEquality_congr_of_observe rfl
        (observe_representatives (congrArg (observeScriptClass host) (Quotient.sound same)))
        generators (tests left right) (tests left changed)))
    (fun left changed same => by
      induction next using Quotient.inductionOn with
      | _ right =>
        exact checkAnnotatedEquality_congr_of_observe
          (observe_representatives (congrArg (observeScriptClass host) (Quotient.sound same)))
          rfl generators (tests left right) (tests changed right))

/-- The checker gives the same answer after any two independent
canonical conversions, including all compatible base reductions and
empty quotations admitted by the combined calculus. -/
theorem checkAnnotatedEqualityOnScripts_congr {written : Expr .formation count scope.dimensionCount}
    (generators : FiniteGenerators context) (tests : AnnotatedEqualityTests (decls := decls) host written generators)
    {first next movedFirst movedNext : ScriptClass scope decls}
    (left : CanonicalWrittenEmptyConversion host first movedFirst)
    (right : CanonicalWrittenEmptyConversion host next movedNext) :
    checkAnnotatedEqualityOnScripts host written generators tests first next =
      checkAnnotatedEqualityOnScripts host written generators tests movedFirst movedNext := by
  have firstEq := canonicalConversion_observe_eq left
  have nextEq := canonicalConversion_observe_eq right
  obtain ⟨first, rfl⟩ := Quotient.exists_rep first
  obtain ⟨next, rfl⟩ := Quotient.exists_rep next
  obtain ⟨movedFirst, rfl⟩ := Quotient.exists_rep movedFirst
  obtain ⟨movedNext, rfl⟩ := Quotient.exists_rep movedNext
  exact checkAnnotatedEquality_congr_of_observe (observe_representatives firstEq) (observe_representatives nextEq)
    generators (tests first next) (tests movedFirst movedNext)

structure CanonicalNormalResult (host : Host) (source finished : CutSource scope decls) : Prop where
  path : ReductionPath (canonicalMultipleCheckedEmpty host) (scriptClass source) (scriptClass finished)
  terminal : ∀ next, ¬ canonicalMultipleCheckedEmpty host (scriptClass finished) next

theorem canonicalNormalResult_exists (host : Host) (source : CutSource scope decls) :
    ∃ finished, CanonicalNormalResult host source finished := by
  classical
  have reaches (initial : ScriptClass scope decls) :
      ∃ final, ReductionPath (canonicalMultipleCheckedEmpty host) initial final ∧
        ∀ next, ¬ canonicalMultipleCheckedEmpty host final next := by
    apply (canonicalMultipleCheckedEmpty_stronglyNormalizing host).induction initial
    intro current smaller
    by_cases available : ∃ next, canonicalMultipleCheckedEmpty host current next
    · obtain ⟨next, step⟩ := available
      obtain ⟨finished, tail, stays⟩ := smaller next step
      exact ⟨finished, .more step tail, stays⟩
    · exact ⟨current, .refl _, fun next step => available ⟨next, step⟩⟩
  obtain ⟨final, path, stays⟩ := reaches (scriptClass source)
  obtain ⟨written, rfl⟩ := Quotient.exists_rep final
  exact ⟨written, path, stays⟩

theorem CanonicalNormalResult.sameObservation {source finished : CutSource scope decls}
    (normal : CanonicalNormalResult host source finished) :
    observe host source = observe host finished :=
  observe_representatives (canonicalPath_observe_eq normal.path)

theorem CanonicalNormalResult.rechecks {source finished : CutSource scope decls} {reading : SurfaceReading scope}
    (normal : CanonicalNormalResult host source finished) (accepted : Derives host source reading) :
    ∃ final, Derives host finished final ∧ reading.inferredMember = final.inferredMember :=
  (checkedContextual_of_observe accepted normal.sameObservation).transport accepted

/-- Any reached terminal pair of written representatives gives the
same checked verdict. No uniqueness of their unannotated syntax is
needed for this comparison. -/
theorem checkAnnotatedEquality_after_canonicalNormalization
    {written : Expr .formation count scope.dimensionCount} {first next normalFirst normalNext : CutSource scope decls}
    (left : CanonicalNormalResult host first normalFirst) (right : CanonicalNormalResult host next normalNext)
    (generators : FiniteGenerators context)
    (tests : AnnotatedEqualityTests (decls := decls) host written generators) :
    checkAnnotatedEquality host written first next generators (tests first next) =
      checkAnnotatedEquality host written normalFirst normalNext generators (tests normalFirst normalNext) :=
  checkAnnotatedEquality_congr_of_observe left.sameObservation right.sameObservation
    generators (tests first next) (tests normalFirst normalNext)

theorem PreparedEquality.canonicalNormalReadings {written : Expr .formation count scope.dimensionCount}
    {first next : CutSource scope decls} (checked : PreparedEquality host written first next) :
    ∃ (normalFirst normalNext : CutSource scope decls),
      CanonicalNormalResult host first normalFirst ∧ CanonicalNormalResult host next normalNext ∧
      ∃ (ready : PreparedEquality host written normalFirst normalNext),
        ready.left.member = ready.right.member ↔
          ContextualEquality host (.ascribeBuilt written first) (.ascribeBuilt written next) := by
  obtain ⟨normalFirst, left⟩ := canonicalNormalResult_exists host first
  obtain ⟨normalNext, right⟩ := canonicalNormalResult_exists host next
  have firstEq := ascribedContextual_of_observe checked.checkedLeft left.sameObservation
  have nextEq := ascribedContextual_of_observe checked.checkedRight right.sameObservation
  obtain ⟨readFirst, firstAt, _⟩ := firstEq.transport checked.checkedLeft
  obtain ⟨readNext, nextAt, _⟩ := nextEq.transport checked.checkedRight
  obtain ⟨prepared, _⟩ := Option.isSome_iff_exists.mp
    (prepareEquality_isSome_iff.mpr ⟨⟨readFirst, firstAt⟩, ⟨readNext, nextAt⟩⟩)
  refine ⟨normalFirst, normalNext, left, right, prepared, prepared.contextual_iff.symm.trans ?_⟩
  exact ⟨fun same => firstEq.trans (same.trans nextEq.symm), fun same => firstEq.symm.trans (same.trans nextEq)⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
