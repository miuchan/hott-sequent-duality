import CubicalLexicalAtomicIdentityPeaks
import CubicalLexicalAnchoredCutPeaks

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.AnchoredNames

open CutSource
open SimpleFunctions (ReductionJoin)

variable {parameters : Presheaf.{0}} (names : AnchoredNames parameters) (host : Host)
variable (catalogue : LostEndpointCatalogue) (profile : PrincipalSelectionProfile (names.install host))
variable (offers : IdentityCatalogue) (tests : names.ParameterTests)
variable (seeds : MergeSeedCatalogue) (goals : AscriptionGoalTests (names.install host))
variable (continuations : RecoveryContinuationCatalogue catalogue profile)
variable {context : Presheaf.{0}} {n : Nat} {scope : Telescope context n} {decls : VariableDeclarations scope}

private abbrev precedingMerges : RootRelation :=
  continuedMerges names host catalogue profile offers tests
    (fun {_} {_} {_} {_} term => names.seededEndpoints host catalogue profile offers tests seeds goals term)
    (fun {_} {_} {_} {_} term => names.connectedMerges host catalogue profile offers tests seeds term)
    continuations

private def extraMerges : RootRelation :=
  ⟨fun first next => (precedingMerges names host catalogue profile offers tests seeds goals continuations).moves first next ∨
    (names.bareNameRules host catalogue profile offers tests seeds).moves first next⟩

private def extraSelector :
    RootSelector (extraMerges names host catalogue profile offers tests seeds goals continuations) := by
  let previous := continuedSelector names host catalogue profile offers tests
    (names.seededEndpoints host catalogue profile offers tests seeds goals)
    (names.connectedMerges host catalogue profile offers tests seeds) continuations
  let bare := names.bareNameSelector host catalogue profile offers tests seeds
  refine ⟨fun source => ((previous.next source).map (fun hit => ⟨hit.val, .inl hit.property⟩)).orElse
    (fun _ => (bare.next source).map (fun hit => ⟨hit.val, .inr hit.property⟩)), ?_⟩
  intro _ _ _ _ source empty target move
  cases before : previous.next source with
  | some hit => simp [before] at empty
  | none =>
    have after : bare.next source = none := by simpa [before] using empty
    exact move.elim (previous.exhausted source before target) (bare.exhausted source after target)

private theorem extraRank {first next : CutSource scope decls}
    (step : ContextStep (extraMerges names host catalogue profile offers tests seeds goals continuations) first next) :
    LexRankLt next first ∨
      (next.lexRank = first.lexRank ∧ (canonicalEndpointMergeRank next).2 < (canonicalEndpointMergeRank first).2) := by
  rcases ContextStep.splitRootUnion
    (left := precedingMerges names host catalogue profile offers tests seeds goals continuations)
    (right := names.bareNameRules host catalogue profile offers tests seeds) step with retained | bare
  · exact continued_rank names host catalogue profile offers tests
      (names.seededEndpoints host catalogue profile offers tests seeds goals)
      (names.connectedMerges host catalogue profile offers tests seeds) continuations retained
  · exact names.bareName_context_rank host catalogue profile offers tests seeds bare

def atomicSeedRules : RootRelation :=
  names.repairedWithLabelExtension host catalogue profile offers tests
    (extraMerges names host catalogue profile offers tests seeds goals continuations)

/-- Exhaust every actual root, including rows skipped by the prioritized selector. -/
def atomicSeedEnumerator :
    FiniteRootEnumerator (names.atomicSeedRules host catalogue profile offers tests seeds goals continuations) :=
  let endpoints := FiniteRootEnumerator.ofTable
    (names.seededEndpoints host catalogue profile offers tests seeds goals) (fun row => row.target)
  let spines := FiniteRootEnumerator.ofTable
    (names.connectedMerges host catalogue profile offers tests seeds) Subtype.val
  let recoveries := FiniteRootEnumerator.ofTable continuations Subtype.val
  let bare := FiniteRootEnumerator.ofUnique (names.bareNameSelector host catalogue profile offers tests seeds)
    (fun left right => Option.some.inj (left.symm.trans right))
  (names.repairedEnumerator host catalogue profile offers tests).union
    (((endpoints.union spines).union recoveries).union bare)

theorem atomicSeedStrongNormalization :
    WellFounded (fun next first : CutSource scope decls =>
      ContextStep (names.atomicSeedRules host catalogue profile offers tests seeds goals continuations) first next) :=
  names.repairedWith_labelExtension_stronglyNormalizing host catalogue profile offers tests
    (extraMerges names host catalogue profile offers tests seeds goals continuations)
    (extraRank names host catalogue profile offers tests seeds goals continuations)

def normalizeAtomicSeeds (source : CutSource scope decls) :
    FinishedReduction (names.atomicSeedRules host catalogue profile offers tests seeds goals continuations) source :=
  names.repairedWithLabelNormalize host catalogue profile offers tests
    (extraSelector names host catalogue profile offers tests seeds goals continuations)
    (extraRank names host catalogue profile offers tests seeds goals continuations) source

theorem atomicSeedConversion_iff (first next : CutSource scope decls) :
    SourceConversion (names.atomicSeedRules host catalogue profile offers tests seeds goals continuations) first next ↔
    SourceConversion (names.jointRules host catalogue profile) first next := by
  have expands : ∀ {c k} {s : Telescope c k} {ds : VariableDeclarations s} {a b : CutSource s ds},
      (extraMerges names host catalogue profile offers tests seeds goals continuations).moves a b →
      SourceConversion (names.repairedRules host catalogue profile offers tests) a b := by
    intro _ _ _ _ _ _ move
    rcases move with earlier | bare
    · exact continued_expands names host catalogue profile offers tests
        (names.seededEndpoints host catalogue profile offers tests seeds goals)
        (names.connectedMerges host catalogue profile offers tests seeds) continuations earlier
    · exact (names.bareName_checked host catalogue profile offers tests seeds bare).expands
  exact (names.repairedWithLabelConversion_iff host catalogue profile offers tests expands first next).trans
    (names.repairedConversion_iff host catalogue profile offers tests first next)

theorem atomicSeedRootSound (stable : CarrierConversions host.lexical.conversions) :
    RootSound (names.atomicSeedRules host catalogue profile offers tests seeds goals continuations) (names.install host) := by
  intro _ _ _ _ first next step
  have path : SourceConversion (names.atomicSeedRules host catalogue profile offers tests seeds goals continuations) first next :=
    .single (.inl (.root step))
  exact ((names.atomicSeedConversion_iff host catalogue profile offers tests seeds goals continuations first next).mp path)
    |>.toEquality (names.jointSound host catalogue profile stable)

/-- The bare merge roots leave principal constructor heads intact,
so the principal and administrative replay lemmas also apply here. -/
theorem atomicSeedRetargetsCore (stable : CarrierConversions host.lexical.conversions) :
    RetargetsCore profile (names.atomicSeedRules host catalogue profile offers tests seeds goals continuations) := by
  let earlier := names.continuedRetargetsCore host catalogue profile offers tests
    (names.seededEndpoints host catalogue profile offers tests seeds goals)
    (names.connectedMerges host catalogue profile offers tests seeds) continuations stable
  refine ⟨?_, ?_, names.atomicSeedRootSound host catalogue profile offers tests seeds goals continuations stable, ?_⟩
  · intro _ _ _ _ _ _ step
    exact .inl (.inl (.inr (.inl (profile.selectedAscription_moves_iff.mpr (.inl step)))))
  · intro _ _ _ _ _ _ step
    exact .inl (.inl (.inr (.inl (profile.selectedAscription_moves_iff.mpr (.inr step)))))
  · intro _ _ _ _ _ _ step
    rcases step with base | retained | bare
    · exact earlier.view (.inl base)
    · exact earlier.view (.inr retained)
    · cases names.bareName_checked host catalogue profile offers tests seeds bare with
      | drop _ => exact .inr (.inr (.prior (.written _ _)))
      | lower _ _ => exact .inr (.inr (.name _))

theorem normalizeAtomicSeeds_observe (stable : CarrierConversions host.lexical.conversions)
    (source : CutSource scope decls) :
    observe (names.install host)
      (names.normalizeAtomicSeeds host catalogue profile offers tests seeds goals continuations source).normal =
    observe (names.install host) source :=
  ((names.normalizeAtomicSeeds host catalogue profile offers tests seeds goals continuations source).path.toEquality
    (names.atomicSeedRootSound host catalogue profile offers tests seeds goals continuations stable)).observe_eq.symm

theorem atomicSeedIdentityPeak {origin alias : CutSource scope decls}
    {written : Expr .formation n scope.dimensionCount} {label : Nat}
    (listed : origin ∈ seeds decls)
    (reaches : ContextSteps (names.repairedRules host catalogue profile offers tests)
      origin (.ascribeBuilt written (.name label)))
    (identity : IdentityAscriptionRoot (names.install host) (.ascribeBuilt (decls := decls) written (.name label))
      (.name label))
    (renamed : (SpineMergeCatalogue.rules (names.connectedMerges host catalogue profile offers tests seeds)).moves
      (.ascribeBuilt written (.name label)) alias) :
    ReductionJoin (ContextStep (names.atomicSeedRules host catalogue profile offers tests seeds goals continuations))
      (.name label) alias := by
  obtain ⟨common, bare, typed⟩ := names.atomicIdentityLabelPeak host catalogue profile offers tests seeds listed reaches identity renamed
  let total := names.atomicSeedRules host catalogue profile offers tests seeds goals continuations
  exact ⟨common,
    bare.lift id (fun step => .single (step.weakenRoots (nextRule := total) (fun root => .inr (.inr root)))),
    typed.lift id (fun step => .single (step.weakenRoots (nextRule := total) (fun root => .inr (.inr root))))⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.AnchoredNames
