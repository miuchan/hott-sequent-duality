import CubicalLexicalAnchoredSpineEndpoints
import CubicalLexicalAnchoredEndpointSelection

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.AnchoredNames

open CutSource
open SimpleFunctions (ReductionJoin)

variable {context : Presheaf.{0}} {scope : Telescope context n} {decls : VariableDeclarations scope}

abbrev SpineMergeCatalogue (base : RootRelation) :=
  ∀ {c : Presheaf.{0}} {k : Nat} {s : Telescope c k} {ds : VariableDeclarations s}
    (source : CutSource s ds), List {target : CutSource s ds // SpineLabelMerge base source target}

namespace SpineMergeCatalogue

variable {base : RootRelation} (table : SpineMergeCatalogue base)

def rules : RootRelation :=
  ⟨fun first next => ∃ row ∈ table first, row.val = next⟩

theorem checked {first next : CutSource scope decls} (step : table.rules.moves first next) :
    SpineLabelMerge base first next := by
  obtain ⟨row, _, rfl⟩ := step
  exact row.property

def selector : RootSelector table.rules where
  next source := (table source).attach.findSome? fun row =>
    some ⟨row.val.val, ⟨row.val, row.property, rfl⟩⟩
  exhausted source missing _ step := by
    obtain ⟨hint, listed, rfl⟩ := step
    have absent := List.findSome?_eq_none_iff.mp missing ⟨hint, listed⟩ (List.mem_attach _ _)
    cases absent

theorem contextRank {first next : CutSource scope decls} (step : ContextStep table.rules first next) :
    next.lexRank = first.lexRank ∧ (canonicalEndpointMergeRank next).2 < (canonicalEndpointMergeRank first).2 :=
  spineLabel_context_rank (step.weakenRoots (nextRule := spineLabelOnly base) (fun root => table.checked root))

end SpineMergeCatalogue

section Additional

variable {base : RootRelation} {host : Host}
variable (endpoints : EndpointMergeCatalogue base host) (spines : SpineMergeCatalogue base)

def bothMerges : RootRelation :=
  ⟨fun first next => endpoints.mergeRules.moves first next ∨ spines.rules.moves first next⟩

def bothMergeSelector : RootSelector (bothMerges endpoints spines) where
  next source := ((endpoints.selector.next source).map fun found => ⟨found.val, .inl found.property⟩).orElse
    fun _ => (spines.selector.next source).map fun found => ⟨found.val, .inr found.property⟩
  exhausted source missing target move := by
    cases endpoint : endpoints.selector.next source with
    | some found => simp [endpoint] at missing
    | none =>
      have spine : spines.selector.next source = none := by simpa [endpoint] using missing
      exact move.elim (endpoints.selector.exhausted source endpoint target)
        (spines.selector.exhausted source spine target)

theorem bothMerge_rank {first next : CutSource scope decls}
    (move : ContextStep (bothMerges endpoints spines) first next) :
    LexRankLt next first ∨
      (next.lexRank = first.lexRank ∧ (canonicalEndpointMergeRank next).2 < (canonicalEndpointMergeRank first).2) := by
  rcases ContextStep.splitRootUnion (left := endpoints.mergeRules) (right := spines.rules) move with endpoint | spine
  · exact endpoints.contextRank endpoint
  · exact .inr (spines.contextRank spine)

theorem bothMerge_expands {first next : CutSource scope decls} (move : (bothMerges endpoints spines).moves first next) :
    SourceConversion base first next :=
  move.elim (fun endpoint => endpoints.merge_expands endpoint) (fun spine => (spines.checked spine).expands)

end Additional

variable {parameters : Presheaf.{0}} (names : AnchoredNames parameters) (host : Host)
variable (catalogue : LostEndpointCatalogue) (profile : PrincipalSelectionProfile (names.install host))
variable (offers : IdentityCatalogue) (tests : names.ParameterTests)

variable (endpoints : EndpointMergeCatalogue (names.repairedRules host catalogue profile offers tests) (names.install host))
variable (spines : SpineMergeCatalogue (names.repairedRules host catalogue profile offers tests))

def combinedRules : RootRelation :=
  names.repairedWithLabelExtension host catalogue profile offers tests (bothMerges endpoints spines)

theorem combinedStrongNormalization :
    WellFounded (fun next first : CutSource scope decls =>
      ContextStep (names.combinedRules host catalogue profile offers tests endpoints spines) first next) :=
  names.repairedWith_labelExtension_stronglyNormalizing host catalogue profile offers tests
    (bothMerges endpoints spines) (bothMerge_rank endpoints spines)

def combinedNormalize (source : CutSource scope decls) :
    FinishedReduction (names.combinedRules host catalogue profile offers tests endpoints spines) source :=
  names.repairedWithLabelNormalize host catalogue profile offers tests
    (bothMergeSelector endpoints spines) (bothMerge_rank endpoints spines) source

theorem combinedConversion_iff (first next : CutSource scope decls) :
    SourceConversion (names.combinedRules host catalogue profile offers tests endpoints spines) first next ↔
      SourceConversion (names.jointRules host catalogue profile) first next :=
  (names.repairedWithLabelConversion_iff host catalogue profile offers tests
    (fun move => bothMerge_expands endpoints spines move) first next).trans
    (names.repairedConversion_iff host catalogue profile offers tests first next)

theorem combinedNormalize_observe (stable : CarrierConversions host.lexical.conversions) (source : CutSource scope decls) :
    observe (names.install host) (names.combinedNormalize host catalogue profile offers tests endpoints spines source).normal =
      observe (names.install host) source := by
  let finished := names.combinedNormalize host catalogue profile offers tests endpoints spines source
  have path : SourceConversion (names.combinedRules host catalogue profile offers tests endpoints spines) source finished.normal :=
    finished.path.lift id (fun step => .single (.inl step))
  exact (((names.combinedConversion_iff host catalogue profile offers tests endpoints spines _ _).mp path).toEquality
    (names.jointSound host catalogue profile stable)).observe_eq.symm

/-- The combined phase contains the join of a recovered endpoint
inside an anchored cut spine when the necessary label merge is
offered at its common outer goal. -/
theorem combinedSpineJoin (stable : CarrierConversions host.lexical.conversions)
    {body moved first : CutSource scope decls} {written : Expr .formation n scope.dimensionCount}
    (anchor : names.EraseRoot host (.ascribeBuilt written body) first)
    (recovered : ContextStep (names.exposedRecoveryRules host catalogue profile) body moved)
    (covered : ∀ {left right : CutSource scope decls},
      SpineLabelMerge (names.repairedRules host catalogue profile offers tests) left right →
        spines.rules.moves left right) :
    ReductionJoin (ContextStep (names.combinedRules host catalogue profile offers tests endpoints spines))
      first (.ascribeBuilt written moved) := by
  obtain ⟨left, right, rfl, trace, witnessed⟩ :=
    names.anchored_spine_endpoint_peak host catalogue profile stable anchor recovered
  let total := names.combinedRules host catalogue profile offers tests endpoints spines
  have reaches : ContextSteps total (.ascribeBuilt written moved) (.ascribeBuilt written (.name right)) :=
    trace.lift id (fun step => .single (step.weakenRoots (nextRule := total) (fun root => .inl (.inl root))))
  have old : SourceConversion (names.repairedRules host catalogue profile offers tests)
      (.ascribeBuilt written (.name left)) (.ascribeBuilt written (.name right)) :=
    (names.repairedConversion_iff host catalogue profile offers tests _ _).mpr witnessed
  rcases Nat.lt_trichotomy left right with lower | same | higher
  · exact ⟨_, .refl _, reaches.trans (.single (.root (.inr (.inr (covered (.merge lower old.reverse))))))⟩
  · subst right
    exact ⟨_, .refl _, reaches⟩
  · exact ⟨_, .single (.root (.inr (.inr (covered (.merge higher old))))), reaches⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.AnchoredNames
