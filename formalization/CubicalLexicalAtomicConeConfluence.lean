import CubicalLexicalAtomicNormalization

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.FiniteRootEnumerator

open SimpleFunctions (ReductionJoin ReductionPath)

variable {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}
variable {rule : RootRelation} (enumerator : FiniteRootEnumerator rule)

theorem empty_children_iff (term : CutSource scope decls) :
    (enumerator.children term).isEmpty = true ↔ ∀ next, ¬ ContextStep rule term next := by
  cases listing : enumerator.children term with
  | nil =>
    simp only [List.isEmpty_nil, true_iff]
    intro next step
    obtain ⟨row, listed, _⟩ := (enumerator.children_exact term next).mpr step
    exact List.not_mem_nil (listing ▸ listed)
  | cons row rest =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, false_iff]
    exact fun terminal => terminal row.val row.property

section Ranked

variable {Rank : Type v} [WellFoundedRelation Rank]
variable (rank : CutSource scope decls → Rank)
variable (decreases : ∀ {first next : CutSource scope decls}, ContextStep rule first next →
    WellFoundedRelation.rel (rank next) (rank first))

/-- The actual reachable normal forms. Every entry retains a path
from the original judgment and a certificate ruling out every step. -/
def normalForms (source : CutSource scope decls) :
    List {normal // ContextSteps rule source normal ∧ ∀ next, ¬ ContextStep rule normal next} :=
  (enumerator.descendants rank decreases source).filterMap fun row =>
    if empty : (enumerator.children row.val).isEmpty then
      some ⟨row.val, row.property, (enumerator.empty_children_iff row.val).mp empty⟩
    else none

theorem normalForms_exact (source normal : CutSource scope decls) :
    (∃ row ∈ enumerator.normalForms rank decreases source, row.val = normal) ↔
      ContextSteps rule source normal ∧ ∀ next, ¬ ContextStep rule normal next := by
  constructor
  · rintro ⟨row, _, rfl⟩
    exact row.property
  · rintro ⟨path, terminal⟩
    obtain ⟨row, listed, same⟩ := (enumerator.descendants_exact rank decreases source normal).mpr path
    have empty : (enumerator.children row.val).isEmpty = true :=
      (enumerator.empty_children_iff row.val).mpr (same ▸ terminal)
    refine ⟨⟨row.val, row.property, (enumerator.empty_children_iff row.val).mp empty⟩, ?_, same⟩
    apply List.mem_filterMap.mpr
    exact ⟨row, listed, dite_eq_left empty⟩

variable (finish : (term : CutSource scope decls) → FinishedReduction rule term)
variable (source : CutSource scope decls)
variable (compare : ∀ row ∈ enumerator.normalForms rank decreases source,
  Decidable (row.val = (finish source).normal))

/-- Compare only reachable normal forms to the normal form computed by
an independently certified reduction strategy. -/
def coneTest : Bool :=
  (enumerator.normalForms rank decreases source).attach.all fun row =>
    @decide _ (compare row.val row.property)

theorem coneTest_true_iff : enumerator.coneTest rank decreases finish source compare = true ↔
    ∀ start, ContextSteps rule source start → ∀ left right,
      ContextSteps rule start left → ContextSteps rule start right → ReductionJoin (ContextStep rule) left right := by
  simp only [coneTest, List.all_eq_true]
  constructor
  · intro same start reaches left right fromLeft fromRight
    have toChosen (term : CutSource scope decls) (path : ContextSteps rule start term) :
        ContextSteps rule term (finish source).normal := by
      let result := finish term
      obtain ⟨row, listed, equal⟩ := (enumerator.normalForms_exact rank decreases source result.normal).mpr
        ⟨reaches.trans (path.trans result.path), result.terminal⟩
      have read := @of_decide_eq_true _ (compare row listed) (same ⟨row, listed⟩ (List.mem_attach _ _))
      exact (equal.symm.trans read) ▸ result.path
    exact ⟨_, toChosen left fromLeft, toChosen right fromRight⟩
  · intro confluent row _
    obtain ⟨common, fromRow, fromChosen⟩ :=
      confluent source (.refl _) row.val.val (finish source).normal row.val.property.1 (finish source).path
    have same := (ReductionPath.eq_of_normal row.val.property.2 fromRow).trans
      (ReductionPath.eq_of_normal (finish source).terminal fromChosen).symm
    exact @decide_eq_true _ (compare row.val row.property) same

theorem coneTest_false_iff : enumerator.coneTest rank decreases finish source compare = false ↔
    ∃ other, ContextSteps rule source other ∧ (∀ next, ¬ ContextStep rule other next) ∧
      ¬ ReductionJoin (ContextStep rule) other (finish source).normal := by
  constructor
  · intro failed
    have missing : ∃ row, row ∈ (enumerator.normalForms rank decreases source).attach ∧
        ¬ @decide _ (compare row.val row.property) = true := List.all_eq_false.mp failed
    obtain ⟨row, _, different⟩ := missing
    refine ⟨row.val.val, row.val.property.1, row.val.property.2, ?_⟩
    rintro ⟨common, fromRow, fromChosen⟩
    have same := (ReductionPath.eq_of_normal row.val.property.2 fromRow).trans
      (ReductionPath.eq_of_normal (finish source).terminal fromChosen).symm
    exact different (@decide_eq_true _ (compare row.val row.property) same)
  · rintro ⟨other, reaches, terminal, incompatible⟩
    cases outcome : enumerator.coneTest rank decreases finish source compare with
    | false => rfl
    | true =>
      exact (incompatible ((enumerator.coneTest_true_iff rank decreases finish source compare).mp outcome
        source (.refl _) other (finish source).normal reaches (finish source).path)).elim

end Ranked

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.FiniteRootEnumerator

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.AnchoredNames

open CutSource
open SimpleFunctions (ReductionJoin)

namespace AtomicName

variable {context : Presheaf.{0}} {scope : Telescope context n} {decls : VariableDeclarations scope}

theorem term_inj {first next : AtomicName n scope.dimensionCount}
    (same : first.term (decls := decls) = next.term) : first = next := by
  have reads := congrArg (fun term => (read term).map Subtype.val) same
  simpa only [read_exact, Option.map_some, Option.some.injEq] using reads

/-- Testing equality against a written name needs no equality decision
on the semantic data of the arbitrary term being compared. -/
def decideLiteral (named : AtomicName n scope.dimensionCount) (other : CutSource scope decls) :
    Decidable (other = named.term) :=
  match found : read other with
  | none => .isFalse fun same => by rw [same, read_exact] at found; cases found
  | some row =>
    decidable_of_iff (row.val.encode = named.encode)
      ⟨fun equal => row.property.symm.trans (congrArg term (encode_inj equal)),
        fun equal => congrArg encode (term_inj (row.property.trans equal))⟩

end AtomicName

variable {parameters : Presheaf.{0}} (names : AnchoredNames parameters) (host : Host)
variable (catalogue : LostEndpointCatalogue) (profile : PrincipalSelectionProfile (names.install host))
variable (offers : IdentityCatalogue) (tests : names.ParameterTests)
variable (seeds : MergeSeedCatalogue) (goals : AscriptionGoalTests (names.install host))
variable (continuations : RecoveryContinuationCatalogue catalogue profile)
variable {context : Presheaf.{0}} {scope : Telescope context n} {decls : VariableDeclarations scope}

local notation "Rules" => (names.atomicSeedRules host catalogue profile offers tests seeds goals continuations)
local notation "Enumeration" => (names.atomicSeedEnumerator host catalogue profile offers tests seeds goals continuations)
local notation "Finish" => (names.normalizeAtomicSeeds host catalogue profile offers tests seeds goals continuations)

@[instance_reducible] private def atomicSeedWellFounded : WellFoundedRelation (CutSource scope decls) :=
  ⟨fun next first => ContextStep Rules first next,
    names.atomicSeedStrongNormalization host catalogue profile offers tests seeds goals continuations⟩

def atomicSeedNormalForms (source : CutSource scope decls) :
    List {normal // ContextSteps Rules source normal ∧ ∀ next, ¬ ContextStep Rules normal next} :=
  letI := names.atomicSeedWellFounded (scope := scope) (decls := decls) host catalogue profile offers tests seeds goals continuations
  (Enumeration).normalForms id (fun step => step) source

theorem atomicSeedNormalForms_exact (source normal : CutSource scope decls) :
    (∃ row ∈ names.atomicSeedNormalForms host catalogue profile offers tests seeds goals continuations source,
      row.val = normal) ↔ ContextSteps Rules source normal ∧ ∀ next, ¬ ContextStep Rules normal next :=
  letI := names.atomicSeedWellFounded (scope := scope) (decls := decls) host catalogue profile offers tests seeds goals continuations
  (Enumeration).normalForms_exact id (fun step => step) source normal

variable (source : CutSource scope decls)

def atomicSeedConeTest
    (compareRows : ∀ row ∈ names.atomicSeedNormalForms host catalogue profile offers tests seeds goals continuations source,
      Decidable (row.val = (Finish source).normal)) : Bool :=
  letI := names.atomicSeedWellFounded (scope := scope) (decls := decls) host catalogue profile offers tests seeds goals continuations
  (Enumeration).coneTest id (fun step => step) Finish source compareRows

theorem atomicSeedConeTest_true_iff
    (compareRows : ∀ row ∈ names.atomicSeedNormalForms host catalogue profile offers tests seeds goals continuations source,
      Decidable (row.val = (Finish source).normal)) :
    names.atomicSeedConeTest host catalogue profile offers tests seeds goals continuations source compareRows = true ↔
    ∀ start, ContextSteps Rules source start → ∀ left right,
      ContextSteps Rules start left → ContextSteps Rules start right → ReductionJoin (ContextStep Rules) left right :=
  letI := names.atomicSeedWellFounded (scope := scope) (decls := decls) host catalogue profile offers tests seeds goals continuations
  (Enumeration).coneTest_true_iff id (fun step => step) Finish source compareRows

theorem atomicSeedConeTest_false_iff
    (compareRows : ∀ row ∈ names.atomicSeedNormalForms host catalogue profile offers tests seeds goals continuations source,
      Decidable (row.val = (Finish source).normal)) :
    names.atomicSeedConeTest host catalogue profile offers tests seeds goals continuations source compareRows = false ↔
    ∃ other, ContextSteps Rules source other ∧ (∀ next, ¬ ContextStep Rules other next) ∧
      ¬ ReductionJoin (ContextStep Rules) other (Finish source).normal :=
  letI := names.atomicSeedWellFounded (scope := scope) (decls := decls) host catalogue profile offers tests seeds goals continuations
  (Enumeration).coneTest_false_iff id (fun step => step) Finish source compareRows

/-- If the scheduled normal form is a bare or ascribed name, the
whole confluence test can use the existing syntax keys for comparison. -/
def atomicSeedNamedConeTest
    (named : {name : AtomicName n scope.dimensionCount // name.term = (Finish source).normal}) : Bool :=
  names.atomicSeedConeTest host catalogue profile offers tests seeds goals continuations source
    (fun row _ => named.property ▸ named.val.decideLiteral row.val)

theorem atomicSeedNamedConeTest_true_iff
    (named : {name : AtomicName n scope.dimensionCount // name.term = (Finish source).normal}) :
    names.atomicSeedNamedConeTest host catalogue profile offers tests seeds goals continuations source named = true ↔
    ∀ start, ContextSteps Rules source start → ∀ left right,
      ContextSteps Rules start left → ContextSteps Rules start right → ReductionJoin (ContextStep Rules) left right :=
  names.atomicSeedConeTest_true_iff host catalogue profile offers tests seeds goals continuations source _

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.AnchoredNames
