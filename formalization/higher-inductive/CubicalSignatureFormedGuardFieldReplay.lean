import CubicalSignatureFormedValueReplay
import CubicalSignatureInferredDomainPlanReindex

namespace NatCubical.Glue.Sections.SignatureFormedGuardFieldReplay

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler
open DeclarativeRaw.Named (Names)
open SignatureSurface (Synthesized)
open SignatureLexicalTypeClosure (Value)
open SignatureComputationScopes (State)
open SignatureComputationScopeReindex (ScopeMap)
open SignatureFormedValueReplay (CoreChart ValueChart coreReads)
open SignatureInferredParameters (Classifies Labels PrefixState Trace)
open SignatureInferredDomainGuards (Field Plan Reifies Selection)
open SignatureInferredDomainPlanReindex (FieldReplay Fields NamedTable carryField carryPlan carryReifies fields_of_iff)

universe m u

noncomputable section

variable {old next : State.{u} Value} (scope : ScopeMap ValueChart old next)

/-- The two actual readings at one lexical index, including their
    erasures and the native comparisons extracted from the scope. -/
structure ReachedRead (index : Nat) (first : Value old.context) (shifted : Value next.context)
    (firstCore : Synthesized old.context) (shiftedCore : Synthesized next.context) : Prop where
  firstAt : old.locals[index]? = some first
  shiftedAt : next.locals[index]? = some shifted
  firstErase : first.eraseCore = some firstCore
  shiftedErase : shifted.eraseCore = some shiftedCore
  valueChart : ValueChart scope.change first shifted
  coreChart : CoreChart scope.change firstCore shiftedCore

/-- The aligned scope forces the target read at the same index.
    Determinism of its actual erasure then fixes the target core. -/
theorem read_charts {index : Nat} {first : Value old.context} {shifted : Value next.context}
    {firstCore : Synthesized old.context} {shiftedCore : Synthesized next.context}
    (firstAt : old.locals[index]? = some first) (shiftedAt : next.locals[index]? = some shifted)
    (firstErase : first.eraseCore = some firstCore) (shiftedErase : shifted.eraseCore = some shiftedCore) :
    ReachedRead scope index first shifted firstCore shiftedCore := by
  obtain ⟨moved, found, related⟩ := scope.locals.lookup firstAt
  have same := Option.some.inj (found.symm.trans shiftedAt)
  subst moved
  obtain ⟨core, checked, observed⟩ := coreReads.erase related firstCore firstErase
  have exactCore := Option.some.inj (checked.symm.trans shiftedErase)
  exact ⟨firstAt, shiftedAt, firstErase, shiftedErase, related, exactCore ▸ observed⟩

section SharedTable

variable {J : SortCategory.{m,m}} {SortLabel VarLabel Token Root Label : Type m}
  {table : Table SortLabel VarLabel Token Root Label} {sorts : Names SortLabel J.Obj}
  (oldKeep : Nat → Synthesized old.context → Bool) (newKeep : Nat → Synthesized next.context → Bool)
  (oldReifies : Reifies (J := J) table old.context) (newReifies : Reifies (J := J) table next.context)

/-- At a reached retained parameter, preserve the selected old field
    and reflect competing target fields. -/
def ReifierReplay : Prop :=
  ∀ (earlier : PrefixState J VarLabel) (index : Nat)
    {oldValue newValue oldCore newCore},
    ReachedRead scope index oldValue newValue oldCore newCore →
    oldKeep index oldCore = true → newKeep index newCore = true →
    ∀ {grade} (selected : Selection oldReifies earlier index oldValue oldCore grade),
      FieldReplay selected newValue newCore newReifies

/-- An extensionally unchanged reifier on the actual retained reads
    supplies the selected-field replay law. -/
def ReifierIff : Prop :=
  ∀ (earlier : PrefixState J VarLabel) (index : Nat)
    {oldValue newValue oldCore newCore},
    ReachedRead scope index oldValue newValue oldCore newCore →
    oldKeep index oldCore = true → newKeep index newCore = true →
    ∀ (grade : J.Obj × Nat) (field : Field table grade),
      oldReifies earlier index oldValue oldCore grade field ↔ newReifies earlier index newValue newCore grade field

theorem ReifierReplay.ofIff (laws : ReifierIff scope oldKeep newKeep oldReifies newReifies) :
    ReifierReplay scope oldKeep newKeep oldReifies newReifies := by
  intro earlier index oldValue newValue oldCore newCore actual before after grade selected
  exact FieldReplay.ofIff (laws earlier index actual before after grade)

variable {oldKeep newKeep oldReifies newReifies}
  {labels : Labels VarLabel}
  {oldClass : Classifies (J := J) (SortLabel := SortLabel) (VarLabel := VarLabel) old.context}
  {newClass : Classifies (J := J) (SortLabel := SortLabel) (VarLabel := VarLabel) next.context}
  {earlier : PrefixState J VarLabel} {indices : List Nat}
  {oldTrace : Trace labels sorts oldClass oldKeep old.locals earlier indices}
  (replayed : SignatureInferredParameters.Reindex.Replay newClass newKeep next.locals oldTrace)
  (original : Plan oldReifies oldTrace)

/-- Traverse the actual retained fields. The reifier law is invoked
    only at the retained branches of the two checked traces. -/
theorem fields_of_charts (laws : ReifierReplay scope oldKeep newKeep oldReifies newReifies) :
    Fields (newReifies := newReifies) replayed original := by
  induction replayed with
  | done =>
    cases original
    exact True.intro
  | erased _ _ _ _ tail =>
    cases original with
    | erased plan => exact tail plan
  | omitted _ _ _ _ _ _ tail =>
    cases original with
    | omitted plan => exact tail plan
  | @retained reached index _ before beforeCore beforeAt beforeErase beforeKept _ _ after afterAt afterCore
      afterErase afterKept _ _ tail =>
    cases original with
    | retained selected plan =>
      let actual := read_charts scope beforeAt afterAt beforeErase afterErase
      exact ⟨laws reached index actual beforeKept afterKept selected, tail plan⟩

theorem fields_of_chart_iff (laws : ReifierIff scope oldKeep newKeep oldReifies newReifies) :
    Fields (newReifies := newReifies) replayed original :=
  fields_of_charts scope replayed original (ReifierReplay.ofIff scope oldKeep newKeep oldReifies newReifies laws)

end SharedTable

section AcrossTables

variable {J : SortCategory.{m,m}} {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj}
  {beforeTable afterTable : NamedTable SortLabel VarLabel Token}
  (same : beforeTable = afterTable)
  (oldKeep : Nat → Synthesized old.context → Bool) (newKeep : Nat → Synthesized next.context → Bool)
  (oldReifies : Reifies (J := J) beforeTable.2.2 old.context) (newReifies : Reifies (J := J) afterTable.2.2 next.context)

/-- State the local comparison before carrying the old field into its
    new written table. The native readings keep their original types. -/
def AcrossReifierIff : Prop :=
  ∀ (earlier : PrefixState J VarLabel) (index : Nat) {oldValue newValue oldCore newCore},
    ReachedRead scope index oldValue newValue oldCore newCore →
    oldKeep index oldCore = true → newKeep index newCore = true →
    ∀ (grade : J.Obj × Nat) (field : Field beforeTable.2.2 grade),
      oldReifies earlier index oldValue oldCore grade field ↔
        newReifies earlier index newValue newCore grade (carryField same field)

theorem AcrossReifierIff.at_carriedTable
    (laws : AcrossReifierIff scope same oldKeep newKeep oldReifies newReifies) :
    ReifierIff scope oldKeep newKeep (carryReifies same oldReifies) newReifies := by
  cases same
  exact laws

variable {oldKeep newKeep oldReifies newReifies}
  {labels : Labels VarLabel}
  {oldClass : Classifies (J := J) (SortLabel := SortLabel) (VarLabel := VarLabel) old.context}
  {newClass : Classifies (J := J) (SortLabel := SortLabel) (VarLabel := VarLabel) next.context}
  {earlier : PrefixState J VarLabel} {indices : List Nat}
  {oldTrace : Trace labels sorts oldClass oldKeep old.locals earlier indices}
  (replayed : SignatureInferredParameters.Reindex.Replay newClass newKeep next.locals oldTrace)
  (original : Plan oldReifies oldTrace)

/-- Replay the old plan in the actual transported table using only
    reification comparisons on the reached native reads. -/
theorem fields_across_of_chart_iff (laws : AcrossReifierIff scope same oldKeep newKeep oldReifies newReifies) :
    Fields (newReifies := newReifies) replayed (carryPlan same original) :=
  fields_of_chart_iff scope replayed (carryPlan same original)
    (laws.at_carriedTable scope same oldKeep newKeep oldReifies newReifies)

end AcrossTables

end

end NatCubical.Glue.Sections.SignatureFormedGuardFieldReplay
