import CubicalLexicalDirectCheckedNormalForms
import CubicalLexicalDirectCheckedOppositeEndpoints

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open PresheafNat (terminal fibrantNat)
open SimpleFunctions (ReductionJoin ReductionPath)

variable {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}
variable {host : Host}

/-- Distinct registered names with an identical literal reading already
obstruct reading separation in a context where both names are terminal. -/
theorem duplicateCheckedNames_preclude_terminal_reading_separation {first next : Nat}
    {left right : SurfaceReading scope}
    (different : first ≠ next)
    (firstAt : Derives host (decls := decls) (.name first) left)
    (nextAt : Derives host (decls := decls) (.name next) right)
    (same : left.inferredMember = right.inferredMember) : ¬ CheckedTerminalReadingSeparation host := by
  intro separates
  have equality := separates firstAt nextAt (checked_name_class_terminal host first)
    (checked_name_class_terminal host next) same
  exact PassiveName.checked_scriptNonjoin (host := host) different .name .name
    ⟨_, _, .refl _, .refl _, Quotient.exact (s := scriptSetoid scope decls) equality⟩

private def zeroReading (scope : Telescope context count) : SurfaceReading scope :=
  let toPoint : Map context terminal := ⟨fun _ => (), fun _ _ => rfl⟩
  let zero : Section fibrantNat := ⟨⟨fun site => ⟨site, (0 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩
  .ofDecorated (.given (.given (fibrantNat.reindex toPoint)) (zero.pull toPoint))

private def aliasedHost : Host where
  lexical := {
    conversions := ⟨fun _ _ => none⟩
    typeName _ _ := none
    termName atScope _ := some (zeroReading atScope)
    pathHead _ := none
    pathBoundary _ := none
    glueBoundary _ := none
    kanBoundary _ _ := none
  }
  name _ _ := none
  meaning _ _ _ := none
  extension {_} {_} _ {_} {_} _ _ := none

/-- Failure occurs even in the unmasked empty telescope, with an
ordinary natural-number reading and actual checking derivations. -/
theorem exists_failed_checked_terminal_reading_separation :
    ∃ host : Host, ¬ CheckedTerminalReadingSeparation host := by
  let empty := Telescope.empty terminal
  let declarations := VariableDeclarations.default empty
  have accepted (label : Nat) :
      Derives aliasedHost (decls := declarations) (.name label) (zeroReading empty) := .name rfl
  exact ⟨aliasedHost, duplicateCheckedNames_preclude_terminal_reading_separation
    (by decide : (0 : Nat) ≠ 1) (accepted 0) (accepted 1) rfl⟩

/-- A label can contract to a smaller registered label with the same
complete inferred member. Both written names retain checking derivations. -/
inductive CheckedNameAliasRoot (host : Host) :
    {localContext : Presheaf.{0}} → {n : Nat} → {localScope : Telescope localContext n} →
    {localDecls : VariableDeclarations localScope} → CutSource localScope localDecls → CutSource localScope localDecls → Prop
  | alias {localContext : Presheaf.{0}} {n first next : Nat} {localScope : Telescope localContext n}
      {localDecls : VariableDeclarations localScope} {left right : SurfaceReading localScope}
      (less : next < first)
      (firstAt : Derives host (decls := localDecls) (.name first) left)
      (nextAt : Derives host (decls := localDecls) (.name next) right)
      (same : left.inferredMember = right.inferredMember) :
      CheckedNameAliasRoot host (.name (decls := localDecls) first) (.name next)

def checkedNameAliasRules (host : Host) : RootRelation := ⟨CheckedNameAliasRoot host⟩

theorem checkedNameAliasRules_sound (host : Host) : RootSound (checkedNameAliasRules host) host := by
  intro _ _ _ _ _ _ edge
  cases edge with
  | alias _ firstAt nextAt same =>
    exact (ContextualEquality.iff_inferredMember_eq firstAt nextAt).mpr same

def checkedWithNameAliasRules (host : Host) : RootRelation :=
  ⟨fun first next => (checkedScriptWithCutRepair host).moves first next ∨ CheckedNameAliasRoot host first next⟩

theorem checkedWithNameAliasRules_sound (host : Host) : RootSound (checkedWithNameAliasRules host) host := by
  intro _ _ _ _ _ _ edge
  exact edge.elim (checkedScriptWithCutRepair_sound host) (checkedNameAliasRules_sound host)

private theorem checkedNameAlias_step_cases {label : Nat} {target : CutSource scope decls}
    (move : ContextStep (checkedWithNameAliasRules host) (.name label) target) :
    ∃ next : Nat, target = .name next ∧ next < label := by
  cases move with
  | root step =>
    rcases step with old | alias
    · exact (checked_name_terminal host label target (.root old)).elim
    · cases alias with
      | alias less _ _ _ => exact ⟨_, rfl, less⟩

private def labelsWithReading (host : Host) (decls : VariableDeclarations scope)
    (expected : InferredMember context) (label : Nat) : Prop :=
  ∃ found, Derives host (decls := decls) (.name label) found ∧ found.inferredMember = expected

/-- All contractions out of a bare name stay among bare names and
strictly lower the label, including in the combined relation. The
least registered name of its reading is a reachable terminal term. -/
theorem checkedNameAlias_reaches_terminal {label : Nat} {reading : SurfaceReading scope}
    (accepted : Derives host (decls := decls) (.name label) reading) :
    ∃ least : Nat, ContextSteps (checkedWithNameAliasRules host) (.name (decls := decls) label) (.name least) ∧
      (∀ next, ¬ ContextStep (checkedWithNameAliasRules host) (.name least : CutSource scope decls) next) ∧
      (∃ found, Derives host (decls := decls) (.name least) found ∧ found.inferredMember = reading.inferredMember) ∧
      (∀ other, (∃ found, Derives host (decls := decls) (.name other) found ∧
        found.inferredMember = reading.inferredMember) → least ≤ other) := by
  classical
  have hasMinimum (known : Nat) (valid : labelsWithReading host decls reading.inferredMember known) :
      ∃ least, labelsWithReading host decls reading.inferredMember least ∧
        ∀ other, labelsWithReading host decls reading.inferredMember other → least ≤ other := by
    induction known using Nat.strongRecOn with
    | ind current smaller =>
      by_cases earlier : ∃ other, other < current ∧ labelsWithReading host decls reading.inferredMember other
      · obtain ⟨other, less, checks⟩ := earlier
        exact smaller other less checks
      · exact ⟨current, valid, fun other checks => Nat.le_of_not_gt (fun less => earlier ⟨other, less, checks⟩)⟩
  obtain ⟨least, leastAt, minimal⟩ := hasMinimum label ⟨reading, accepted, rfl⟩
  refine ⟨least, ?_, ?_, leastAt, minimal⟩
  · have bound := minimal label ⟨reading, accepted, rfl⟩
    rcases Nat.lt_or_eq_of_le bound with less | equal
    · obtain ⟨_, targetAt, same⟩ := leastAt
      exact .single (.root (.inr (.alias less accepted targetAt same.symm)))
    · subst label
      exact .refl _
  · intro target move
    obtain ⟨other, rfl, less⟩ := checkedNameAlias_step_cases move
    obtain ⟨_, sourceAt, original⟩ := leastAt
    obtain ⟨found, targetAt, same⟩ :=
      (move.toEquality (checkedWithNameAliasRules_sound host)).transport sourceAt
    exact (Nat.not_lt_of_ge (minimal other ⟨found, targetAt, same.symm.trans original⟩)) less

/-- On checked bare names, the extended directed relation sees exactly
the independently specified contextual equality. -/
theorem checkedNameAlias_join_iff_contextual {first next : Nat} {left right : SurfaceReading scope}
    (firstAt : Derives host (decls := decls) (.name first) left)
    (nextAt : Derives host (decls := decls) (.name next) right) :
    ReductionJoin (ContextStep (checkedWithNameAliasRules host)) (.name (decls := decls) first) (.name next) ↔
      ContextualEquality host (decls := decls) (.name first) (.name next) := by
  constructor
  · rintro ⟨_, firstPath, nextPath⟩
    exact .trans (ContextSteps.toEquality firstPath (checkedWithNameAliasRules_sound host))
      (.symm (ContextSteps.toEquality nextPath (checkedWithNameAliasRules_sound host)))
  · intro equal
    have same := (ContextualEquality.iff_inferredMember_eq firstAt nextAt).mp equal
    obtain ⟨leastFirst, firstPath, _, checkedFirst, smallestFirst⟩ := checkedNameAlias_reaches_terminal firstAt
    obtain ⟨leastNext, nextPath, _, checkedNext, smallestNext⟩ := checkedNameAlias_reaches_terminal nextAt
    rw [← same] at checkedNext
    rw [same] at checkedFirst
    have leastEqual := Nat.le_antisymm (smallestFirst _ checkedNext) (smallestNext _ checkedFirst)
    exact ⟨.name leastFirst, firstPath, leastEqual.symm ▸ nextPath⟩

private def nameMatchesReading (host : Host) (reading : SurfaceReading scope)
    (compare : (candidate : SurfaceReading scope) → Decidable (candidate.inferredMember = reading.inferredMember))
    (label : Nat) : Bool :=
  match host.lexical.termName scope label with
  | none => false
  | some candidate => @decide _ (compare candidate)

private theorem nameMatchesReading_exact (host : Host) (reading : SurfaceReading scope)
    (compare : (candidate : SurfaceReading scope) → Decidable (candidate.inferredMember = reading.inferredMember))
    (label : Nat) :
    nameMatchesReading host reading compare label = true ↔
      labelsWithReading host decls reading.inferredMember label := by
  constructor
  · intro matched
    cases selected : host.lexical.termName scope label with
    | none => simp [nameMatchesReading, selected] at matched
    | some candidate =>
      simp only [nameMatchesReading, selected, decide_eq_true_eq] at matched
      exact ⟨candidate, .name selected, matched⟩
  · rintro ⟨candidate, checked, same⟩
    cases checked with
    | name selected => simp only [nameMatchesReading, selected, decide_eq_true_eq, same]

/-- The source label bounds the search for the least matching name.
The comparison is needed only on actual registered readings. -/
def findCheckedNameAlias (host : Host) (reading : SurfaceReading scope)
    (compare : (candidate : SurfaceReading scope) → Decidable (candidate.inferredMember = reading.inferredMember))
    (label : Nat) : Option Nat :=
  (List.range (label + 1)).find? (nameMatchesReading host reading compare)

theorem findCheckedNameAlias_exact {label : Nat} {reading : SurfaceReading scope}
    (compare : (candidate : SurfaceReading scope) → Decidable (candidate.inferredMember = reading.inferredMember))
    (accepted : Derives host (decls := decls) (.name label) reading) :
    ∃ least, findCheckedNameAlias host reading compare label = some least ∧
      ContextSteps (checkedWithNameAliasRules host) (.name (decls := decls) label) (.name least) ∧
      ∀ next, ¬ ContextStep (checkedWithNameAliasRules host) (.name least : CutSource scope decls) next := by
  obtain ⟨least, path, terminal, checked, minimal⟩ := checkedNameAlias_reaches_terminal accepted
  refine ⟨least, ?_, path, terminal⟩
  apply List.find?_range_eq_some.mpr
  refine ⟨(nameMatchesReading_exact (decls := decls) host reading compare least).mpr checked, ?_, ?_⟩
  · exact List.mem_range.mpr (Nat.lt_succ_of_le (minimal label ⟨reading, accepted, rfl⟩))
  · intro other earlier
    have exactReading := nameMatchesReading_exact (decls := decls) host reading compare other
    have fails : nameMatchesReading host reading compare other ≠ true :=
      fun matched => Nat.not_lt_of_ge (minimal other (exactReading.mp matched)) earlier
    simp [fails]

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
