import CubicalSignatureAppendScopeConstruction

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction

open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Old New OldLabel NewLabel : Type m}
  {old : Table SortLabel VarLabel Token Old OldLabel} {new : Table SortLabel VarLabel Token New NewLabel}
  {sorts : Names SortLabel J.Obj} (before : Table.Checked sorts old) (after : Table.Checked sorts new)
  (additions : Additions (J := J) old new) (sortEq : DecidableEq J.Obj) (solver : Assembly.{m})
  (raw : Body (J := J) old)

local notation "Joined" => Table.appendChecked old new sorts before after
local notation "Appended" => Body.append old new raw additions

variable (policy : ∀ header : Table.Checked sorts (Table.append old new),
  DeclarativeRaw.Named.Source.GuardPolicy (sig := header.signature) C)

namespace ScopedPackage

variable {before after additions sortEq solver raw}
    (whole : ScopedPackage before after additions sortEq solver raw)

def accept (guards : (whole.scope.plan (policy (Joined))).Conditions) :
    Compiled (Appended) sortEq solver policy :=
  ⟨Joined, whole.named, whole.lowered, ⟨whole.scope, guards⟩⟩

theorem accept_replay (complete : solver.Complete)
    (guards : (whole.scope.plan (policy (Joined))).Conditions) :
    Independent.check (Appended) sortEq solver policy = some (whole.accept policy guards) :=
  Independent.check_replay (Appended) sortEq solver policy complete (whole.accept policy guards)

end ScopedPackage

/-- An accepted whole package must have exactly the generated header
    and exactly the already constructed scope. Thus the remaining
    check is equivalent to its declared local guard conditions. -/
theorem acceptance_iff (complete : solver.Complete)
    (whole : ScopedPackage before after additions sortEq solver raw) :
    (Independent.check (Appended) sortEq solver policy).isSome ↔
      (whole.scope.plan (policy (Joined))).Conditions := by
  constructor
  · intro positive
    obtain ⟨headers, named, lower, accepted⟩ := (Independent.check (Appended) sortEq solver policy).get positive
    have headerEq : headers = Joined :=
      Option.some.inj ((Table.check_replay sorts (Table.append old new) solver complete headers).symm.trans
        (Table.check_replay sorts (Table.append old new) solver complete Joined))
    subst headers
    have sourceEq : named = whole.named := Option.some.inj (lower.symm.trans whole.lowered)
    subst named
    have scopeEq : accepted.named = whole.scope :=
      Option.some.inj ((whole.named.scope_replay sortEq solver complete accepted.named).symm.trans
        (whole.named.scope_replay sortEq solver complete whole.scope))
    exact scopeEq ▸ accepted.guards
  · intro guards
    exact Option.isSome_of_eq_some (whole.accept_replay policy complete guards)

/-- Start with the original successful package and check the extra
    rows and laws separately. No whole widened check is used to assemble
    the syntax and its actual contexts. -/
theorem scope_from_checked_fragments (complete : solver.Complete)
    (originalPolicy : ∀ header : Table.Checked sorts old, DeclarativeRaw.Named.Source.GuardPolicy
      (sig := header.signature) C)
    (original : Compiled raw sortEq solver originalPolicy)
    (same : original.headers = before)
    (knownNew : (NewRead.check before after additions sortEq solver).isSome) :
    Nonempty (ScopedPackage before after additions sortEq solver raw) := by
  subst before
  exact (scope_iff_new_reads original.headers after additions sortEq solver raw complete original.bodyRead
    original.result.named).mpr knownNew

/-- Before checking local guards, the joined scope exists precisely
    when the added declarations have their own named reads. -/
theorem from_original_scope_iff (complete : solver.Complete)
    (originalPolicy : ∀ header : Table.Checked sorts old, DeclarativeRaw.Named.Source.GuardPolicy
      (sig := header.signature) C)
    (original : Compiled raw sortEq solver originalPolicy) (same : original.headers = before) :
    Nonempty (ScopedPackage before after additions sortEq solver raw) ↔
      (NewRead.check before after additions sortEq solver).isSome := by
  subst before
  exact scope_iff_new_reads original.headers after additions sortEq solver raw complete original.bodyRead original.result.named

/-- The two independent obligations can be stated against a checked
    original package. The first checks just the new source fragments.
    The second checks all required guards in the assembled scopes. -/
theorem whole_append_iff (complete : solver.Complete) :
    (Independent.check (Appended) sortEq solver policy).isSome ↔
      (NewRead.check before after additions sortEq solver).isSome ∧
        ∃ whole : ScopedPackage before after additions sortEq solver raw,
          (whole.scope.plan (policy (Joined))).Conditions := by
  constructor
  · intro positive
    obtain ⟨headers, named, lower, accepted⟩ := (Independent.check (Appended) sortEq solver policy).get positive
    have same : headers = Joined :=
      Option.some.inj ((Table.check_replay sorts (Table.append old new) solver complete headers).symm.trans
        (Table.check_replay sorts (Table.append old new) solver complete Joined))
    subst headers
    let whole : ScopedPackage before after additions sortEq solver raw := ⟨named, lower, accepted.named⟩
    exact ⟨(NewRead.check_iff before after additions sortEq solver complete).mpr
      (new_reads_of_scope before after additions sortEq solver raw whole), ⟨whole, accepted.guards⟩⟩
  · rintro ⟨_, whole, guards⟩
    exact (acceptance_iff before after additions sortEq solver raw policy complete whole).mpr guards

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction
