import CubicalSignatureExternalBranchAdaptiveReplay

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.ExternalBranchTransport

open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)
open Independent
open Independent.RawPrefixRecovery

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} {body : Body (J := J) table}
  (moves : ∀ root, Change (table.declare root)) (header : Table.Checked sorts table)

/-- Independent name, scope and cell-dimension checking already respects
the external branch bijections before any body guard is discharged. -/
theorem scoped_raw_iff (sortEq : DecidableEq J.Obj) :
    Nonempty (ScopedDependencyAssembly.ScopedRaw (checkedHeader moves header) (forwardBody moves body)) ↔
      Nonempty (ScopedDependencyAssembly.ScopedRaw header body) := by
  constructor
  · intro accepted
    obtain ⟨named, lowered, scope, _, dimensions⟩ :=
      (ScopedDependencyAssembly.scoped_raw_iff (checkedHeader moves header) (forwardBody moves body) sortEq).mp accepted
    let align := backwardScopedAlignment moves header
    apply (ScopedDependencyAssembly.scoped_raw_iff header body sortEq).mpr
    refine ⟨(backwardAlignment moves header).namedSource named, ?_, align.transportScope scope,
      align.scope_replay scope sortEq Assembly.classical Assembly.classical_complete, ?_⟩
    · have replayed := backward_body_lower_replay moves header (forwardBody moves body) sortEq Assembly.classical
        Assembly.classical_complete lowered
      rwa [backward_forward_body] at replayed
    · intro name
      change (header.signature.head (align.forward.operation (scope.cells name).op.val)).cube = named.dimension name + 1
      rw [align.forward.head_eq]
      exact dimensions name
  · intro accepted
    obtain ⟨named, lowered, scope, _, dimensions⟩ :=
      (ScopedDependencyAssembly.scoped_raw_iff header body sortEq).mp accepted
    let align := forwardScopedAlignment moves header
    apply (ScopedDependencyAssembly.scoped_raw_iff (checkedHeader moves header) (forwardBody moves body) sortEq).mpr
    refine ⟨(forwardAlignment moves header).namedSource named,
      forward_body_lower_replay moves header body sortEq Assembly.classical Assembly.classical_complete lowered,
      align.transportScope scope, align.scope_replay scope sortEq Assembly.classical Assembly.classical_complete, ?_⟩
    intro name
    change ((checkedHeader moves header).signature.head (align.forward.operation (scope.cells name).op.val)).cube =
      named.dimension name + 1
    rw [align.forward.head_eq]
    exact dimensions name

/-- The family of actual principal-window checks succeeds in one
representation exactly when its counterpart succeeds. The windows
themselves correspond by `principal_iff`, without a finiteness premise. -/
theorem principal_window_checks_iff
    (before : ScopedDependencyAssembly.ScopedRaw header body)
    (after : ScopedDependencyAssembly.ScopedRaw (checkedHeader moves header) (forwardBody moves body)) :
    AdaptivePrincipalWindows.Checks (C := C) (sortEq := sortEq) after ↔
      AdaptivePrincipalWindows.Checks (C := C) (sortEq := sortEq) before :=
  (AdaptivePrincipalWindows.whole_iff_principal after).symm.trans
    ((adaptive_check_iff moves).trans (AdaptivePrincipalWindows.whole_iff_principal before))

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.ExternalBranchTransport
