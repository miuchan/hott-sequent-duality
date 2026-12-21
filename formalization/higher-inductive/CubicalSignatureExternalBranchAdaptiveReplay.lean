import CubicalSignatureExternalBranchGuardTransport

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.ExternalBranchTransport

open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)
open Independent
open Independent.AppendConstruction.AdaptiveSequential (Compiled check check_replay)

universe m
variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m}
  {table : Table SortLabel VarLabel Token Root Label} {sorts : Names SortLabel J.Obj}
  {sortEq : DecidableEq J.Obj} {body : Body (J := J) table}
  (moves : ∀ root, Change (table.declare root))

/-- The branch representation comparison reaches the accepting output
    of the original adaptive compiler, with its translated scoped body
    and its checked guard conditions. -/
noncomputable def transportCompiled (accepted : Compiled C sorts sortEq body) :
    Compiled C sorts sortEq (forwardBody moves body) where
  headers := checkedHeader moves accepted.headers
  named := (forwardAlignment moves accepted.headers).namedSource accepted.named
  read := forward_body_lower_replay moves accepted.headers body sortEq Assembly.classical
    Assembly.classical_complete accepted.read
  scope := (forwardScopedAlignment moves accepted.headers).transportScope accepted.scope
  guards := (forwardScopedAlignment moves accepted.headers).adaptive_conditions accepted.scope accepted.guards

/-- Reflect a successful check from any checked header on the changed
    raw table. The recovered original headers are supplied by the
    reverse structural reading of each declaration. -/
noncomputable def originalHeaders (header : Table.Checked sorts (rebranch moves)) : Table.Checked sorts table :=
  ⟨fun root => Classical.choice ((moves root).checked_back (header.declarations root))⟩

theorem roundTripHeaders (header : Table.Checked sorts (rebranch moves)) :
    checkedHeader moves (originalHeaders moves header) = header := by
  apply Option.some.inj
  exact ((header_replays moves (originalHeaders moves header) Assembly.classical Assembly.classical_complete)).symm.trans
    (Table.check_replay sorts _ Assembly.classical Assembly.classical_complete header)

private noncomputable def restoreWithHeader (header : Table.Checked sorts table)
    (accepted : Compiled C sorts sortEq (forwardBody moves body))
    (same : accepted.headers = checkedHeader moves header) : Compiled C sorts sortEq body := by
  obtain ⟨current, named, read, scope, guards⟩ := accepted
  change current = checkedHeader moves header at same
  subst current
  refine ⟨header, (backwardAlignment moves header).namedSource named, ?_,
    (backwardScopedAlignment moves header).transportScope scope,
    (backwardScopedAlignment moves header).adaptive_conditions scope guards⟩
  have acceptedBody := backward_body_lower_replay moves header (forwardBody moves body) sortEq Assembly.classical
    Assembly.classical_complete read
  rwa [backward_forward_body] at acceptedBody

noncomputable def restoreCompiled (accepted : Compiled C sorts sortEq (forwardBody moves body)) :
    Compiled C sorts sortEq body :=
  restoreWithHeader moves (originalHeaders moves accepted.headers) accepted (roundTripHeaders moves accepted.headers).symm

theorem adaptive_check_replays (accepted : Compiled C sorts sortEq body) :
    check (forwardBody moves body) C sorts sortEq = some (transportCompiled moves accepted) :=
  check_replay _ (transportCompiled moves accepted)

theorem adaptive_check_reflects (accepted : Compiled C sorts sortEq (forwardBody moves body)) :
    check body C sorts sortEq = some (restoreCompiled moves accepted) :=
  check_replay _ (restoreCompiled moves accepted)

/-- Complete adaptive acceptance is invariant under arbitrary small
    nested external branch bijections, including guards at every
    argument prefix and both checked endpoints of each higher cell. -/
theorem adaptive_check_iff :
    (check (forwardBody moves body) C sorts sortEq).isSome ↔ (check body C sorts sortEq).isSome := by
  constructor
  · intro found
    exact Option.isSome_of_eq_some (adaptive_check_reflects moves ((check (forwardBody moves body) C sorts sortEq).get found))
  · intro found
    exact Option.isSome_of_eq_some (adaptive_check_replays moves ((check body C sorts sortEq).get found))

theorem restore_transport_compiled (accepted : Compiled C sorts sortEq body) :
    restoreCompiled moves (transportCompiled moves accepted) = accepted :=
  Option.some.inj ((adaptive_check_reflects moves (transportCompiled moves accepted)).symm.trans (check_replay _ accepted))

theorem transport_restore_compiled (accepted : Compiled C sorts sortEq (forwardBody moves body)) :
    transportCompiled moves (restoreCompiled moves accepted) = accepted :=
  Option.some.inj ((adaptive_check_replays moves (restoreCompiled moves accepted)).symm.trans (check_replay _ accepted))

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.ExternalBranchTransport
