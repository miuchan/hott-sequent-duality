import CubicalLexicalDirectAscriptionAliases
import CubicalLexicalDirectCriticalPeaks

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

private theorem named_term_terminal (host : Host) {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} (label : Nat) (after : CutSource scope decls)
    (step : ContextStep (withEndpointRepair host) (.name label) after) : False := by
  cases step with
  | root move =>
    rcases move with (principal | fusion) | bridge
    · cases principal
    · cases fusion
    · cases bridge with
      | toEndpoint fork _ => cases fork.betaShape
      | toBeta fork _ =>
        obtain ⟨_, _, equation⟩ := fork.endpointShape
        cases equation

/-- A checked naming ascription over a leaf cannot take an endpoint
bridge back to a cut. Such a cut and its ascription weigh at least three. -/
theorem ascribed_name_terminal (host : Host) {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} (written : Expr .formation count scope.dimensionCount)
    (label : Nat) (after : CutSource scope decls) :
    ¬ ContextStep (withEndpointRepair host) (.ascribeBuilt written (.name label)) after := by
  intro step
  cases step with
  | ascribeBuilt _ inner => exact named_term_terminal host label _ inner
  | root move =>
    rcases move with (principal | fusion) | bridge
    · cases principal
    · cases fusion
    · cases bridge with
      | toEndpoint fork _ => cases fork.betaShape
      | toBeta fork shorter =>
        have heavier := reductionWeight_pos fork.line
        have betaWeight := congrArg reductionWeight fork.betaShape
        simp only [reductionWeight] at betaWeight shorter
        omega

private theorem terminal_paths_eq {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {rule : RootRelation} {before after : CutSource scope decls}
    (terminal : ∀ next, ¬ ContextStep rule before next) (path : ContextSteps rule before after) :
    before = after := by
  cases path with
  | refl => rfl
  | more step _ => exact (terminal _ step).elim

/-- Different successful names for a single endpoint formation give
two literal normal forms with the same accepted readback. This peak
persists even in the relation with the checked β/endpoint bridge. -/
theorem exists_unjoined_endpoint_aliases :
    ∃ (host : Host) (decls : VariableDeclarations (Telescope.empty PresheafNat.terminal))
      (source left right : CutSource (Telescope.empty PresheafNat.terminal) decls)
      (reading : InferredMember PresheafNat.terminal),
      PrincipalRoot host source left ∧ PrincipalRoot host source right ∧
      observe host left = some reading ∧ observe host right = some reading ∧
      (∀ next, ¬ ContextStep (withEndpointRepair host) left next) ∧
      (∀ next, ¬ ContextStep (withEndpointRepair host) right next) ∧
      ¬ ∃ common, ContextSteps (withEndpointRepair host) left common ∧
        ContextSteps (withEndpointRepair host) right common := by
  obtain ⟨host, decls, source, reading, leftRoot, rightRoot, leftReading, _, _, _, _, _, _, _⟩ :=
    PrincipalPathPeakExample.exists_declared_endpoint_alias_peak
  let left : CutSource _ decls := .ascribeBuilt (.name 1) (.name 7)
  let right : CutSource _ decls := .ascribeBuilt (.name 2) (.name 7)
  have leftTerminal := ascribed_name_terminal (decls := decls) host (.name 1) 7
  have rightTerminal := ascribed_name_terminal (decls := decls) host (.name 2) 7
  have rightReading := (rightRoot.toEquality.observe_eq.symm.trans leftRoot.toEquality.observe_eq).trans leftReading
  refine ⟨host, decls, source, left, right, reading, leftRoot, rightRoot, leftReading, rightReading,
    leftTerminal, rightTerminal, ?_⟩
  rintro ⟨common, leftPath, rightPath⟩
  have same := (terminal_paths_eq leftTerminal leftPath).trans (terminal_paths_eq rightTerminal rightPath).symm
  have codeNames := congrArg (fun node : CutSource _ decls =>
    match node with
    | .ascribeBuilt (.name label) _ => label
    | _ => 0) same
  exact (by decide : (1 : Nat) ≠ 2) codeNames

theorem exists_failed_endpoint_root_criterion :
    ∃ host : Host, ¬ RootContextPeaks (withEndpointRepair host) := by
  obtain ⟨host, _, _, _, _, _, first, next, _, _, _, _, unjoined⟩ := exists_unjoined_endpoint_aliases
  exact ⟨host, fun peaks => unjoined (peaks (.inl (.inl first)) (.root (.inl (.inl next))))⟩

/-- The same concrete accepted peak has a literal directed join
when the name rule is added. The new edge keeps the complete
compiled certificate of the endpoint. -/
theorem exists_repaired_endpoint_aliases :
    ∃ (host : Host) (decls : VariableDeclarations (Telescope.empty PresheafNat.terminal))
      (source left right : CutSource (Telescope.empty PresheafNat.terminal) decls),
      let rule := withAscriptionAliases (withEndpointRepair host) host nameRank
      ContextStep rule source left ∧ ContextStep rule source right ∧ ContextStep rule right left ∧
        compile host left = compile host right := by
  obtain ⟨host, decls, source, _, leftRoot, rightRoot, _, _, _, _, leftType, rightType, operand, chosen⟩ :=
    PrincipalPathPeakExample.exists_declared_endpoint_alias_peak
  have rename := AscriptionAliasRoot.changeType (rank := nameRank) rightType leftType operand chosen
    (show (1 : Nat) < 2 by decide)
  exact ⟨host, decls, source, _, _, .root (.inl (.inl (.inl leftRoot))),
    .root (.inl (.inl (.inl rightRoot))), .root (.inr rename), rename.compile_eq.symm⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
