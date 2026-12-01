import CubicalOpenSourceSupport
import CubicalOpenSourceReadbackLiteral
import CubicalOpenSourceStrictAction

namespace NatCubical.Glue.Sections.ComposedKanInference.NestedSystems.OpenPrograms

open BoundSides (CubeSub)
open SimpleFunctions (ReductionPath)

variable {Γ : List Family} {family : Family} {d e : Nat}

/-- Signed substitution transports an actual step of either kind
when its corresponding literal code hypotheses hold. -/
theorem SourceComputationStep.reindex_literal {first next : OpenExpr Γ family d}
    (move : SourceComputationStep first next) (map : CubeSub d e)
    (strict : first.Strict) (faithful : first.FaithfulAt e) :
    SourceComputationStep (first.reindex map) (next.reindex map) :=
  move.elim (fun cut => .inl (cut.reindex_literal strict map))
    (fun read => .inr (read.reindex_literal map faithful))

private theorem zero_readSize_atom (term : OpenExpr Γ family d) (zero : term.readSize = 0)
    (present : (term.selectClosed PartialEnvironment.empty).isSome = true) :
    ∃ code, term = .closed (.ordinary (.given code)) := by
  cases term with
  | var name => simp [OpenExpr.selectClosed, PartialEnvironment.empty] at present
  | closed expression =>
    cases expression with
    | ordinary program =>
      cases program with
      | given code => exact ⟨code, rfl⟩
      | _ => simp [OpenExpr.readSize] at zero
    | _ => simp [OpenExpr.readSize] at zero
  | _ => simp [OpenExpr.readSize] at zero

/-- Even in a nonempty ordinary context, a successful source read can
reach its exact atom. A zero-size term is already that atom by faithfulness. -/
theorem OpenExpr.reaches_closedRead (term : OpenExpr Γ family d) (faithful : FaithfulCodes family d)
    {code : family.Code d} (successful : term.closedRead = some code) :
    SourceComputationSteps term (.closed (.ordinary (.given code))) := by
  obtain ⟨_, selected, _⟩ := Option.bind_eq_some_iff.mp successful
  have present : (term.selectClosed PartialEnvironment.empty).isSome = true := by rw [selected]; rfl
  cases size : term.readSize with
  | succ n =>
    have positive : 0 < term.readSize := size.symm ▸ Nat.zero_lt_succ n
    exact .single (.inr (.principal term positive successful))
  | zero =>
    obtain ⟨atom, shape⟩ := zero_readSize_atom term size present
    rw [shape] at successful
    change some (family.codes.rename atom CubeSub.identity) = some code at successful
    have renamed := (family.codes.rename_denote atom CubeSub.identity).trans (family.type.family.total.identity _)
    have equality := faithful (renamed.symm.trans (congrArg family.codes.denote (Option.some.inj successful)))
    rw [shape, equality]
    exact .refl _

end NatCubical.Glue.Sections.ComposedKanInference.NestedSystems.OpenPrograms
