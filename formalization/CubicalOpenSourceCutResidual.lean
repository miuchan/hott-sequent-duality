import CubicalOpenSourceCutReduction

namespace NatCubical.Glue.Sections.ComposedKanInference.NestedSystems.OpenPrograms

open BoundSides (Dimension)

variable {Γ Δ : List Family} {family : Family} {d e : Nat}

def MixedSubstitution.actLines (morphism : MixedSubstitution Γ Δ d e) (lines : OpenLines Γ family d) :
    OpenLines Δ family e := (lines.reindex morphism.cube).substVars morphism.ordinary

def MixedSubstitution.actPoints (morphism : MixedSubstitution Γ Δ d e) (points : OpenPoints Γ family d) :
    OpenPoints Δ family e := (points.reindex morphism.cube).substVars morphism.ordinary

def MixedSubstitution.liftDimension (morphism : MixedSubstitution Γ Δ d e) :
    MixedSubstitution Γ Δ (d+1) (e+1) :=
  ⟨morphism.cube.lift, OrdinarySubstitution.weakenDimension morphism.ordinary⟩

mutual

/-- The mapped source has the corresponding literal redex. Contracting
it gives the same checked observations as mapping the original reduct. -/
theorem SourceCutStep.mixedResidual : ∀ {Γ family d} {first next : OpenExpr Γ family d},
    SourceCutStep first next → ∀ {Δ e} (morphism : MixedSubstitution Γ Δ d e),
      ∃ residual, SourceCutStep (morphism.act first) residual ∧ residual.Same (morphism.act next)
  | _, _, _, _, _, .principal argument body, _, _, morphism => by
    refine ⟨_, .principal (morphism.act argument) ((morphism.liftOrdinary _).act body), ?_⟩
    exact OpenExpr.Same.of_observe (fun env {_} probe =>
      ((argument.strictCutReduct_mixed body morphism).observe env probe).symm)
  | _, _, _, _, _, .unary rule child, _, _, morphism => by
    obtain ⟨result, move, same⟩ := child.mixedResidual morphism
    exact ⟨.unary rule result, .unary rule move, OpenExpr.Same.unary rule same⟩
  | _, _, _, _, _, .binaryLeft rule right child, _, _, morphism => by
    obtain ⟨result, move, same⟩ := child.mixedResidual morphism
    exact ⟨.binary rule result (morphism.act right), .binaryLeft rule (morphism.act right) move,
      OpenExpr.Same.binary rule same (OpenExpr.Same.refl (morphism.act right))⟩
  | _, _, _, _, _, .binaryRight rule left child, _, _, morphism => by
    obtain ⟨result, move, same⟩ := child.mixedResidual morphism
    exact ⟨.binary rule (morphism.act left) result, .binaryRight rule (morphism.act left) move,
      OpenExpr.Same.binary rule (OpenExpr.Same.refl (morphism.act left)) same⟩
  | _, family, _, _, _, .cap base sides child, _, _, morphism => by
    obtain ⟨result, move, same⟩ := child.mixedResidual morphism
    let site := family.context.rename base morphism.cube.lift
    exact ⟨.compose site result (morphism.actLines sides), .cap site (morphism.actLines sides) move,
      OpenExpr.Same.compose rfl same (OpenLines.Same.refl (morphism.actLines sides))⟩
  | _, family, _, _, _, .sides base cap child, _, _, morphism => by
    obtain ⟨result, move, same⟩ := child.mixedResidual morphism
    let site := family.context.rename base morphism.cube.lift
    exact ⟨.compose site (morphism.act cap) result, .sides site (morphism.act cap) move,
      OpenExpr.Same.compose rfl (OpenExpr.Same.refl (morphism.act cap)) same⟩
  | _, family, _, _, _, .points base child, _, _, morphism => by
    obtain ⟨result, move, same⟩ := child.mixedResidual morphism
    let site := family.context.rename base morphism.cube
    exact ⟨.system site result, .points site move, OpenExpr.Same.system rfl same⟩
  | _, _, _, _, _, @SourceCutStep.cutArgument _ source _ _ _ _ body child, _, _, morphism => by
    obtain ⟨result, move, same⟩ := child.mixedResidual morphism
    let continuation := (morphism.liftOrdinary source).act body
    exact ⟨.cut result continuation, .cutArgument continuation move,
      OpenExpr.Same.cut same (OpenExpr.Same.refl continuation)⟩
  | _, _, _, _, _, @SourceCutStep.cutBody _ source _ _ argument _ _ child, _, _, morphism => by
    obtain ⟨result, move, same⟩ := child.mixedResidual (morphism.liftOrdinary source)
    exact ⟨.cut (morphism.act argument) result, .cutBody (morphism.act argument) move,
      OpenExpr.Same.cut (OpenExpr.Same.refl (morphism.act argument)) same⟩

theorem SourceLineCutStep.mixedResidual : ∀ {Γ family d} {first next : OpenLines Γ family d},
    SourceLineCutStep first next → ∀ {Δ e} (morphism : MixedSubstitution Γ Δ d e),
      ∃ residual, SourceLineCutStep (morphism.actLines first) residual ∧ residual.Same (morphism.actLines next)
  | _, _, _, _, _, .head guard tail child, _, _, morphism => by
    obtain ⟨result, move, same⟩ := child.mixedResidual morphism.liftDimension
    let face := guard.subst morphism.cube
    exact ⟨.cons face result (morphism.actLines tail), .head face (morphism.actLines tail) move,
      OpenLines.Same.cons rfl same (OpenLines.Same.refl (morphism.actLines tail))⟩
  | _, _, _, _, _, .tail guard body child, _, _, morphism => by
    obtain ⟨result, move, same⟩ := child.mixedResidual morphism
    let face := guard.subst morphism.cube
    let side := morphism.liftDimension.act body
    exact ⟨.cons face side result, .tail face side move,
      OpenLines.Same.cons rfl (OpenExpr.Same.refl side) same⟩

theorem SourcePointCutStep.mixedResidual : ∀ {Γ family d} {first next : OpenPoints Γ family d},
    SourcePointCutStep first next → ∀ {Δ e} (morphism : MixedSubstitution Γ Δ d e),
      ∃ residual, SourcePointCutStep (morphism.actPoints first) residual ∧ residual.Same (morphism.actPoints next)
  | _, _, _, _, _, .head guard tail child, _, _, morphism => by
    obtain ⟨result, move, same⟩ := child.mixedResidual morphism
    let face := guard.subst morphism.cube
    exact ⟨.cons face result (morphism.actPoints tail), .head face (morphism.actPoints tail) move,
      OpenPoints.Same.cons rfl same (OpenPoints.Same.refl (morphism.actPoints tail))⟩
  | _, _, _, _, _, .tail guard body child, _, _, morphism => by
    obtain ⟨result, move, same⟩ := child.mixedResidual morphism
    let face := guard.subst morphism.cube
    exact ⟨.cons face (morphism.act body) result, .tail face (morphism.act body) move,
      OpenPoints.Same.cons rfl (OpenExpr.Same.refl (morphism.act body)) same⟩

end

end NatCubical.Glue.Sections.ComposedKanInference.NestedSystems.OpenPrograms
