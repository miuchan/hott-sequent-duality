import CubicalParameterPathExtensions
import CubicalParameterSuppliedEliminators

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterRaw

open NatCubical.SimpleFunctions (ReductionJoin)

/-- The new supplied eliminator can neither contract a bare
introduction nor compete with a Path contraction on a written abstraction. -/
theorem suppliedPathExtension (registry : Conversions) :
    PathRuleExtension registry (suppliedEliminatorRule registry) where
  includes move := .inl (.inl move)
  preserves := suppliedEliminator_preserves registry
  noBareIntroduction shaped move := by
    rcases move with ((((principal | administrative) | introMove) | beta) | supplied)
    · cases principal <;> rename_i step <;> cases step <;> cases shaped
    · cases administrative <;> cases shaped
    · cases introMove
      cases shaped
    · cases beta
      cases shaped
    · cases supplied with
      | computed head checked => cases checked <;> cases shaped <;> cases head
  pathOnly path move := by
    rcases move with ((((principal | administrative) | introMove) | beta) | supplied)
    · cases principal with
      | path found => exact found
      | _ => rename_i impossible; cases impossible
    · cases administrative
    · cases introMove
    · cases beta
    · cases supplied with
      | computed shaped checked => cases path <;> cases shaped

theorem PathRootStep.join_supplied_operand {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {operand rebuilt left : ParameterRaw scope} {position : WrittenPosition scope}
    (path : PathRootStep (.pathApply operand position) left)
    (inside : SuppliedEliminatorStep registry operand rebuilt) :
    ReductionJoin (SuppliedEliminatorStep registry) left (.pathApply rebuilt position) :=
  path.join_operand_for (suppliedPathExtension registry).path_move
    (suppliedPathExtension registry).noBareIntroduction inside

theorem PathRootStep.checked_supplied_join {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {source left right : ParameterRaw scope} {input : Typed scope}
    (path : PathRootStep source left) (other : SuppliedEliminatorStep registry source right)
    (accepted : ParameterElaborates registry source input)
    (values : PathEndpointValuesUnder (suppliedEliminatorRule registry) source) :
    ReductionJoin (SuppliedEliminatorStep registry) left right :=
  (suppliedPathExtension registry).join_path_peak path other accepted values

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterRaw
