import CubicalLexicalDirectAliasPeaks
import CubicalLexicalDirectFormationRank
import CubicalParameterPathPeaks

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open BoundSides (Dimension)
open Lexical (SubstitutionContext)
open DependentPaths (endpointSite)
open SimpleFunctions (ReductionJoin)

variable {context : Presheaf.{0}} {scope : Telescope context count}
variable {decls : VariableDeclarations scope} {host : Host}
variable {family : Expr .formation count (scope.dimensionCount + 1)}
variable {lower upper : CutSource scope decls}
variable {body : CutSource scope.dimension decls.dimensionExtension}
variable {position : Dimension scope.dimensionCount}

local notation "repaired" => withAscriptionAliases (withEndpointRepair host) host writtenFormationRank

/-- A single element in any cube of the context makes the actual endpoint
side unique. -/
theorem endpointSide_unique {first next : Bool} (site : context.At d)
    (atFirst : Geometry.AtEndpoint (WrittenPosition.ofScoped scope position) first)
    (atNext : Geometry.AtEndpoint (WrittenPosition.ofScoped scope position) next) :
    first = next := by
  cases first <;> cases next
  · rfl
  · exact (ParameterRaw.EndpointGeometry.not_both_at_site site atFirst atNext).elim
  · exact (ParameterRaw.EndpointGeometry.not_both_at_site site atNext atFirst).elim
  · rfl

/-- The two endpoint equations hold simultaneously exactly when the
context presheaf has no elements at any cube. -/
theorem bothEndpoints_iff_pointwiseEmpty :
    (Geometry.AtEndpoint (WrittenPosition.ofScoped scope position) false ∧
      Geometry.AtEndpoint (WrittenPosition.ofScoped scope position) true) ↔
      ∀ {d}, context.At d → False := by
  constructor
  · rintro ⟨atZero, atOne⟩ d site
    exact ParameterRaw.EndpointGeometry.not_both_at_site site atZero atOne
  · intro empty
    exact ⟨ParameterRaw.EndpointGeometry.at_both_in_empty_context empty _ false,
      ParameterRaw.EndpointGeometry.at_both_in_empty_context empty _ true⟩

/-- Both accepted computed-Path beta witnesses contract to the same
written dimension cut. -/
theorem principal_computedPath_root_peak {left right : CutSource scope decls}
    (first : PrincipalRoot host (.pathApply (.pathAbstract body) position) left)
    (next : PrincipalRoot host (.pathApply (.pathAbstract body) position) right) :
    ReductionJoin (ContextStep repaired) left right := by
  cases first
  cases next
  exact ReductionJoin.refl _ _

/-- Replay the existing endpoint repair in the enlarged reduction. The
two derivations retained by the fork may have been checked independently. -/
theorem CheckedEndpointFork.join_withFormationAliases {beta endpoint : CutSource scope decls}
    (fork : CheckedEndpointFork host beta endpoint) :
    ReductionJoin (ContextStep repaired) beta endpoint := by
  by_cases shorter : endpoint.reductionWeight ≤ beta.reductionWeight
  · exact ⟨endpoint, .single (.root (.inl (.inr (.toEndpoint fork shorter)))), .refl endpoint⟩
  · exact ⟨beta, .refl beta, .single (.root (.inl (.inr (.toBeta fork (Nat.lt_of_not_ge shorter)))))⟩

/-- With a common beta target, any endpoint that is heavier than beta
can first take the reverse repair to beta, then join the other endpoint. -/
theorem CheckedEndpointFork.endpoints_join_via_beta {beta left right : CutSource scope decls}
    (first : CheckedEndpointFork host beta left) (next : CheckedEndpointFork host beta right)
    (heavier : beta.reductionWeight < left.reductionWeight ∨ beta.reductionWeight < right.reductionWeight) :
    ReductionJoin (ContextStep repaired) left right := by
  rcases heavier with onLeft | onRight
  · obtain ⟨common, fromBeta, fromRight⟩ := next.join_withFormationAliases
    have fromLeft : ContextSteps repaired left beta := .single (.root (.inl (.inr (.toBeta first onLeft))))
    exact ⟨common, fromLeft.trans fromBeta, fromRight⟩
  · obtain ⟨common, fromBeta, fromLeft⟩ := first.join_withFormationAliases
    have fromRight : ContextSteps repaired right beta := .single (.root (.inl (.inr (.toBeta next onRight))))
    exact ⟨common, fromLeft, fromRight.trans fromBeta⟩

/-- A pointwise empty context also makes both literal endpoint
specialization maps equal. -/
theorem endpointSite_eq_of_pointwiseEmpty (empty : ∀ {d}, context.At d → False)
    (first next : Bool) : endpointSite context first = endpointSite context next := by
  apply Map.equal_of_apply_eq
  intro d site
  exact (empty site).elim

/-- The only geometric exception to the declared-Path root joins consists
of two genuinely opposite endpoint reductions in a pointwise empty cube
context. The two residual ascriptions retain their actual expressions. -/
def OppositeEndpointPeak
    (scope : Telescope context count) {decls : VariableDeclarations scope}
    (position : Dimension scope.dimensionCount) (lower upper left right : CutSource scope decls) : Prop :=
  ∃ (first next : Bool) (leftCode rightCode : Expr .formation count scope.dimensionCount),
    first ≠ next ∧
    Geometry.AtEndpoint (WrittenPosition.ofScoped scope position) first ∧
    Geometry.AtEndpoint (WrittenPosition.ofScoped scope position) next ∧
    left = .ascribeBuilt leftCode (if first then upper else lower) ∧
    right = .ascribeBuilt rightCode (if next then upper else lower)

theorem OppositeEndpointPeak.pointwiseEmpty {left right : CutSource scope decls}
    (fork : OppositeEndpointPeak scope position lower upper left right) :
    ∀ {d}, context.At d → False := by
  obtain ⟨_, _, _, _, distinct, atFirst, atNext, _, _⟩ := fork
  intro d site
  exact distinct (endpointSide_unique site atFirst atNext)

/-- Declared beta witnesses agree literally. Beta and endpoint witnesses
use the checked endpoint repair. Two witnesses selecting the same
endpoint align their independently inferred family before applying the
injective rank to the written endpoint aliases. The residual case has two
distinct endpoint bodies, each resulting ascription at most as heavy as beta. -/
theorem principal_declaredPath_root_peak_or_opposite {left right : CutSource scope decls}
    (first : PrincipalRoot host (.pathApply (.pathAt family lower upper body) position) left)
    (next : PrincipalRoot host (.pathApply (.pathAt family lower upper body) position) right) :
    ReductionJoin (ContextStep repaired) left right ∨
      (OppositeEndpointPeak scope position lower upper left right ∧ lower ≠ upper ∧
        left.reductionWeight ≤
          (CutSource.cut (SubstitutionContext.singleDimension decls position) (.ascribeBuilt family body)).reductionWeight ∧
        right.reductionWeight ≤
          (CutSource.cut (SubstitutionContext.singleDimension decls position) (.ascribeBuilt family body)).reductionWeight) := by
  cases first with
  | declaredPath firstFamily firstLow firstHigh firstBody firstBoundary _ =>
    cases next with
    | declaredPath => exact .inl (ReductionJoin.refl _ _)
    | endpoint nextFamily nextLow nextHigh nextBody nextBoundary _ nextSide nextEnd nextType =>
      let fork : CheckedEndpointFork host _ _ :=
        ⟨family, lower, upper, body, position,
          .declaredPath firstFamily firstLow firstHigh firstBody firstBoundary position,
          .endpoint nextFamily nextLow nextHigh nextBody nextBoundary position nextSide nextEnd nextType,
          rfl, ⟨_, _, rfl⟩⟩
      exact .inl fork.join_withFormationAliases
  | endpoint firstFamily firstLow firstHigh firstBody firstBoundary _ firstSide firstEnd firstType =>
    cases next with
    | declaredPath nextFamily nextLow nextHigh nextBody nextBoundary _ =>
      let fork : CheckedEndpointFork host _ _ :=
        ⟨family, lower, upper, body, position,
          .declaredPath nextFamily nextLow nextHigh nextBody nextBoundary position,
          .endpoint firstFamily firstLow firstHigh firstBody firstBoundary position firstSide firstEnd firstType,
          rfl, ⟨_, _, rfl⟩⟩
      exact .inl fork.join_withFormationAliases.symm
    | endpoint nextFamily nextLow nextHigh nextBody nextBoundary _ nextSide nextEnd nextType =>
      by_cases side : firstSide = nextSide
      · subst nextSide
        have sameFamily := Option.some.inj (firstFamily.accepts.symm.trans nextFamily.accepts)
        cases sameFamily
        exact .inl (declaredPath_sameEndpoint_join (withEndpointRepair host) writtenFormationRank_inj
          firstLow firstHigh firstBoundary firstSide firstType nextType)
      · let firstFork := checkedDeclaredPathFork firstFamily firstLow firstHigh firstBody firstBoundary
          position firstSide firstEnd firstType
        let nextFork := checkedDeclaredPathFork nextFamily nextLow nextHigh nextBody nextBoundary
          position nextSide nextEnd nextType
        by_cases sameBody : lower = upper
        · have sameFamily := Option.some.inj (firstFamily.accepts.symm.trans nextFamily.accepts)
          cases sameFamily
          have empty : ∀ {d}, context.At d → False := fun site => side (endpointSide_unique site firstEnd nextEnd)
          have sameMap := endpointSite_eq_of_pointwiseEmpty empty nextSide firstSide
          have nextAtSame := nextType
          rw [sameMap] at nextAtSame
          have joins := declaredPath_sameEndpoint_join (withEndpointRepair host) writtenFormationRank_inj
            firstLow firstHigh firstBoundary firstSide firstType nextAtSame
          have sameSelected : (if firstSide then upper else lower) = (if nextSide then upper else lower) := by
            rw [sameBody]
            simp
          exact .inl ((congrArg (ReductionJoin (ContextStep repaired) _)
            (congrArg (CutSource.ascribeBuilt _) sameSelected)).mp joins)
        · by_cases heavyFirst : body.reductionWeight + 1 + 1 <
              (if firstSide then upper else lower).reductionWeight + 1
          · exact .inl (firstFork.endpoints_join_via_beta nextFork (.inl heavyFirst))
          · by_cases heavyNext : body.reductionWeight + 1 + 1 <
                (if nextSide then upper else lower).reductionWeight + 1
            · exact .inl (firstFork.endpoints_join_via_beta nextFork (.inr heavyNext))
            · exact .inr ⟨⟨firstSide, nextSide, _, _, side, firstEnd, nextEnd, rfl, rfl⟩, sameBody,
                Nat.le_of_not_gt heavyFirst, Nat.le_of_not_gt heavyNext⟩

theorem principal_declaredPath_root_peak_cases {left right : CutSource scope decls}
    (first : PrincipalRoot host (.pathApply (.pathAt family lower upper body) position) left)
    (next : PrincipalRoot host (.pathApply (.pathAt family lower upper body) position) right) :
    ReductionJoin (ContextStep repaired) left right ∨
      OppositeEndpointPeak scope position lower upper left right := by
  rcases principal_declaredPath_root_peak_or_opposite first next with joined | opposite
  · exact .inl joined
  · exact .inr opposite.1

/-- Any inhabited cube of the actual telescope suffices to join every
pair of accepted principal root steps at a declared Path application. -/
theorem principal_declaredPath_root_peak {left right : CutSource scope decls}
    (site : context.At d)
    (first : PrincipalRoot host (.pathApply (.pathAt family lower upper body) position) left)
    (next : PrincipalRoot host (.pathApply (.pathAt family lower upper body) position) right) :
    ReductionJoin (ContextStep repaired) left right := by
  rcases principal_declaredPath_root_peak_cases first next with joined | fork
  · exact joined
  · exact (fork.pointwiseEmpty site).elim

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
