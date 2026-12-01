import CubicalLexicalDirectEndpointScriptRepair
import CubicalLexicalDirectKanScriptJoins
import CubicalLexicalDirectPathOperandPeaks

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open CutBoundary (PathPremises)
open DependentPaths (BoundaryMatches endpointSite)
open FormationCompiler (Derivation)
open Lexical (SubstitutionContext checkedEndpoints)
open Russell.UATransport (intervalProduct)
open SimpleFunctions (ReductionJoin)

variable {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
variable {decls : VariableDeclarations scope} {host : Host} {rule : RootRelation}

def IncludesEndpointRepair (rule : RootRelation) (host : Host) : Prop :=
  ∀ {localContext : Presheaf.{0}} {localCount : Nat} {localScope : Telescope localContext localCount}
    {localDecls : VariableDeclarations localScope} {before after : CutSource localScope localDecls},
    EndpointRepairRoot host before after → rule.moves before after

/-- Recompute the orientation from the two replayed, actually
written terms. Equality of weights still selects the endpoint. -/
theorem CheckedEndpointFork.joinFor {beta endpoint : CutSource scope decls}
    (fork : CheckedEndpointFork host beta endpoint) (includes : IncludesEndpointRepair rule host) :
    ReductionJoin (ContextStep rule) beta endpoint := by
  by_cases shorter : endpoint.reductionWeight ≤ beta.reductionWeight
  · exact ⟨endpoint, .single (.root (includes (.toEndpoint fork shorter))), .refl _⟩
  · exact ⟨beta, .refl _, .single (.root (includes (.toBeta fork (Nat.lt_of_not_ge shorter))))⟩

section Recheck

variable {firstFamily nextFamily : Expr .formation count (scope.dimensionCount + 1)}
variable {lower upper : CutSource scope decls}
variable {body nextBody : CutSource scope.dimension decls.dimensionExtension}
variable {ambient : Lexical.TypeReading (intervalProduct context)}
variable {low high : SurfaceReading scope} {lineRead : SurfaceReading scope.dimension}

/-- Recheck the actual ascribed line, allowing both its written
annotation and its raw operand to change. Equality of the checked
ascriptions recovers the same literal ambient and same converted
line section, which keeps the original endpoint and boundary data. -/
theorem replayAscribedPathLine
    (formed : Forms host scope.dimension decls.dimensionExtension firstFamily ambient)
    (bodyAt : Derives host body lineRead)
    (boundary : PathPremises host.lexical ambient.expected.form low high lineRead)
    (moved : ContextualEquality host (.ascribeBuilt firstFamily body) (.ascribeBuilt nextFamily nextBody)) :
    ∃ (nextMetadata : Option (ExpectedType.StandardPathHead ambient.expected)) (nextRead : SurfaceReading scope.dimension),
      Forms host scope.dimension decls.dimensionExtension nextFamily ⟨ambient.expected, nextMetadata⟩ ∧
      Derives host nextBody nextRead ∧
      Nonempty (PathPremises host.lexical ambient.expected.form low high nextRead) := by
  obtain ⟨actual, nextAt, readEq⟩ := moved.transport (.ascribeBuilt formed bodyAt boundary.lineChecked)
  have equation := nextAt.accepts
  rw [eliminate.eq_3 host (intervalProduct context) count scope.dimension decls.dimensionExtension nextFamily nextBody] at equation
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at equation
  obtain ⟨proposed, proposedAt, nextRead, nextBodyAt, selected, chosen, rfl⟩ := equation
  have readings := (SurfaceAt.literalReading boundary.line).symm.trans (readEq.trans (SurfaceAt.literalReading selected))
  have expected : ambient.expected = proposed.expected := congrArg inferredExpected readings
  obtain ⟨native, metadata⟩ := proposed
  change ambient.expected = native at expected
  subst native
  have sameSection : boundary.line.member = selected.member :=
    eq_of_heq ((InferredMember.mk.injEq ..).mp readings).2.1
  have holds : BoundaryMatches selected.member (checkedEndpoints ambient.expected.form boundary.low boundary.high) :=
    sameSection ▸ boundary.fits
  exact ⟨metadata, nextRead, (infer_iff host scope.dimension decls.dimensionExtension _ _).mp proposedAt,
    eliminate_reflects host _ _ nextBodyAt,
    ⟨⟨boundary.low, boundary.high, selected, boundary.lowChecked, boundary.highChecked, chosen,
      boundary.boundary, boundary.offered, holds⟩⟩⟩

end Recheck

/-- When the competing step below the beta cut retains a checked
type ascription, replay both declared Path choices with that exact
selected line. This covers a line body step and a change of family
spelling with the same checked formation. -/
theorem CheckedEndpointFork.betaAscription_join {beta endpoint : CutSource scope decls}
    (fork : CheckedEndpointFork host beta endpoint) (includes : IncludesEndpointRepair rule host)
    {nextFamily : Expr .formation count (scope.dimensionCount + 1)}
    {nextBody : CutSource scope.dimension decls.dimensionExtension}
    (checked : ContextualEquality host (.ascribeBuilt fork.family fork.line) (.ascribeBuilt nextFamily nextBody)) :
    ReductionJoin (ContextStep rule) endpoint
      (.cut (SubstitutionContext.singleDimension decls fork.position) (.ascribeBuilt nextFamily nextBody)) := by
  rcases fork with ⟨family, lower, upper, body, position, _, endpointStep, _, endpointShape⟩
  obtain ⟨written, operand, rfl⟩ := endpointShape
  cases endpointStep with
  | endpoint formed lowAt highAt bodyAt boundary _ side atEnd endpointAt =>
    obtain ⟨_, _, nextFamilyAt, nextBodyAt, ⟨replayed⟩⟩ := replayAscribedPathLine formed bodyAt boundary checked
    exact (checkedDeclaredPathFork nextFamilyAt lowAt highAt nextBodyAt replayed position side atEnd endpointAt).joinFor
      includes |>.symm

/-- The endpoint-side proper step replays the selected endpoint
only. The original beta reduct is stationary. The replayed fork
chooses its direction from the actual new endpoint weight. -/
theorem CheckedEndpointFork.endpointBody_join {beta : CutSource scope decls}
    {written : Expr .formation count scope.dimensionCount} {body next : CutSource scope decls}
    (fork : CheckedEndpointFork host beta (.ascribeBuilt written body))
    (includes : IncludesEndpointRepair rule host) (sound : RootSound rule host)
    (steps : ContextSteps rule body next) :
    ReductionJoin (ContextStep rule) beta (.ascribeBuilt written next) := by
  rcases fork with ⟨family, lower, upper, line, position, _, endpointStep, betaShape, _⟩
  subst beta
  cases endpointStep with
  | endpoint formed lowAt highAt bodyAt boundary _ side atEnd endpointAt =>
    let nextLower := if side then lower else next
    let nextUpper := if side then next else upper
    have selected : (if side then nextUpper else nextLower) = next := by cases side <;> rfl
    have lowerSteps : ContextSteps rule lower nextLower := by
      cases side
      · exact steps
      · exact .refl _
    have upperSteps : ContextSteps rule upper nextUpper := by
      cases side
      · exact .refl _
      · exact steps
    obtain ⟨replayedBeta, _⟩ := declaredPath_beta_operands sound formed lowAt highAt bodyAt boundary position
      lowerSteps upperSteps (.refl _)
    obtain ⟨replayedEndpoint, _⟩ := declaredPath_endpoint_operands sound formed lowAt highAt bodyAt boundary position
      side atEnd endpointAt lowerSteps upperSteps (.refl _)
    let replayed : CheckedEndpointFork host
        (.cut (SubstitutionContext.singleDimension decls position) (.ascribeBuilt family line))
        (.ascribeBuilt written (if side then nextUpper else nextLower)) :=
      ⟨family, nextLower, nextUpper, line, position, replayedBeta, replayedEndpoint, rfl, ⟨_, _, rfl⟩⟩
    exact selected ▸ replayed.joinFor includes

private def ascribedMoveView (rule : RootRelation) : {context : Presheaf.{0}} → {count : Nat} →
    {scope : Telescope context count} → {decls : VariableDeclarations scope} →
    CutSource scope decls → CutSource scope decls → Prop
  | _, _, _, _, .ascribeBuilt type body, target =>
    rule.moves (.ascribeBuilt type body) target ∨
      ∃ next, ContextStep rule body next ∧ target = .ascribeBuilt type next
  | _, _, _, _, _, _ => True

private theorem ascribed_move_view {source target : CutSource scope decls}
    (step : ContextStep rule source target) : ascribedMoveView rule source target := by
  cases step with
  | root chosen => cases source <;> first | exact .inl chosen | exact True.intro
  | ascribeBuilt _ child => exact .inr ⟨_, child, rfl⟩
  | _ => exact True.intro

/-- The proper beta-side case still outside this replay: its step
retains the dimension cut but no longer has a type ascription
immediately beneath it. -/
def EndpointCutResidual (rule : RootRelation) : {context : Presheaf.{0}} → {count : Nat} →
    {scope : Telescope context count} → {decls : VariableDeclarations scope} →
    CutSource scope decls → CutSource scope decls → Prop
  | _, _, _, _, .cut ctx body, target =>
    ∃ moved : CutSource ctx.source ctx.sourceDecls,
      rule.moves body moved ∧ target = .cut ctx moved ∧
        ∀ code child, moved ≠ .ascribeBuilt code child
  | _, _, _, _, _, _ => False

/-- A checked repair root commutes with every proper endpoint-body
step and every proper beta-side step preserving its typed ascription.
The alternatives name the actual competing root or the lost shell. -/
theorem EndpointRepairRoot.join_or_boundary {source left right : CutSource scope decls}
    (repair : EndpointRepairRoot host source left) (competing : ContextStep rule source right)
    (sound : RootSound rule host) (includes : IncludesEndpointRepair rule host) :
    ReductionJoin (ContextStep rule) left right ∨ rule.moves source right ∨ EndpointCutResidual rule source right := by
  cases repair with
  | toEndpoint fork _ =>
    have shape := fork.betaShape
    rw [shape] at competing
    rcases competing.cut_view with atCut | ⟨moved, inner, rfl⟩
    · exact .inr (.inl (shape.symm ▸ atCut))
    · by_cases retained : ∃ code child, moved = .ascribeBuilt code child
      · obtain ⟨_, _, rfl⟩ := retained
        exact .inl (fork.betaAscription_join includes (inner.toEquality sound))
      · have alternatives : rule.moves (.ascribeBuilt fork.family fork.line) moved ∨
            ∃ after, ContextStep rule fork.line after ∧ moved = .ascribeBuilt fork.family after :=
          ascribed_move_view inner
        have atRoot : rule.moves (.ascribeBuilt fork.family fork.line) moved := by
          rcases alternatives with root | ⟨after, _, shape⟩
          · exact root
          · exact (retained ⟨_, after, shape⟩).elim
        let target := CutSource.cut (SubstitutionContext.singleDimension decls fork.position) moved
        have escaped : EndpointCutResidual rule
            (.cut (SubstitutionContext.singleDimension decls fork.position) (.ascribeBuilt fork.family fork.line)) target :=
          ⟨moved, atRoot, rfl, fun code child same => retained ⟨code, child, same⟩⟩
        exact .inr (.inr ((congrArg (fun old => EndpointCutResidual rule old target) shape).mpr escaped))
  | toBeta fork _ =>
    obtain ⟨code, body, shape⟩ := fork.endpointShape
    subst source
    have viewed : rule.moves (.ascribeBuilt code body) right ∨
        ∃ next, ContextStep rule body next ∧ right = .ascribeBuilt code next :=
      ascribed_move_view competing
    rcases viewed with root | ⟨_, child, rfl⟩
    · exact .inr (.inl root)
    · exact .inl (fork.endpointBody_join includes sound (.single child))

/-- Analyze a repair at any script representative. The competing
step is replayed at the actual checked original fork, and a
literal join there reflects back into a directed script join. -/
theorem scriptEndpointRepair_join_or_boundary {source left right : CutSource scope decls}
    (repair : (scriptEndpointRepairRules host).moves source left) (competing : ContextStep rule source right)
    (replay : RootScriptReplay rule) (sound : RootSound rule host)
    (includes : ∀ {localContext : Presheaf.{0}} {localCount : Nat} {localScope : Telescope localContext localCount}
      {localDecls : VariableDeclarations localScope} {before after : CutSource localScope localDecls},
      (scriptEndpointRepairRules host).moves before after → rule.moves before after) :
    ScriptJoin rule left right ∨
      ∃ original actualRight, EndpointRepairRoot host original left ∧ ScriptEquivalent original source ∧
        ScriptEquivalent right actualRight ∧
        (rule.moves original actualRight ∨ EndpointCutResidual rule original actualRight) := by
  obtain ⟨original, checked, sourceScripts⟩ := repair
  obtain ⟨actualRight, actualStep, targetScripts⟩ :=
    competing.replayScriptRepresentative replay sourceScripts.symm
  have oldIncluded : IncludesEndpointRepair rule host := fun move => includes ⟨_, move, .refl _⟩
  rcases checked.join_or_boundary actualStep sound oldIncluded with joined | pending
  · have targetEq : scriptClass right = scriptClass actualRight :=
      Quotient.sound (s := scriptSetoid scope decls) targetScripts
    exact .inl ((ScriptJoin.iff_quotientJoin replay left right).mpr
      (targetEq.symm ▸ (ScriptJoin.ofJoin joined).quotient))
  · exact .inr ⟨original, actualRight, checked, sourceScripts, targetScripts, pending⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
