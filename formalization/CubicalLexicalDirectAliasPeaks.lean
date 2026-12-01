import CubicalLexicalDirectAscriptionAliases

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open BoundSides (Dimension)
open CutBoundary (PathPremises coerce_section_observation)
open DependentPaths (endpointSite)
open SimpleFunctions (ReductionJoin)

variable {context : Presheaf.{0}} {scope : Telescope context count}
variable {decls : VariableDeclarations scope} {host : Host} {rank : FormationRank}

/-- The body can change by any exact sequence before switching the
written ascription. Readback supplies the new checking derivation,
and the same conversion gives the selected member. -/
theorem ascriptionAlias_body_join (base : RootRelation) (sound : RootSound base host)
    {before after : Expr .formation count scope.dimensionCount} {goal : ExpectedType context}
    {oldPath newPath : Option (ExpectedType.StandardPathHead goal)} {body moved : CutSource scope decls}
    {original : SurfaceReading scope} {checked : SurfaceAt scope goal.form}
    (oldType : Forms host scope decls before ⟨goal, oldPath⟩)
    (newType : Forms host scope decls after ⟨goal, newPath⟩)
    (operand : Derives host body original)
    (chosen : original.coerce host.lexical.conversions goal.form = some checked)
    (smaller : rank after < rank before)
    (bodyPath : ContextSteps (withAscriptionAliases base host rank) body moved) :
    ReductionJoin (ContextStep (withAscriptionAliases base host rank))
      (.ascribeBuilt after body) (.ascribeBuilt before moved) := by
  obtain ⟨nextRead, nextAt, same⟩ := (bodyPath.toEquality (withAscriptionAliases_sound rank sound)).transport operand
  have observed := coerce_section_observation host.lexical.conversions goal.form nextRead
  rw [← same, ← coerce_section_observation host.lexical.conversions goal.form original, chosen,
    Option.map_some] at observed
  obtain ⟨_, nextChosen, _⟩ := Option.map_eq_some_iff.mp observed
  refine ⟨.ascribeBuilt after moved, ?_, ?_⟩
  · exact bodyPath.lift (CutSource.ascribeBuilt after) (fun move => .single (ContextStep.ascribeBuilt after move))
  · exact .single (.root (.inr (.changeType oldType newType nextAt nextChosen smaller)))

/-- A competing alias at the same root uses the same expected
formation. Injectivity at that scope suffices to join the two new
written annotations literally. -/
theorem AscriptionAliasRoot.sameRoot_join (base : RootRelation)
    (injective : ∀ {left right : Expr .formation count scope.dimensionCount}, rank left = rank right → left = right)
    {source left right : CutSource scope decls}
    (first : AscriptionAliasRoot host rank source left) (next : AscriptionAliasRoot host rank source right) :
    ReductionJoin (ContextStep (withAscriptionAliases base host rank)) left right := by
  cases first with
  | changeType oldFirst newFirst firstBody firstChosen _ =>
    cases next with
    | changeType oldNext newNext _ _ _ =>
      have same := Option.some.inj (oldFirst.accepts.symm.trans oldNext.accepts)
      have expected := congrArg Lexical.TypeReading.expected same
      cases expected
      exact ascriptions_join_of_separated_key base host rank newFirst newNext firstBody firstChosen injective

/-- All competitors to an alias join except for a competing base
root, which is returned at its actual source and target. -/
theorem AscriptionAliasRoot.contextual_peak {base : RootRelation} (sound : RootSound base host)
    (injective : ∀ {left right : Expr .formation count scope.dimensionCount}, rank left = rank right → left = right)
    {source left right : CutSource scope decls}
    (alias : AscriptionAliasRoot host rank source left)
    (competing : ContextStep (withAscriptionAliases base host rank) source right) :
    base.moves source right ∨ ReductionJoin (ContextStep (withAscriptionAliases base host rank)) left right := by
  cases alias with
  | changeType oldType newType operand chosen smaller =>
    cases competing with
    | root alternative =>
      rcases alternative with root | annotation
      · exact .inl root
      · exact .inr (AscriptionAliasRoot.sameRoot_join base injective
          (.changeType oldType newType operand chosen smaller) annotation)
    | ascribeBuilt _ bodyStep =>
      exact .inr (ascriptionAlias_body_join base sound oldType newType operand chosen smaller (.single bodyStep))

section Endpoint

variable {family : Expr .formation count (scope.dimensionCount + 1)}
variable {lower upper : CutSource scope decls}
variable {body : CutSource scope.dimension decls.dimensionExtension}
variable {ambient : Lexical.TypeReading (Russell.UATransport.intervalProduct context)}
variable {low high : SurfaceReading scope} {line : SurfaceReading scope.dimension}

/-- Two presentations of the same declared endpoint use the actual
chosen operand conversion. The annotation order joins them with a
single certified alias step when their written forms differ. -/
theorem declaredPath_sameEndpoint_join (base : RootRelation)
    (injective : ∀ {left right : Expr .formation count scope.dimensionCount}, rank left = rank right → left = right)
    (lowerAt : Derives host lower low) (upperAt : Derives host upper high)
    (boundary : PathPremises host.lexical ambient.expected.form low high line)
    (side : Bool) {left right : Expr .formation count scope.dimensionCount}
    (first : Forms host scope decls left ⟨⟨_, .pull ambient.expected.form (endpointSite context side)⟩, none⟩)
    (next : Forms host scope decls right ⟨⟨_, .pull ambient.expected.form (endpointSite context side)⟩, none⟩) :
    ReductionJoin (ContextStep (withAscriptionAliases base host rank))
      (.ascribeBuilt left (if side then upper else lower)) (.ascribeBuilt right (if side then upper else lower)) := by
  cases side
  · exact ascriptions_join_of_separated_key base host rank first next lowerAt boundary.lowChecked injective
  · exact ascriptions_join_of_separated_key base host rank first next upperAt boundary.highChecked injective

end Endpoint

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
