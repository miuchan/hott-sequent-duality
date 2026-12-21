import CubicalLexicalDirectCriticalPeaks
import CubicalLexicalDirectPrincipalInner
import CubicalLexicalDirectPathOperandPeaks

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open NatCubical.SimpleFunctions (ReductionJoin)
open Lexical (SubstitutionContext)

/-- An ordinary, Path, Glue or Kan principal contraction joins every
competing proper contextual step. Only an alternative contraction at
the same root is left to the root/root analysis. -/
theorem PrincipalRoot.inner_join_for {host : Host} {rule : RootRelation} {context : Presheaf.{0}}
    {scope : Telescope context count} {decls : VariableDeclarations scope}
    {source left right : CutSource scope decls}
    (sound : RootSound rule host) (includes : IncludesPrincipal rule host) (excludes : ExcludesPrincipalIntro rule)
    (principal : PrincipalRoot host source left) (competing : ContextStep rule source right) :
    rule.moves source right ∨ ReductionJoin (ContextStep rule) left right := by
  by_cases nonpath : NonPathPrincipalSource source
  · exact principal.nonPath_inner_join_for sound includes excludes nonpath competing
  cases principal with
  | path body position =>
    cases competing with
    | root other => exact .inl other
    | pathApply _ inner => exact .inr (computedPath_beta_inner_peak sound includes excludes body position inner)
  | declaredPath family low high body checked position =>
    cases competing with
    | root other => exact .inl other
    | pathApply _ inner =>
      exact .inr (declaredPath_beta_inner_peak sound includes excludes family low high body checked position inner)
  | endpoint family low high body checked position side atEnd endpoint =>
    cases competing with
    | root other => exact .inl other
    | pathApply _ inner =>
      exact .inr (declaredPath_endpoint_inner_peak sound includes excludes family low high body checked position side atEnd endpoint inner)
  | _ => exact (nonpath True.intro).elim

theorem PrincipalRoot.inner_join {host : Host} {context : Presheaf.{0}}
    {scope : Telescope context count} {decls : VariableDeclarations scope}
    {source left right : CutSource scope decls}
    (principal : PrincipalRoot host source left) (competing : ContextStep (withEndpointRepair host) source right) :
    (withEndpointRepair host).moves source right ∨
      ReductionJoin (ContextStep (withEndpointRepair host)) left right :=
  principal.inner_join_for (withEndpointRepair_sound host) (withEndpointRepair_includesPrincipal host)
    (withEndpointRepair_excludesIntro host) competing

section Fusion

variable {first : SubstitutionContext} {last : Presheaf.{0}} {target : Telescope last count}
variable {decls : VariableDeclarations target}
variable {replacement : LexicalSubstitution first.m first.target.dimensionCount count target.dimensionCount}
variable {geometry : LexicalSubstitution.Geometry first.target target replacement}
variable {host : Host} {body next : CutSource first.source first.sourceDecls}
variable {goal : ExpectedType last} {rule : RootRelation}

/-- Exact readback transports both conversion offers needed to fuse
the same two written cuts over the new, independently derived body. -/
theorem CutFusionPremises.replayBody (premises : CutFusionPremises target geometry host body goal)
    (sound : RootSound rule host) (path : ContextSteps rule body next) :
    Nonempty (CutFusionPremises target geometry host next goal) := by
  obtain ⟨nextRead, readAt, same⟩ := (path.toEquality sound).transport premises.checked
  let supports (read : InferredMember first.old) : Prop :=
    ∃ staged : FibrantIso ((read.type.reindex first.geometry.map).reindex geometry.map) goal.type,
      host.lexical.conversions.query (.pull (.pull read.formation first.geometry.map) geometry.map) goal.form =
        some staged ∧
      host.lexical.conversions.query (.pull read.formation (geometry.map.thenMap first.geometry.map)) goal.form =
        some (fusedCutConversion first.geometry.map geometry.map staged)
  have offered : supports premises.initial.inferredMember :=
    ⟨premises.stagedIso, premises.stagedOffered, premises.fusedOffered⟩
  obtain ⟨staged, stagedAt, fusedAt⟩ : supports nextRead.inferredMember := same ▸ offered
  exact ⟨⟨nextRead, readAt, staged, stagedAt, fusedAt⟩⟩

/-- A type-ascribed fusion and finite computation in the common
body join at the same written composite cut. -/
theorem CutFusionPremises.type_body_join (premises : CutFusionPremises target geometry host body goal)
    {written : Expr .formation count target.dimensionCount} {metadata : Option (ExpectedType.StandardPathHead goal)}
    (formed : Forms host target decls written ⟨goal, metadata⟩)
    (path : ContextSteps (withEndpointRepair host) body next) :
    ReductionJoin (ContextStep (withEndpointRepair host))
      (.ascribeBuilt written (fusedCut target decls geometry body))
      (.ascribeBuilt written (stagedCuts target decls geometry next)) := by
  obtain ⟨replayed⟩ := premises.replayBody (withEndpointRepair_sound host) path
  refine ⟨.ascribeBuilt written (fusedCut target decls geometry next), ?_, ?_⟩
  · exact path.lift (fun child => CutSource.ascribeBuilt written (fusedCut target decls geometry child))
      (fun step => .single (ContextStep.ascribeBuilt written (ContextStep.cut _ step)))
  · exact .single (.root (.inl (.inr (.type replayed formed))))

/-- A code-ascribed fusion and finite computation in the common
body join under the written code, retaining its original decode. -/
theorem CutFusionPremises.code_body_join {read : Reading last}
    (premises : CutFusionPremises target geometry host body read.formed.expected)
    {written : Expr .code count target.dimensionCount} (formed : Forms host target decls written read)
    (path : ContextSteps (withEndpointRepair host) body next) :
    ReductionJoin (ContextStep (withEndpointRepair host))
      (.ascribeBuiltCode written (fusedCut target decls geometry body))
      (.ascribeBuiltCode written (stagedCuts target decls geometry next)) := by
  obtain ⟨replayed⟩ := premises.replayBody (withEndpointRepair_sound host) path
  refine ⟨.ascribeBuiltCode written (fusedCut target decls geometry next), ?_, ?_⟩
  · exact path.lift (fun child => CutSource.ascribeBuiltCode written (fusedCut target decls geometry child))
      (fun step => .single (ContextStep.ascribeBuiltCode written (ContextStep.cut _ step)))
  · exact .single (.root (.inl (.inr (.code replayed formed))))

end Fusion

/-- After the principal/inner squares, global confluence needs only
competing roots against a principal contraction and the overlaps of
the two administrative root families. -/
theorem withEndpointRepair_remaining_peaks (host : Host)
    (sameRoot :
      ∀ {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
        {decls : VariableDeclarations scope} {source left right : CutSource scope decls},
        PrincipalRoot host source left → (withEndpointRepair host).moves source right →
          ReductionJoin (ContextStep (withEndpointRepair host)) left right)
    (fusion :
      ∀ {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
        {decls : VariableDeclarations scope} {source left right : CutSource scope decls},
        CutFusionRoot host source left → ContextStep (withEndpointRepair host) source right →
          ReductionJoin (ContextStep (withEndpointRepair host)) left right)
    (bridge :
      ∀ {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
        {decls : VariableDeclarations scope} {source left right : CutSource scope decls},
        EndpointRepairRoot host source left → ContextStep (withEndpointRepair host) source right →
          ReductionJoin (ContextStep (withEndpointRepair host)) left right) :
    RootContextPeaks (withEndpointRepair host) := by
  intro context count scope decls source left right root other
  rcases root with (principal | fused) | repaired
  · rcases principal.inner_join other with root | joined
    · exact sameRoot principal root
    · exact joined
  · exact fusion fused other
  · exact bridge repaired other

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
