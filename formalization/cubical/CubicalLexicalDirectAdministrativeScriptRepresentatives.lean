import CubicalLexicalDirectContextScriptRepresentatives
import CubicalLexicalDirectCheckedAnnotations

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open Lexical (SubstitutionContext)
open LexicalSubstitution (Geometry)

variable {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
variable {decls : VariableDeclarations scope} {host : Host}

private def lexicalAnnotation (term : CutSource scope decls) : Option (CutSource scope decls) :=
  match term with
  | .ascribe _ _ | .ascribeCode _ _ => some term
  | _ => none

private theorem ScriptEquivalent.lexicalAnnotation_eq {first next : CutSource scope decls}
    (same : ScriptEquivalent first next) : lexicalAnnotation first = lexicalAnnotation next := by
  induction same with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right
  | _ => rfl

private theorem lexicalAnnotation_rigid {first next : CutSource scope decls}
    (same : ScriptEquivalent first next) (shown : lexicalAnnotation first = some first) : first = next := by
  have observed := shown.symm.trans same.lexicalAnnotation_eq
  cases next <;> simp only [lexicalAnnotation] at observed
  all_goals first | exact Option.some.inj observed | cases observed

/-- Written annotations are fixed by script equivalence, so a
written universe contraction is still available at the same
occurrence. This includes the declared Path and Kan family. -/
theorem annotationRules_scriptReplay : RootScriptReplay annotationRules := by
  intro _ _ _ _ source target representative step same
  change AnnotationRoot source target at step
  cases step with
  | ascribe term contraction =>
    have unchanged := lexicalAnnotation_rigid same rfl
    subst representative
    exact ⟨_, .ascribe term contraction, .refl _⟩
  | ascribeCode term contraction =>
    have unchanged := lexicalAnnotation_rigid same rfl
    subst representative
    exact ⟨_, .ascribeCode term contraction, .refl _⟩
  | ascribeBuilt child contraction =>
    obtain ⟨_, rfl, operands⟩ := same.ascriptionShape
    exact ⟨_, .ascribeBuilt _ contraction, .ascribeBuilt _ operands⟩
  | ascribeBuiltCode child contraction =>
    obtain ⟨_, rfl, operands⟩ := same.codeAscriptionShape
    exact ⟨_, .ascribeBuiltCode _ contraction, .ascribeBuiltCode _ operands⟩
  | pathAt low high body contraction =>
    obtain ⟨_, _, _, rfl, left, right, line⟩ := same.pathAtShape
    exact ⟨_, .pathAt _ _ _ contraction, .pathAt _ left right line⟩
  | compose cap guards walls contraction =>
    obtain ⟨_, _, rfl, caps, table⟩ := same.composeShape
    exact ⟨_, .compose _ guards _ contraction, .compose _ guards caps table⟩

/-- The checked primitive round trip replays with its actual
accepted source derivation. The whole checker output is used to
recover the recoded operand at its original literal formation. -/
theorem primitiveCodeAnnotationRules_scriptReplay (host : Host) :
    RootScriptReplay (primitiveCodeAnnotationRules host) := by
  intro _ _ _ _ source target representative step same
  change PrimitiveCodeAnnotationRoot host source target at step
  cases step with
  | lexical primitive accepted =>
    have unchanged := lexicalAnnotation_rigid same rfl
    subst representative
    exact ⟨_, .lexical primitive accepted, .refl _⟩
  | built primitive accepted =>
    have recoded := same.recheck accepted
    obtain ⟨_, rfl, operands⟩ := same.codeAscriptionShape
    exact ⟨_, .built primitive recoded, .ascribeBuiltCode _ operands⟩

/-- The exact operand check and selected conversion are replayed at
the original type formation. The strict comparison of written type
keys is unchanged because script equivalence fixes those keys. -/
theorem AscriptionAliasRoot.replayRepresentative {rank : FormationRank} {source target representative : CutSource scope decls}
    (move : AscriptionAliasRoot host rank source target) (same : ScriptEquivalent source representative) :
    ∃ target', AscriptionAliasRoot host rank representative target' ∧ ScriptEquivalent target target' := by
  cases move with
  | changeType before after checked chosen less =>
    obtain ⟨_, rfl, operands⟩ := same.ascriptionShape
    exact ⟨_, .changeType before after (operands.recheck checked) chosen less, .ascribeBuilt _ operands⟩

/-- An identity deletion replays only using the literal checked
operand and the original actual identity conversion query. -/
theorem IdentityAscriptionRoot.replayRepresentative {source target representative : CutSource scope decls}
    (move : IdentityAscriptionRoot host source target) (same : ScriptEquivalent source representative) :
    ∃ target', IdentityAscriptionRoot host representative target' ∧ ScriptEquivalent target target' := by
  cases move with
  | erase formed checked identity =>
    obtain ⟨_, rfl, operands⟩ := same.ascriptionShape
    exact ⟨_, .erase formed (operands.recheck checked) identity, operands⟩

section Fusion

variable {first : SubstitutionContext}
variable {replacement : LexicalSubstitution first.m first.target.dimensionCount count scope.dimensionCount}
variable {geometry : Geometry first.target scope replacement}
variable {body : CutSource first.source first.sourceDecls}

private theorem ScriptEquivalent.stagedShape {representative : CutSource scope decls}
    (same : ScriptEquivalent (stagedCuts scope decls geometry body) representative) :
    ∃ (innerWritten : LexicalSubstitution first.n first.source.dimensionCount first.m first.target.dimensionCount)
      (innerGeom : Geometry first.source first.target innerWritten)
      (outerWritten : LexicalSubstitution first.m first.target.dimensionCount count scope.dimensionCount)
      (outerGeom : Geometry first.target scope outerWritten) (inner : CutSource first.source first.sourceDecls),
      representative = stagedCuts scope decls (first := recodeCut first innerWritten innerGeom) outerGeom inner ∧
      first.geometry.map = innerGeom.map ∧ geometry.map = outerGeom.map ∧ ScriptEquivalent body inner := by
  obtain ⟨_, outerGeom, _, rfl, outerMap, inside⟩ := same.cutShape (first.next scope decls geometry)
  obtain ⟨innerWritten, innerGeom, inner, rfl, innerMap, payload⟩ := inside.cutShape first
  exact ⟨innerWritten, innerGeom, _, outerGeom, inner, rfl, innerMap, outerMap, payload⟩

end Fusion

/-- Both written cuts can change scripts. The arbitrary
representative retains the maps of the two stages, and the fused
result uses their actual composite and the original query evidence. -/
theorem CutFusionRoot.replayRepresentative {source target representative : CutSource scope decls}
    (move : CutFusionRoot host source target) (same : ScriptEquivalent source representative) :
    ∃ target', CutFusionRoot host representative target' ∧ ScriptEquivalent target target' := by
  cases move with
  | type premises formed =>
    obtain ⟨_, rfl, cuts⟩ := same.ascriptionShape
    obtain ⟨_, _, _, _, _, rfl, inner, outer, payload⟩ := cuts.stagedShape
    obtain ⟨replayed, _, residual⟩ := replayTypeFusion_on_scripts premises payload inner outer formed
    exact ⟨_, replayed, residual⟩
  | code premises formed =>
    obtain ⟨_, rfl, cuts⟩ := same.codeAscriptionShape
    obtain ⟨_, _, _, _, _, rfl, inner, outer, payload⟩ := cuts.stagedShape
    obtain ⟨replayed, _, residual⟩ := replayCodeFusion_on_scripts premises payload inner outer formed
    exact ⟨_, replayed, residual⟩

theorem IdentityFusionRoot.replayRepresentative {source target representative : CutSource scope decls}
    (move : IdentityFusionRoot host source target) (same : ScriptEquivalent source representative) :
    ∃ target', IdentityFusionRoot host representative target' ∧ ScriptEquivalent target target' := by
  cases move with
  | bridge erase fuse =>
    cases erase with
    | erase formed literal identity =>
      cases fuse with
      | type premises original =>
        obtain ⟨_, _, _, _, _, rfl, inner, outer, payload⟩ := same.stagedShape
        have replayErase := IdentityAscriptionRoot.erase formed (same.recheck literal) identity
        obtain ⟨replayFuse, _, residual⟩ := replayTypeFusion_on_scripts premises payload inner outer original
        exact ⟨_, .bridge replayErase replayFuse, residual⟩

private theorem replayUnion {first next : RootRelation} (replayFirst : RootScriptReplay first)
    (replayNext : RootScriptReplay next) :
    RootScriptReplay ⟨fun source target => first.moves source target ∨ next.moves source target⟩ := by
  intro _ _ _ _ _ _ _ move same
  rcases move with step | step
  · obtain ⟨target', checked, equivalent⟩ := replayFirst step same
    exact ⟨target', .inl checked, equivalent⟩
  · obtain ⟨target', checked, equivalent⟩ := replayNext step same
    exact ⟨target', .inr checked, equivalent⟩

theorem principalWithCutFusion_scriptReplay (host : Host) :
    RootScriptReplay (principalWithCutFusion host) :=
  replayUnion (first := principalRules host) (next := ⟨CutFusionRoot host⟩)
    (fun move => PrincipalRoot.replayRepresentative move) (fun move => CutFusionRoot.replayRepresentative move)

theorem RootScriptReplay.withIdentityAscriptions {core : RootRelation} (replay : RootScriptReplay core) (host : Host) :
    RootScriptReplay (withIdentityAscriptions core host) :=
  replayUnion (next := ⟨IdentityAscriptionRoot host⟩) replay
    (fun move => IdentityAscriptionRoot.replayRepresentative move)

theorem RootScriptReplay.withAscriptionAliases {core : RootRelation} (replay : RootScriptReplay core)
    (host : Host) (rank : FormationRank) :
    RootScriptReplay (withAscriptionAliases core host rank) :=
  replayUnion (next := ascriptionAliasRules host rank) replay
    (fun move => AscriptionAliasRoot.replayRepresentative move)

theorem RootScriptReplay.withIdentityFusion {core : RootRelation} (replay : RootScriptReplay core) (host : Host) :
    RootScriptReplay (withIdentityFusion core host) :=
  replayUnion (next := identityFusionRules host) replay
    (fun move => IdentityFusionRoot.replayRepresentative move)

theorem RootScriptReplay.withAnnotations {core : RootRelation} (replay : RootScriptReplay core) :
    RootScriptReplay (mixedSourceRules core) :=
  replayUnion (next := annotationRules) replay annotationRules_scriptReplay

/-- A written annotation step reflects as one real contextual step
on any script representative. The original checker outcomes at
each endpoint are preserved separately. -/
theorem ContextStep.replayAnnotationRepresentative {source target representative : CutSource scope decls}
    (move : ContextStep annotationRules source target) (same : ScriptEquivalent source representative) :
    ∃ target', ContextStep annotationRules representative target' ∧ ScriptEquivalent target target' ∧
      ∀ host, eliminate host representative = eliminate host source ∧ eliminate host target' = eliminate host target := by
  obtain ⟨target', checked, equivalent⟩ := move.replayScriptRepresentative annotationRules_scriptReplay same
  exact ⟨target', checked, equivalent, fun host => ⟨(same.eliminate_eq host).symm, (equivalent.eliminate_eq host).symm⟩⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
