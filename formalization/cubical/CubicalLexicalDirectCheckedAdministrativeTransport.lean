import CubicalLexicalDirectCheckedAliasReduction

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open FormationCompiler (Derivation)
open SimpleFunctions (ReductionJoin ReductionPath)
open ScheduledRussellProducts (Small)

variable {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}
variable {host : Host} {rule : RootRelation}

private theorem certifyAnnotationResidual {source first next common : CutSource scope decls}
    (sound : RootSound rule host) (certified : (certifiedAnnotationRules host).moves source first)
    (before : ContextStep rule source next) (after : ContextStep rule first common)
    (written : AnnotationRoot next common) :
    (certifiedAnnotationRules host).moves next common := by
  obtain ⟨_, ⟨checked⟩⟩ := certified
  obtain ⟨_, starts, firstRead⟩ := (before.toEquality sound).transport checked.sourceAt
  obtain ⟨_, ends, nextRead⟩ := (after.toEquality sound).transport checked.targetAt
  exact ⟨written, ⟨⟨_, _, starts, ends, firstRead.symm.trans (checked.reads.trans nextRead)⟩⟩⟩

/-- A certified change to a written annotation can be rechecked after
any sound proper operand move. The new certificate uses the two
actual checking derivations transported along that operand move. -/
theorem certifiedAnnotation_competing_cases {source first next : CutSource scope decls}
    (sound : RootSound rule host) (certified : (certifiedAnnotationRules host).moves source first)
    (competing : ContextStep rule source next) :
    rule.moves source next ∨ ∃ common, ContextStep rule first common ∧
      (certifiedAnnotationRules host).moves next common := by
  have finish {common : CutSource scope decls} (after : ContextStep rule first common)
      (residual : AnnotationRoot next common) :
      rule.moves source next ∨ ∃ reached, ContextStep rule first reached ∧
        (certifiedAnnotationRules host).moves next reached :=
    .inr ⟨common, after, certifyAnnotationResidual sound certified competing after residual⟩
  obtain ⟨written, original⟩ := certified
  cases written with
  | ascribe operand field =>
    cases competing with
    | root candidate => exact .inl candidate
  | ascribeCode operand field =>
    cases competing with
    | root candidate => exact .inl candidate
  | ascribeBuilt operand field =>
    cases competing with
    | root candidate => exact .inl candidate
    | ascribeBuilt _ changed =>
      exact finish (.ascribeBuilt _ changed) (.ascribeBuilt _ field)
  | ascribeBuiltCode operand field =>
    cases competing with
    | root candidate => exact .inl candidate
    | ascribeBuiltCode _ changed =>
      exact finish (.ascribeBuiltCode _ changed) (.ascribeBuiltCode _ field)
  | pathAt lower upper body field =>
    cases competing with
    | root candidate => exact .inl candidate
    | pathLower _ _ _ changed =>
      exact finish (.pathLower _ upper body changed) (.pathAt _ upper body field)
    | pathUpper _ _ _ changed =>
      exact finish (.pathUpper _ lower body changed) (.pathAt lower _ body field)
    | pathBody _ _ _ changed =>
      exact finish (.pathBody _ lower upper changed) (.pathAt lower upper _ field)
  | compose cap guards walls field =>
    cases competing with
    | root candidate => exact .inl candidate
    | composeCap _ _ _ changed =>
      exact finish (.composeCap _ guards walls changed) (.compose _ guards walls field)
    | composeWall _ _ _ row changed others =>
      exact finish (.composeWall _ cap guards row changed others) (.compose cap guards _ field)

theorem certifiedAnnotation_checkedOperand_join_or_root {source first next : CutSource scope decls}
    (certified : (certifiedAnnotationRules host).moves source first)
    (competing : ContextStep (checkedScriptWithCutRepair host) source next) :
    ScriptJoin (checkedScriptWithCutRepair host) first next ∨ (checkedScriptWithCutRepair host).moves source next := by
  rcases certifiedAnnotation_competing_cases (checkedScriptWithCutRepair_sound host) certified competing with root | joined
  · exact .inr root
  · obtain ⟨common, firstStep, newAnnotation⟩ := joined
    exact .inl ⟨common, common, .single firstStep, .single (.root (.inl (.inr newAnnotation))), .refl _⟩

/-- Bare-name alias roots cannot change an annotation constructor.
Thus the certified annotation and a compatible name move form a square. -/
theorem certifiedAnnotation_checkedName_join {source first next : CutSource scope decls}
    (certified : (certifiedAnnotationRules host).moves source first)
    (competing : ContextStep (checkedNameAliasRules host) source next) :
    ScriptJoin (checkedWithNameAliasRules host) first next := by
  rcases certifiedAnnotation_competing_cases (checkedNameAliasRules_sound host) certified competing with root | joined
  · cases root
    cases certified.1
  · obtain ⟨common, firstStep, newAnnotation⟩ := joined
    exact ⟨common, common, .single (firstStep.weakenRoots Or.inr),
      .single (.root (.inl (.inl (.inr newAnnotation)))), .refl _⟩

theorem IdentityAscriptionRoot.checkedName_join {source first next : CutSource scope decls}
    (erase : IdentityAscriptionRoot host source first)
    (competing : ContextStep (checkedNameAliasRules host) source next) :
    ScriptJoin (checkedWithNameAliasRules host) first next := by
  cases erase with
  | erase formed checked identity =>
    cases competing with
    | root alias => cases alias
    | ascribeBuilt _ child =>
      exact .ofJoin ((IdentityAscriptionRoot.erase formed checked identity).child_join
        (checkedWithNameAliasRules_sound host) (fun move => .inl (.inl (.inl (.inl (.inl (.inr move))))))
        (.single (child.weakenRoots Or.inr)))

private theorem coerce_available_after_transport {before after : SurfaceReading scope}
    {type : Small context} {form : Derivation context type}
    {chosen : SurfaceAt scope form} (registry : Conversions)
    (previous : before.coerce registry form = some chosen)
    (reading : before.inferredMember = after.inferredMember) :
    ∃ result, after.coerce registry form = some result := by
  obtain ⟨iso, found, _⟩ := (before.coerce_exact registry form chosen).mp previous
  let Offered (member : InferredMember context) :=
    ∃ exactMap : FibrantIso member.type type, registry.query member.formation form = some exactMap
  have original : Offered before.inferredMember := ⟨iso, found⟩
  obtain ⟨transported, lookup⟩ : Offered after.inferredMember := reading ▸ original
  exact ⟨_, (after.coerce_exact registry form _).mpr ⟨transported, lookup, rfl⟩⟩

theorem AscriptionAliasRoot.replayBody {before after : Expr .formation count scope.dimensionCount}
    {body moved : CutSource scope decls}
    (outer : AscriptionAliasRoot host writtenFormationRank (.ascribeBuilt before body) (.ascribeBuilt after body))
    (change : ContextualEquality host body moved) :
    AscriptionAliasRoot host writtenFormationRank (.ascribeBuilt before moved) (.ascribeBuilt after moved) := by
  cases outer with
  | changeType oldType newType operand chosen smaller =>
    obtain ⟨_, arrived, same⟩ := change.transport operand
    obtain ⟨_, selected⟩ := coerce_available_after_transport host.lexical.conversions chosen same
    exact .changeType oldType newType arrived selected smaller

/-- A checked alias of the outer type and a checked alias inside its
body keep their own ranks and conversion queries. -/
theorem AscriptionAliasRoot.checkedName_join {source first next : CutSource scope decls}
    (outer : AscriptionAliasRoot host writtenFormationRank source first)
    (competing : ContextStep (checkedNameAliasRules host) source next) :
    ScriptJoin (checkedWithNameAliasRules host) first next := by
  cases outer with
  | changeType oldType newType operand chosen smaller =>
    cases competing with
    | root alias => cases alias
    | ascribeBuilt _ child =>
      have residual := (AscriptionAliasRoot.changeType oldType newType operand chosen smaller).replayBody
        (child.toEquality (checkedNameAliasRules_sound host))
      exact ⟨_, _, .single (.ascribeBuilt _ (child.weakenRoots Or.inr)),
        .single (.root (.inl (.inl (.inl (.inr residual))))), .refl _⟩

private theorem checkedName_includes_cutFusion {source target : CutSource scope decls}
    (fusion : CutFusionRoot host source target) : (checkedWithNameAliasRules host).moves source target :=
  .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr fusion))))))))

private theorem nameAlias_underStagedCuts
    {first : Lexical.SubstitutionContext}
    {replacement : LexicalSubstitution first.m first.target.dimensionCount count scope.dimensionCount}
    {geometry : LexicalSubstitution.Geometry first.target scope replacement}
    {body : CutSource first.source first.sourceDecls} {target : CutSource scope decls}
    (competing : ContextStep (checkedNameAliasRules host) (stagedCuts scope decls geometry body) target) :
    ∃ arrived, ContextStep (checkedNameAliasRules host) body arrived ∧
      target = stagedCuts scope decls geometry arrived := by
  rcases competing.stagedCuts_view with literal | outer | ⟨_, inner, _⟩
  · exact literal
  · cases outer
  · cases inner

theorem CutFusionRoot.checkedName_join {source first next : CutSource scope decls}
    (fusion : CutFusionRoot host source first) (competing : ContextStep (checkedNameAliasRules host) source next) :
    ScriptJoin (checkedWithNameAliasRules host) first next := by
  cases fusion with
  | type premises formed =>
    cases competing with
    | root alias => cases alias
    | ascribeBuilt _ inner =>
      obtain ⟨_, child, rfl⟩ := nameAlias_underStagedCuts inner
      obtain ⟨again⟩ := premises.replayBody (checkedNameAliasRules_sound host) (.single child)
      exact ⟨_, _, .single (.ascribeBuilt _ (.cut _ (child.weakenRoots Or.inr))),
        .single (.root (checkedName_includes_cutFusion (.type again formed))), .refl _⟩
  | code premises formed =>
    cases competing with
    | root alias => cases alias
    | ascribeBuiltCode _ inner =>
      obtain ⟨_, child, rfl⟩ := nameAlias_underStagedCuts inner
      obtain ⟨again⟩ := premises.replayBody (checkedNameAliasRules_sound host) (.single child)
      exact ⟨_, _, .single (.ascribeBuiltCode _ (.cut _ (child.weakenRoots Or.inr))),
        .single (.root (checkedName_includes_cutFusion (.code again formed))), .refl _⟩

theorem IdentityFusionRoot.checkedName_join {source first next : CutSource scope decls}
    (bridge : IdentityFusionRoot host source first) (competing : ContextStep (checkedNameAliasRules host) source next) :
    ScriptJoin (checkedWithNameAliasRules host) first next := by
  cases bridge with
  | bridge erase fusion =>
    cases erase with
    | erase original literal identity =>
      cases fusion with
      | type premises formed =>
        obtain ⟨_, inside, rfl⟩ := nameAlias_underStagedCuts competing
        exact .ofJoin (IdentityFusionRoot.body_join_for premises formed (.erase original literal identity)
          (checkedWithNameAliasRules_sound host) (fun move => .inl (.inl (.inl (.inl (.inr move)))))
          (.single (inside.weakenRoots Or.inr)))

inductive RemainingMixedAliasRoot (host : Host) (source target : CutSource scope decls) : Prop
  | endpoint : (endpointRepairAfterAscriptionRules host).moves source target → RemainingMixedAliasRoot host source target
  | frame : (scriptFusionFrameRepairRules host).moves source target → RemainingMixedAliasRoot host source target
  | shortcut : (endpointCutShortcutRules (checkedScriptComputations host) host).moves source target →
      RemainingMixedAliasRoot host source target

/-- Every ordinary administrative root now joins a compatible name
step. The only inherited mixed cases are the three shortcut families. -/
theorem checkedMixedAliasAdministrative_cases {source first next : CutSource scope decls}
    (root : (checkedScriptWithCutRepair host).moves source first) (noPrincipal : ¬ PrincipalRoot host source first)
    (competing : ContextStep (checkedNameAliasRules host) source next) :
    ScriptJoin (checkedWithNameAliasRules host) first next ∨ RemainingMixedAliasRoot host source first := by
  rcases root with ((((((((principal | fusion) | endpoint) | frame) | erase) | bridge) | alias) | annotation) | shortcut)
  · exact (noPrincipal principal).elim
  · exact .inl (fusion.checkedName_join competing)
  · exact .inr (.endpoint endpoint)
  · exact .inr (.frame frame)
  · exact .inl (erase.checkedName_join competing)
  · exact .inl (bridge.checkedName_join competing)
  · exact .inl (alias.checkedName_join competing)
  · exact .inl (certifiedAnnotation_checkedName_join annotation competing)
  · exact .inr (.shortcut shortcut)

theorem checkedMixedAliasAdministration_of_shortcuts (host : Host)
    (remaining : ∀ {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {ds : VariableDeclarations s}
      {source first next : CutSource s ds}, RemainingMixedAliasRoot host source first →
      ContextStep (checkedNameAliasRules host) source next → ScriptJoin (checkedWithNameAliasRules host) first next) :
    CheckedMixedAliasAdministration host := by
  intro _ _ _ _ _ _ _ root noPrincipal competing
  exact (checkedMixedAliasAdministrative_cases root noPrincipal competing).elim id (fun pending => remaining pending competing)

private theorem checkedCut_contains_fusion {source target : CutSource scope decls}
    (fusion : CutFusionRoot host source target) : (checkedScriptWithCutRepair host).moves source target :=
  .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr fusion)))))))

/-- Successful type annotation checks at the source of a staged
fusion determine the same literal expected type. The signed fused
cut then reuses both original registry offers. -/
theorem CutFusionRoot.certifiedTypeAnnotation_join {source first next : CutSource scope decls}
    (fusion : CutFusionRoot host source first) (certified : (certifiedAnnotationRules host).moves source next)
    (typeSite : ∃ written body, source = CutSource.ascribeBuilt written body) :
    ScriptJoin (checkedScriptWithCutRepair host) first next := by
  obtain ⟨_, _, exactSource⟩ := typeSite
  subst source
  obtain ⟨written, compute⟩ := certified
  cases written with
  | ascribeBuilt body field =>
    cases fusion with
    | type premises former =>
      let change : ContextualEquality host _ _ := certifiedAnnotation_sound host ⟨.ascribeBuilt _ field, compute⟩
      obtain ⟨_, latter⟩ := premises.type_annotation_recheck former change
      obtain ⟨replay, contract, exactRead⟩ := premises.type_annotation_peak former latter field
      exact ⟨_, _, .single (.root (.inl (.inr ⟨contract, exactRead⟩))),
        .single (.root (checkedCut_contains_fusion replay)), .refl _⟩

/-- At a staged fusion, all certified type annotation changes join.
Certified code changes join when their checked universe reading is
unchanged, giving a precise residual when the intermediate code
interpretations differ. -/
theorem CutFusionRoot.certifiedAnnotation_join_cases {source first next : CutSource scope decls}
    (fusion : CutFusionRoot host source first) (certified : (certifiedAnnotationRules host).moves source next) :
    ScriptJoin (checkedScriptWithCutRepair host) first next ∨ CodeAnnotationChangesReading host source next := by
  classical
  obtain ⟨written, compute⟩ := certified
  cases written with
  | ascribe _ _ => cases fusion
  | ascribeCode _ _ => cases fusion
  | pathAt _ _ _ _ => cases fusion
  | compose _ _ _ _ => cases fusion
  | ascribeBuilt body step =>
    exact .inl (fusion.certifiedTypeAnnotation_join ⟨.ascribeBuilt body step, compute⟩ ⟨_, _, rfl⟩)
  | ascribeBuiltCode body step =>
    rename_i before after
    by_cases same : infer host scope decls before = infer host scope decls after
    · cases fusion with
      | code premises formed =>
        have latter := (infer_iff host scope decls after _).mp (same.symm.trans formed.accepts)
        obtain ⟨replay, contract, exactRead⟩ := premises.code_annotation_peak formed latter step
        exact .inl ⟨_, _, .single (.root (.inl (.inr ⟨contract, exactRead⟩))),
          .single (.root (checkedCut_contains_fusion replay)), .refl _⟩
    · exact .inr same

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
