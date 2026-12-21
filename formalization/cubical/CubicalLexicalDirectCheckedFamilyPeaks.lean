import CubicalLexicalDirectCheckedScriptCutRepair
import CubicalLexicalDirectPrincipalAnnotationPeaks

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open BoundSides (Dimension)
open CutBoundary (PathPremises)
open Lexical (SubstitutionContext)
open Russell.UATransport (intervalProduct)
open SimpleFunctions (ReductionJoin)

variable {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
variable {decls : VariableDeclarations scope} {host : Host}

theorem checkedScriptWithCutRepair_includesPrincipal (host : Host) :
    IncludesPrincipal (checkedScriptWithCutRepair host) host :=
  fun move => .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl move)))))))

/-- Two checked spellings of the same formation can use exactly the
same operand check and registry result. The local ascription
contract then has the same complete actual surface reading. -/
theorem certifiedAscription_of_shared_choice
    {first next : Expr .formation count scope.dimensionCount}
    {goal : ExpectedType context}
    {firstMetadata nextMetadata : Option (ExpectedType.StandardPathHead goal)}
    (firstAt : Forms host scope decls first ⟨goal, firstMetadata⟩)
    (nextAt : Forms host scope decls next ⟨goal, nextMetadata⟩)
    {body : CutSource scope decls} {reading : SurfaceReading scope}
    {chosen : SurfaceAt scope goal.form}
    (bodyAt : Derives host body reading)
    (selected : reading.coerce host.lexical.conversions goal.form = some chosen)
    (change : UniverseReduction.Step first next) :
    (certifiedAnnotationRules host).moves (.ascribeBuilt first body) (.ascribeBuilt next body) :=
  ⟨.ascribeBuilt body change, ⟨⟨.ofDecorated chosen.term, .ofDecorated chosen.term,
    .ascribeBuilt firstAt bodyAt selected, .ascribeBuilt nextAt bodyAt selected, rfl⟩⟩⟩

section Path

variable {first next : Expr .formation count (scope.dimensionCount + 1)}
variable {lower upper : CutSource scope decls} {body : CutSource scope.dimension decls.dimensionExtension}

/-- Recheck the changed visible Path family, then certify the
residual at the ascription inside the actual signed cut. Its
certificate uses the two local body derivations, not the equality
of the already specialized readings outside that cut. -/
theorem PrincipalRoot.checkedScript_pathFamily_join
    (position : Dimension scope.dimensionCount) {target : CutSource scope decls}
    (principal : PrincipalRoot host (.pathApply (.pathAt first lower upper body) position) target)
    (change : UniverseReduction.Step first next)
    (checked : ContextualEquality host (.pathAt first lower upper body) (.pathAt next lower upper body)) :
    ReductionJoin (ContextStep (checkedScriptWithCutRepair host)) target
      (.pathApply (.pathAt next lower upper body) position) := by
  cases principal with
  | declaredPath formed lowAt highAt bodyAt boundary _ =>
    obtain ⟨_, nextAt⟩ := checkedPathAt_family_recheck formed lowAt highAt bodyAt boundary checked
    let peak := declaredBeta_familyAnnotationPeak formed nextAt lowAt highAt bodyAt boundary position change
    have localContract := certifiedAscription_of_shared_choice formed nextAt bodyAt boundary.lineChecked change
    exact ⟨_, .single (.cut (SubstitutionContext.singleDimension decls position) (.root (.inl (.inr localContract)))),
      .single (.root (checkedScriptWithCutRepair_includesPrincipal host peak.replayed))⟩
  | endpoint formed lowAt highAt bodyAt boundary _ side atEnd endpointAt =>
    obtain ⟨_, nextAt⟩ := checkedPathAt_family_recheck formed lowAt highAt bodyAt boundary checked
    let peak := declaredEndpoint_familyAnnotationPeak formed nextAt lowAt highAt bodyAt boundary position
      change side atEnd endpointAt
    exact ⟨_, .refl _, .single (.root (checkedScriptWithCutRepair_includesPrincipal host peak.replayed))⟩

/-- Start directly from an actual certified contraction at the
visible Path shell. -/
theorem PrincipalRoot.checkedScript_certifiedPathFamily_join
    (position : Dimension scope.dimensionCount) {target : CutSource scope decls}
    (principal : PrincipalRoot host (.pathApply (.pathAt first lower upper body) position) target)
    (competing : (certifiedAnnotationRules host).moves (.pathAt first lower upper body) (.pathAt next lower upper body)) :
    ReductionJoin (ContextStep (checkedScriptWithCutRepair host)) target
      (.pathApply (.pathAt next lower upper body) position) := by
  have checked := certifiedAnnotation_sound host competing
  cases competing.1 with
  | pathAt _ _ _ change => exact principal.checkedScript_pathFamily_join position change checked

end Path

/-- The checked Kan family replay retains the selected wall and
its actual upper conversion. Both reductions have the same target,
so there is no further annotation to certify. -/
theorem PrincipalRoot.checkedScript_kanFamily_join
    {arity : Nat} {guards : Fin arity → WrittenFace scope}
    {walls : (i : Fin arity) → WallSource (decls := decls) guards i}
    {first next : Expr .formation count (scope.dimensionCount + 1)} {cap target : CutSource scope decls}
    (principal : PrincipalRoot host (.compose first cap guards walls) target)
    (competing : (certifiedAnnotationRules host).moves (.compose first cap guards walls) (.compose next cap guards walls)) :
    ReductionJoin (ContextStep (checkedScriptWithCutRepair host)) target (.compose next cap guards walls) := by
  have checked := certifiedAnnotation_sound host competing
  cases competing.1 with
  | compose _ _ _ change =>
    obtain ⟨peak⟩ := principal.kanFamilyAnnotationPeak change checked
    exact ⟨target, .refl _, .single (.root (checkedScriptWithCutRepair_includesPrincipal host peak.replayed))⟩

private theorem checkedScriptWithCutRepair_includesIdentity (host : Host) :
    IncludesIdentityAscription (checkedScriptWithCutRepair host) host :=
  fun move => .inl (.inl (.inl (.inl (.inr move))))

/-- Checked annotation changes commute with identity erasure. The
original operand and its actual identity query are reused after
the new formation has been recovered from the local certificate. -/
theorem IdentityAscriptionRoot.checkedScript_annotation_join {source bare annotated : CutSource scope decls}
    (erase : IdentityAscriptionRoot host source bare)
    (annotation : (certifiedAnnotationRules host).moves source annotated) :
    ReductionJoin (ContextStep (checkedScriptWithCutRepair host)) bare annotated := by
  cases erase with
  | erase oldAt bodyAt identity =>
    obtain ⟨written, ⟨checked⟩⟩ := annotation
    cases written with
    | ascribeBuilt _ _ =>
      obtain ⟨_, newAt⟩ := checkedAscription_retainsExpected oldAt checked.sourceAt (.principal checked)
      exact ⟨_, .refl _, .single (.root (checkedScriptWithCutRepair_includesIdentity host (.erase newAt bodyAt identity)))⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
