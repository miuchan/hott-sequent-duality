import CubicalSignatureNativeRootSections
import CubicalSignatureNativeAcceptedExpressionGuards
import CubicalSignatureNativeWrittenApplicationCharts

namespace NatCubical.Glue.Sections.SignatureNativeRetainedExternalSection

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsSyntax.ExternalTheory (pullArgument)
open SignatureSurface (Term)
open SignatureLexicalTypeClosure (Value TypeForm)
open SignatureKaposiKovacsDeclarativeApplications (ExternalCut)
open SignatureNativeBoundaryApplications (Section)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixTermExpressions (Substitution)
open SignatureNativePrefixCheckedEndpointBoundaries (CutChart ValueRead Target)
open SignatureNativePrefixResolutionDescent (Guard)
open SignatureNativeCompiledAttachmentTower (rawSeed)
open SignatureNativeWrittenBinderCharts (SiteChart externalChart)
open SignatureNativeRawValueReads (Realization)
open SignatureNativeIndexedGeneratedTower (GeneratedRule)
open SignatureLexicalChartReindex (observe_lift observeMember)
open SignatureExternalProducts (Argument)
open SignatureLargeApplication (externalArgument externalArgument_at)

universe u

noncomputable section

private theorem argument_heq {A : Context.{u}} {F G : Fibrant.{u+1,u} A} (same : F = G) (argument : Argument F) :
    HEq (show Argument G from same ▸ argument).term.name argument.term.name := by
  cases same
  rfl

private theorem externalIdentity {A : Context.{u}} (F : Fibrant.{u+1,u} A) (argument : Argument F)
    (same : F = F.reindex (Map.identityMap A)) :
    (externalArgument (Map.identityMap A) F (same ▸ argument)).name = argument.term.name :=
  (congrArg (fun map => map.thenMap (F.family.reindexFamilyMap (Map.identityMap A)).value)
    (eq_of_heq (argument_heq same argument))).trans rfl

variable {B : Context.{u}} {P : Prefix B} {D : Shape P.paths} {entry : Endpoint D} {motion : Motions entry}
  {scope : Scope.{u}} {site : Site P.paths scope} {host : Host.{u}} {token : Nat}
  {function bodySource : RawTerm} {fn outcome : Value scope.total} {domain : Fibrant.{u+1,u} scope.base}
  (argument : Argument domain) (selected : host.external.term scope.base token = some ⟨domain, argument⟩)
  (body : ValueRead motion host (site.externalBinder domain) bodySource)
  (functionRead : RawTerm.elaborate host scope function = some fn)
  (checked : RawTerm.elaborate host scope (.externalApply function token) = some outcome)

/-- The input of the retained external abstraction is the actual host
    domain pulled into the original lexical scope. -/
def sectionOfBody : Section (.decoded (Term.named body.code)) :=
  ⟨body.member.term.name, body.member.atParameter⟩

private abbrev abstraction := (sectionOfBody body).abstractExternal

/-- Execute the retained section on the actual reindexed host argument. -/
def executes : Value scope.total :=
  let F := domain.reindex scope.parameters
  let actual : Argument (F.reindex (Map.identityMap _)) := F.reindex_identity.symm ▸ pullArgument scope.parameters argument
  Value.applyAt (Map.identityMap _) (.decoded (Term.named body.code))
    (Term.named (abstraction body).name) (abstraction body).over
    (externalArgument (Map.identityMap _) F actual) (externalArgument_at (Map.identityMap _) F actual)

include selected in
/-- When the original function read returns the actual retained
    abstraction, the ordinary checker executes the original host token. -/
theorem executes_checked {written : RawTerm}
    (atFunction : RawTerm.elaborate host scope written = some ((abstraction body).value (Map.identityMap _))) :
    RawTerm.elaborate host scope (.externalApply written token) = some (executes argument body) := by
  rw [RawTerm.elaborate, atFunction]
  simp only [Option.bind_eq_bind, Option.bind_some]
  exact (host.largeApply_iff scope (Map.identityMap _) (domain.reindex scope.parameters) (.decoded (Term.named body.code))
    (Term.named (abstraction body).name) (abstraction body).over token _).mpr
    ⟨domain, argument, (domain.reindex scope.parameters).reindex_identity.symm, selected, rfl⟩

variable (retained : (sectionOfBody body).abstractExternal.At (Map.identityMap scope.total) fn)

include functionRead checked in
/-- Recover the original external cut from the accepted unannotated
    expression and its actual lexical function lookup. -/
theorem checkedCut : ExternalCut host scope fn token outcome := by
  rw [RawTerm.elaborate, functionRead] at checked
  exact ExternalCut.exact.mpr checked

include selected retained functionRead checked in
private theorem existsChart :
    ∃ chart : CutChart (Substitution.external site argument) body outcome,
      chart.code = (Substitution.external site argument).lexical.thenMap body.code := by
  let bodySection := sectionOfBody body
  have implements := bodySection.external_cut host scope (Map.identityMap scope.total) token retained
    (checkedCut functionRead checked)
  obtain ⟨actualDomain, actualArgument, fits, lookup, executed⟩ := implements
  have same := Option.some.inj (lookup.symm.trans selected)
  cases same
  obtain ⟨name, over, result, represents⟩ := executed
  let F := domain.reindex scope.parameters
  let originalArgument := pullArgument scope.parameters argument
  let actualName := (externalArgument (Map.identityMap scope.total) F (fits ▸ originalArgument)).name
  have lexical : actualName = (Substitution.external site argument).lexical := externalIdentity F originalArgument fits
  let member := SignatureLexical.member actualName body.code name.name over
  refine ⟨⟨actualName.thenMap body.code, member, ?_, ?_⟩, congrArg (fun map => map.thenMap body.code) lexical⟩
  · rw [result]
    rfl
  · exact (observe_lift actualName body.code name.name over).trans
      ((congrArg (fun map => map.thenMap (Russell.decoded.reindexFamilyMap body.code).value) represents).trans
        (congrArg (fun map => map.thenMap (observeMember body.member)) lexical))

/-- Recover the whole external cut chart from the successful program,
    the chosen host argument and the actual retained body abstraction. -/
def cutChart : CutChart (Substitution.external site argument) body outcome :=
  Classical.choose (existsChart argument selected body functionRead checked retained)

/-- The original external application retains the derived native body
    at the original selected host argument. -/
def value : ValueRead motion host site (.externalApply function token) :=
  SignatureNativePrefixCheckedEndpointBoundaries.externalApply argument selected body functionRead
    (checkedCut functionRead checked) (cutChart argument selected body functionRead checked retained)

theorem value_code : (value argument selected body functionRead checked retained).code =
    (Substitution.external site argument).lexical.thenMap body.code :=
  Classical.choose_spec (existsChart argument selected body functionRead checked retained)

variable (X : P.models.Obj) {result : Morphism site.input D} (arity : SiteChart site result (rawSeed (entry := entry) X))
  (bodyRaw : Realization X body (externalChart arity domain).comparison.cells.forward)

/-- Interpret the actual external application by the existing raw cut
    into the real host-selected binder. -/
def interpreted : Realization X (value argument selected body functionRead checked retained) arity.comparison.cells.forward :=
  SignatureNativeWrittenApplicationCharts.externalApply X arity argument selected body functionRead
    (checkedCut functionRead checked) (cutChart argument selected body functionRead checked retained) bodyRaw

section Guarded

variable {declared : RawTerm} (target : Target entry host site declared)
  (atResult : target.index = result) (valueIndex : (value argument selected body functionRead checked retained).index = target.index)
  (admitted : host.identity.converts (value argument selected body functionRead checked retained).code target.code.name)
  (guards : List (Guard scope.base))

private def retargeted : SiteChart site target.index (rawSeed (entry := entry) X) where
  arity := arity.arity
  generated := arity.generated
  parameter := arity.parameter
  comparison := ⟨arity.comparison.cells, arity.comparison.result.trans (congrArg (fun map => map.map X) atResult.symm)⟩
  profile := arity.profile

abbrev compiled := SignatureNativeAcceptedExpressionGuards.compiled target
  (value argument selected body functionRead checked retained) valueIndex admitted guards

/-- Compile the actual external-application expression at each original
    guard. The whole substitution observation is recovered above. -/
def generated : GeneratedRule (compiled argument selected body functionRead checked retained target valueIndex admitted guards).native X :=
  SignatureNativeAcceptedExpressionGuards.generated target (value argument selected body functionRead checked retained)
    valueIndex admitted guards X (retargeted X arity target atResult)
    (interpreted argument selected body functionRead checked retained X arity bodyRaw)

end Guarded
end
end NatCubical.Glue.Sections.SignatureNativeRetainedExternalSection
