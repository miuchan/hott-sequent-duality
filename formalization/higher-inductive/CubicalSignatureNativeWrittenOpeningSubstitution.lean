import CubicalSignatureNativeWrittenSiteOpenings
import CubicalSignatureNativeWrittenBinderCharts

namespace NatCubical.Glue.Sections.SignatureNativeWrittenOpeningSubstitution

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureKaposiKovacsExternalParameterReplay (ScopeChange)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsRecursiveSignatureReplay (CodeReplay type_rechecks underDecoded)
open SignatureKaposiKovacsRawRenaming (type term)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeMixedRecipeCompiler (Opening Positive)
open SignatureNativePrefixExpressions (Morphism indices)
open SignatureNativeWrittenBinderCharts (AlignedOpening)
open SignatureNativeWrittenBoundarySubstitution (SiteChange WrittenAlong recheckWritten)
open SignatureNativeWrittenSiteOpenings (underExternal positiveCode underPositive external_old positive_old)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixCheckedEndpointBoundaries (Target)
open SignatureNativePrefixResolutionDescent (Guard)
open SignatureNativeCompiledBoundaryComparison (Presentation)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads)
open SignatureNativeGuardedCellFilling (inclusion)

universe u v

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {source target : Host.{u}}

/-- The moved written binder spine, including the actual terminal
    lexical scope and the comparison of its evaluated native site. -/
structure Reopened {old next last : Scope.{u}} {written terminal : RawType}
    {formed : TypeForm old.total} {leaf : TypeForm last.total}
    {recipe : Recipe source old written formed} {lastRecipe : Recipe source last terminal leaf}
    {firstSite : Site P.paths old} {lastSite : Site P.paths last} {nextSite : Site P.paths next}
    (opening : Opening source P recipe firstSite lastRecipe lastSite)
    {move : ScopeChange old next} (sites : SiteChange move firstSite nextSite)
    (admitted : ∀ {next old : Context.{u}}, Map next old → Prop) where
  movedForm : TypeForm next.total
  movedRecipe : Recipe target next (type move.rename.index written) movedForm
  finish : Scope.{u}
  terminalMove : ScopeChange last finish
  terminalAdmitted : admitted terminalMove.base
  reached : Site P.paths finish
  terminalSites : SiteChange terminalMove lastSite reached
  movedLeaf : TypeForm finish.total
  checkedLeaf : Recipe target finish (type terminalMove.rename.index terminal) movedLeaf
  movedOpening : Opening target P movedRecipe nextSite checkedLeaf reached
  depth : movedOpening.depth = opening.depth
  earlier : movedOpening.arityProjection.thenMap sites.arity =
    terminalSites.arity.thenMap opening.arityProjection

section Replay

variable {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}
  (kernel : Kernel source target Admits) (codes : CodeReplay source target Admits)

include kernel codes in
/-- Replay every original external or positive fibre opening of the
    compiled binder trace with the actual target domain read. -/
theorem reopens {old last : Scope.{u}} {written terminal : RawType}
    {formed : TypeForm old.total} {leaf : TypeForm last.total}
    {recipe : Recipe source old written formed} {lastRecipe : Recipe source last terminal leaf}
    {firstSite : Site P.paths old} {lastSite : Site P.paths last}
    {opening : Opening source P recipe firstSite lastRecipe lastSite}
    {index : Morphism firstSite.input (indices P.paths)} {result : Morphism lastSite.input (indices P.paths)}
    (original : AlignedOpening source P opening index result) :
    ∀ {next : Scope.{u}} {nextSite : Site P.paths next} {move : ScopeChange old next}
      (sites : SiteChange move firstSite nextSite), Admits move.base →
      Nonempty (Reopened (target := target) opening sites Admits) := by
  induction original with
  | done recipe firstSite index =>
    intro next nextSite move sites admitted
    obtain ⟨_, checked, _⟩ := type_rechecks kernel codes _ move admitted recipe.source_replay
    let moved := Recipe.ofDerives ((RawType.elaborate_iff target).mp checked)
    exact ⟨⟨_, moved, next, move, admitted, nextSite, sites, _, moved, .done moved nextSite, rfl, rfl⟩⟩
  | @external current token body domain form firstSite selected tail oldFinish terminal lastForm lastRecipe
      oldReached child index result aligned ih =>
    intro next nextSite move sites admitted
    have movedAt := kernel.domains admitted selected
    let opened := underExternal sites domain
    obtain ⟨rechecked⟩ := ih opened (kernel.underExternal admitted selected)
    let moved : Recipe target next (type move.rename.index (.externalProduct token body))
        (.externalProduct ((move.nextExternal domain).reindex next.parameters) rechecked.movedForm) :=
      .external movedAt rechecked.movedRecipe
    let openedAgain : Opening target P moved nextSite rechecked.checkedLeaf rechecked.reached :=
      .external nextSite movedAt rechecked.movedRecipe rechecked.movedOpening
    refine ⟨⟨_, moved, rechecked.finish, rechecked.terminalMove, rechecked.terminalAdmitted, rechecked.reached,
      rechecked.terminalSites, _, rechecked.checkedLeaf, openedAgain, congrArg (· + 1) rechecked.depth, ?_⟩⟩
    apply Morphism.ext
    funext X
    have projection := congrArg (rechecked.movedOpening.arityProjection.map X).thenMap (external_old sites domain X).symm
    have square := congrArg (fun map => (map.map X).thenMap
      ((SignatureNativePrefixExternalBindings.oldInput firstSite.parameter domain).map X)) rechecked.earlier
    exact projection.trans square
  | @positive current domain body firstSite read codomain tail oldFinish terminal lastForm lastRecipe
      oldReached child result original ih =>
    intro next nextSite move sites admitted
    obtain ⟨selected, checked, names⟩ := codes move admitted domain read.checked
    let opened := underPositive sites read checked names
    obtain ⟨rechecked⟩ := ih opened admitted
    let moved : Recipe target next (type move.rename.index (.positiveProduct domain body))
        (.inductiveProduct selected rechecked.movedForm) :=
      .positive checked rechecked.movedRecipe
    let openedAgain : Opening target P moved nextSite rechecked.checkedLeaf rechecked.reached :=
      .positive checked rechecked.movedRecipe (.fibre (positiveCode sites read checked names)) rechecked.movedOpening
    refine ⟨⟨_, moved, rechecked.finish, rechecked.terminalMove, rechecked.terminalAdmitted, rechecked.reached,
      rechecked.terminalSites, _, rechecked.checkedLeaf, openedAgain, congrArg (· + 1) rechecked.depth, ?_⟩⟩
    apply Morphism.ext
    funext X
    have projection := congrArg (rechecked.movedOpening.arityProjection.map X).thenMap (positive_old sites read checked names X).symm
    have square := congrArg (fun map => (map.map X).thenMap ((firstSite.selectedOld read.index).map X)) rechecked.earlier
    exact projection.trans square

end Replay

namespace Reopened

variable {old next last : Scope.{u}} {written terminal : RawType}
  {formed : TypeForm old.total} {leaf : TypeForm last.total}
  {recipe : Recipe source old written formed} {lastRecipe : Recipe source last terminal leaf}
  {firstSite : Site P.paths old} {lastSite : Site P.paths last} {nextSite : Site P.paths next}
  {opening : Opening source P recipe firstSite lastRecipe lastSite}
  {move : ScopeChange old next} {sites : SiteChange move firstSite nextSite}
  {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}
  (reopened : Reopened (target := target) opening sites Admits)

/-- Restricting the transported terminal chart all the way to its
    original lexical prefix reads the same earlier values. -/
theorem earlier_lexical (X : P.models.Obj) :
    ((reopened.reached.chart X).thenMap reopened.terminalMove.rename.change).thenMap opening.sourceProjection =
      ((reopened.reached.chart X).thenMap reopened.movedOpening.sourceProjection).thenMap move.rename.change := by
  have terminal := congrArg (fun map => map.thenMap opening.sourceProjection) (reopened.terminalSites.lexical X)
  have first := congrArg (reopened.terminalSites.arity.map X).thenMap (opening.chart_projects X)
  have arity := congrArg (fun map => (map.map X).thenMap (firstSite.chart X)) reopened.earlier.symm
  have earlier := congrArg (reopened.movedOpening.arityProjection.map X).thenMap (sites.lexical X).symm
  have moved := congrArg (fun map => map.thenMap move.rename.change) (reopened.movedOpening.chart_projects X).symm
  exact terminal.trans (first.trans (arity.trans (earlier.trans moved)))

section Boundary

variable {D : SignatureNativePrefixExpressions.Shape P.paths} {entry : Endpoint D} {motion : Motions entry}
  {declared : RawTerm} {original : Target entry source lastSite declared}
  {full : Guard last.base} {I : Type v} (system : Presentation (motion := motion) original full I)
  (external : Kernel source target Admits) (converts : ConversionReplay source.identity target.identity)
  (applications : ApplicationReads source target Admits)

/-- Replay the declared result and all written faces at the actual end
    of the transported mixed argument telescope. -/
def recheckBoundary : WrittenAlong (target := target) reopened.terminalSites system :=
  recheckWritten reopened.terminalSites system external converts applications reopened.terminalAdmitted

variable {AdmitFace : ∀ {next old : Context.{u}}, Map next old → Prop}
  (faceKernel : Kernel target target AdmitFace) (faceConverts : ConversionReplay target.identity target.identity)
  (faceApplications : ApplicationReads target target AdmitFace) (faces : ∀ face : Guard reopened.finish.base, AdmitFace (inclusion face))

/-- The checked presentation is rebuilt at the actual terminal site;
    its corners come from the ordinary target reader on those guards. -/
def presentation : Presentation (motion := motion)
    (reopened.recheckBoundary system external converts applications).declaredTarget
    (reopened.terminalSites.movedFace full) I :=
  (reopened.recheckBoundary system external converts applications).presentationRecursive
    faceKernel faceConverts faceApplications faces

theorem boundary_reads :
    (reopened.presentation system external converts applications faceKernel faceConverts faceApplications faces).rule.boundary =
      (reopened.terminalSites.onGuard full).thenMap system.rule.boundary :=
  (reopened.recheckBoundary system external converts applications).recursive_boundary
    faceKernel faceConverts faceApplications faces

end Boundary
end Reopened

end
end NatCubical.Glue.Sections.SignatureNativeWrittenOpeningSubstitution
