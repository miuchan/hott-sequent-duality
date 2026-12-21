import CubicalSignatureNativeIndexedWrittenFreeModels
import CubicalSignatureNativeWrittenGuardedHead
import CubicalSignatureNativeWrittenBinderCharts

namespace NatCubical.Glue.Sections.SignatureNativeAcceptedGuardedFreeModels

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixCheckedEndpointBoundaries (Target Clause Evidence cover ValueRead)
open SignatureNativePrefixResolutionDescent (Guard enter)
open SignatureNativeRawGuardedBoundaryFrontend (WrittenFace FaceResolver Compiled)
open SignatureNativeLexicalCechDescent (Checked)
open SignatureNativeGlobalCrossReplay (Rechecks FaceAgreement same_source)
open SignatureNativeIndexedWrittenFreeModels (CheckedRule)
open SignatureNativeGeneratedBoundaryPresentation (generate)
open SignatureNativeGeneratedCompiledTower (ArityChart)
open SignatureNativeWrittenBinderCharts (SiteChart)
open SignatureNativeCompiledAttachmentTower (rawSeed)
open SignatureNativeRawValueReads (Realization)
open SignatureLexicalChartReindex (observeMember)
open SignatureSurface (MemberAt Synthesized)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {D : Shape P.paths} {entry : Endpoint D} {motion : Motions entry}
  {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope} {declared : RawTerm}
  (target : Target entry host site declared)

/-- Add the common original variable spelling to the written guards,
    keeping each source position as its guard label. -/
def written (slot : Nat) (guards : List (Guard scope.base)) : List (WrittenFace scope.base) :=
  guards.map fun guard => ⟨guard, .variable slot⟩

variable (lookup : FaceResolver (motion := motion) target)
  (corners : ∀ left right : Clause target motion, Option (Evidence left right)) (slot : Nat) (guards : List (Guard scope.base))

/-- Success of the existing raw guard checker at the original syntax. -/
structure Accepted where
  result : Compiled (motion := motion) target (written slot guards)
  exact : SignatureNativeRawGuardedBoundaryFrontend.compile target lookup corners (written slot guards) = some result

/-- Use the actual finite checker result to produce the constructor
    certificate, with failure unchanged. -/
def check : Option (Accepted target lookup corners slot guards) :=
  match exact : SignatureNativeRawGuardedBoundaryFrontend.compile target lookup corners (written slot guards) with
  | some result => some ⟨result, exact⟩
  | none => none

namespace Accepted

variable {target lookup corners slot guards} (accepted : Accepted (motion := motion) target lookup corners slot guards)

abbrev clauses (i : Fin accepted.result.checked.length) := accepted.result.checked.get i

def originalLabel (i : Fin accepted.result.checked.length) : Fin guards.length :=
  ⟨i.val, (accepted.result.origins.length.trans (List.length_map _)) ▸ i.isLt⟩

/-- The selected clause has the original guard and exact lexical
    variable spelling at the same original label. -/
theorem original (i : Fin accepted.result.checked.length) :
    (accepted.clauses i).face = guards.get (accepted.originalLabel i) ∧
      (accepted.clauses i).written = .variable slot := by
  have named := accepted.result.original i
  simpa only [originalLabel, written, List.get_eq_getElem, List.getElem_map] using named

variable (common : Checked host scope (.variable slot) target.code.name)

private abbrev full := SignatureNativePrefixCheckedEndpointBoundaries.full accepted.result.checked
private abbrev coverAccepted := cover accepted.result.checked
private abbrev sameFace (i : Fin accepted.result.checked.length) : FaceAgreement common (accepted.clauses i) :=
  same_source common (accepted.clauses i) (accepted.original i).2

abbrev presentation := generate common (Rechecks.variableSlot common) accepted.clauses accepted.full
  accepted.coverAccepted (accepted.sameFace common)

/-- The derived Čech presentation has literally the boundary selected
    by the actual finite written guard checker. -/
theorem exact_boundary : (accepted.presentation common).rule.boundary = accepted.result.native.boundary := by
  let presented := accepted.presentation common
  apply SignatureNativePrefixResolutionDescent.ext site.parameter presented.cover
  intro i
  exact (SignatureNativeGeneratedBoundaryPresentation.reads common (Rechecks.variableSlot common) accepted.clauses
    accepted.full accepted.coverAccepted (accepted.sameFace common) i).trans (accepted.result.reads i).symm

variable (X : P.models.Obj) (arity : SiteChart site target.index (rawSeed (entry := entry) X))
  (value : ValueRead motion host site (.variable slot))
  (interpreted : Realization X value arity.comparison.cells.forward)

private def arityChart : ArityChart (accepted.presentation common).rule X arity.parameter :=
  ⟨arity.comparison.cells, arity.comparison.result, arity.profile⟩

private theorem member_observation {S : Context.{u}} {first next : Map S russellUniverse.{u}}
    {left : MemberAt first} {right : MemberAt next} (same : Synthesized.member first left = .member next right) :
    observeMember left = observeMember right := by
  cases same
  rfl

private theorem checked_observation : observeMember value.member = observeMember common.member := by
  have same := Option.some.inj (value.checked.symm.trans common.checked)
  have member := Option.some.inj (value.erased.symm.trans ((congrArg SignatureLexicalTypeClosure.Value.eraseCore same).trans common.erased))
  exact member_observation member

/-- The original accepted source supplies the labelled rules for the
    indexed completion. The binder chart already generates the arity,
    and the original raw variable read generates all faces and overlaps. -/
def checkedRule : CheckedRule (motion := motion) X :=
  CheckedRule.ofExpression common (Rechecks.variableSlot common) accepted.clauses accepted.full
    accepted.coverAccepted (accepted.sameFace common) arity.parameter (accepted.arityChart common X arity)
    arity.generated interpreted.expression
    ((interpreted.observed).trans (congrArg (site.chart X).thenMap (checked_observation common value)))

theorem checkedRule_boundary :
    (accepted.checkedRule common X arity value interpreted).rule.boundary = accepted.result.native.boundary :=
  accepted.exact_boundary common

end Accepted
end
end NatCubical.Glue.Sections.SignatureNativeAcceptedGuardedFreeModels
