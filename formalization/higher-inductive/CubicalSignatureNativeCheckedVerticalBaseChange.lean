import CubicalSignatureNativeVerticalAttachmentBaseChange

namespace NatCubical.Glue.Sections.SignatureNativeCheckedVerticalBaseChange

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeDependentSorts (Model)
open SignatureNativeDependentSortDisplays (fibrant unpack)
open SignatureNativePrefixVerticalPathTower (evaluate)
open SignatureNativeCompiledAttachmentTower (rawCell)
open SignatureNativeCompiledVerticalTower (rule seedUnpack reads_checked_line)
open SignatureNativeVerticalAttachmentBaseChange (compiledSeed compiledInput compiledEvaluation pulled_evaluation)
open SignatureNativeVerticalBaseChange (pull pullMove)
open SignatureNativeCheckedPathInputRule (install install_chart operand line)
open SignatureNativeMemberPathTraceMaps (pathDomain)
open SignatureNativePathInputRule (nameInput newestClock)

universe u

noncomputable section

variable {B N : Context.{u}} (X : Model B) (base : Map N X.index.family.total)
    (host : SignatureKaposiKovacsSyntax.Host.{u})
    (converts : host.identity.converts (pathDomain X.index.family.total).name (pathDomain X.index.family.total).name)
    (original : RelativeMapHomotopy (Map.identityMap X.index.family.total) (fibrant X).family.projection)

private abbrev source := install X original

/-- The raw compiled input after result-base substitution still uses the
    actual checked proof and the actual clock in the original rule. -/
def checkedProbe {d : Nat} (point : N.At d) (clock : (representable 1).At d) :
    (pull base (rawCell (rule B) X)).total.At d :=
  ⟨(point, nameInput
      (operand X host converts (source X original) (install_chart X original) (base.apply point)) clock),
    ((line X host converts (source X original) (install_chart X original)).atEnd false).over (base.apply point)⟩

/-- At the fresh clock the reindexed compiled evaluator reads the whole
    originally installed checked line, at the actual changed parameter. -/
theorem pulled_checked_line {d : Nat} (point : N.At d) :
    let named := checkedProbe X base host converts original (N.restrict point CubeSub.weaken) (newestClock d)
    let raw := (compiledInput X base).val.apply named
    (seedUnpack X).val.apply (((evaluate (pull base (compiledSeed X))).val.apply raw).val.2) =
      (unpack X).apply (original.line (base.apply point)) := by
  let named := checkedProbe X base host converts original (N.restrict point CubeSub.weaken) (newestClock d)
  let raw := (compiledInput X base).val.apply named
  have comparison := congrArg (fun map => (map.val.apply named).val.2) (pulled_evaluation X base)
  change (seedUnpack X).val.apply (((evaluate (pull base (compiledSeed X))).val.apply raw).val.2) = _
  refine (congrArg (seedUnpack X).val.apply comparison).trans ?_
  change (seedUnpack X).val.apply ((compiledEvaluation X).val.apply
    (nameInput (operand X host converts (source X original) (install_chart X original)
      (base.apply (N.restrict point CubeSub.weaken))) (newestClock d))) = _
  exact (congrArg (fun parameter : X.index.family.total.At (d + 1) =>
    (seedUnpack X).val.apply ((compiledEvaluation X).val.apply
      (nameInput (operand X host converts (source X original) (install_chart X original) parameter) (newestClock d))))
    (base.natural point CubeSub.weaken).symm).trans (reads_checked_line X host converts original (base.apply point))

end
end NatCubical.Glue.Sections.SignatureNativeCheckedVerticalBaseChange
