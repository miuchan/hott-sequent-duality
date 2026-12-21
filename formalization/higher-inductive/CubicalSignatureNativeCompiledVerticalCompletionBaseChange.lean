import CubicalSignatureNativeVerticalCompletionBaseChange

namespace NatCubical.Glue.Sections.SignatureNativeCompiledVerticalCompletionBaseChange

open SignatureIdentityCompiler (Context)
open SignatureNativeDependentSorts (Model)
open SignatureNativePrefixRecursiveCellTower (Object Move Algebra Preserves)
open SignatureNativePrefixVerticalPathTower (signature withClocks)
open SignatureNativePathInputRule (Clock)
open SignatureNativePrefixCellAttachment (ext)
open SignatureNativePrefixGuardedCellAttachment (includeGuard guardValue seedOver index fits)
open SignatureNativeCompiledAttachmentTower (rawCell cellLeg seedLeg)
open SignatureNativeCompiledVerticalTower (rule entry firstChart)
open SignatureNativeVerticalAttachmentBaseChange (compiledSeed compiledAttachment compiledInput clockBack)
open SignatureNativeVerticalBaseChange (pull pullMove clockIso clockMove pullAlgebra algebra_evaluate)
open SignatureNativeVerticalCompletionBaseChange (forward forward_preserves forward_seed)
open PrincipalMatching (OrdinalShape)

universe u

noncomputable section

variable {B N : Context.{u}} (X : Model B) (base : Map N X.index.family.total)

private theorem pulled_attachment_ext {target : Object N}
    {f g : Move (pull base (compiledAttachment X)) target}
    (sameSeed : (pullMove base (seedLeg (rule B) X)).thenDo f = (pullMove base (seedLeg (rule B) X)).thenDo g)
    (sameCell : (pullMove base (cellLeg (rule B) X)).thenDo f = (pullMove base (cellLeg (rule B) X)).thenDo g) :
    f = g := by
  let guard := includeGuard (rule B) X
  let boundary := guardValue (rule B) X
  let overSeed := seedOver (entry := entry B) X
  let overCell := index (rule B) X
  let compatible := fits (rule B) X
  let pulled := SignatureNativePrefixCellAttachmentBaseChange.compare guard boundary overSeed overCell compatible base
  let pulledGuard := SignatureNativePrefixCellAttachmentBaseChange.guardPull guard boundary overSeed overCell compatible base
  let pulledBoundary := SignatureNativePrefixCellAttachmentBaseChange.boundaryPull boundary overSeed base
  have onRaw : pulled.forward.thenMap f.val = pulled.forward.thenMap g.val :=
    ext pulledGuard pulledBoundary (congrArg Subtype.val sameSeed) (congrArg Subtype.val sameCell)
  apply Subtype.ext
  apply Map.equal_of_apply_eq
  intro d point
  have read := congrArg (fun map => map.apply (pulled.backward.apply point)) onRaw
  exact (congrArg f.val.apply (pulled.forward_backward point)).symm.trans
    (read.trans (congrArg g.val.apply (pulled.forward_backward point)))

private theorem recovers_input :
    (compiledInput X base).thenDo (clockMove base Clock (compiledSeed X)) =
      pullMove base (firstChart X).cellMove := by
  have inverse : (clockBack base (compiledSeed X) Clock).thenDo (clockMove base Clock (compiledSeed X)) =
      Move.id (pull base ((withClocks Clock).obj (compiledSeed X))) :=
    Subtype.ext (Map.equal_of_apply_eq (clockIso base Clock (compiledSeed X)).forward_backward)
  exact congrArg ((pullMove base (firstChart X).cellMove).thenDo) inverse

private theorem evaluates_along {first next : Algebra (signature N)} {S : Object N}
    (incoming : Move S first.carrier) {algebraMap : Move first.carrier next.carrier}
    (preserves : Preserves (signature N) first next algebraMap) :
    (first.evaluate incoming).thenDo algebraMap = next.evaluate (incoming.thenDo algebraMap) := by
  apply Subtype.ext
  exact (congrArg ((withClocks Clock).map incoming).val.thenMap preserves).trans
    (congrArg (fun map => map.val.thenMap next.operation.val)
      ((withClocks Clock).map_comp incoming algebraMap)).symm

variable {O : OrdinalShape.{u}} {start : O.Index}
  (noLast : ∀ stage, ∃ later, O.before stage later) (least : ∀ stage, O.atOrBefore start stage)

/-- The comparison of completed algebras fixes the actual pulled
    compiled attachment unit, including the original seed and cell. -/
theorem attachmentUnit_commutes :
    (SignatureNativeVerticalAttachmentBaseChange.attachmentUnit X base (start := start) noLast least).thenDo
      (forward base (compiledSeed X) noLast least) =
      pullMove base (SignatureNativeCompiledVerticalTower.attachmentUnit X noLast least) := by
  let lifted := SignatureNativeVerticalAttachmentBaseChange.attachmentUnit X base (start := start) noLast least
  let original := SignatureNativeCompiledVerticalTower.attachmentUnit X noLast least
  let comparison := forward base (compiledSeed X) noLast least
  refine pulled_attachment_ext X base (f := lifted.thenDo comparison) (g := pullMove base original) ?_ ?_
  · have initial := congrArg (fun map => map.thenDo comparison)
      (SignatureNativeVerticalAttachmentBaseChange.attachmentUnit_seed X base noLast least)
    exact initial.trans ((forward_seed base (compiledSeed X) noLast least).trans
      (congrArg (pullMove base) (SignatureNativeCompiledVerticalTower.attachmentUnit_seed X noLast least).symm))
  · let newComplete := SignatureNativeVerticalAttachmentBaseChange.completion X base (start := start) noLast
    let oldComplete := SignatureNativeCompiledVerticalTower.completion X start noLast
    let newSeed := SignatureNativeVerticalAttachmentBaseChange.seedUnit X base noLast least
    let oldSeed := (firstChart X).seedUnit least oldComplete
    have named := congrArg (fun map => map.thenDo comparison)
      (SignatureNativeVerticalAttachmentBaseChange.attachmentUnit_cell X base noLast least)
    have evaluation := congrArg (compiledInput X base).thenDo
      (evaluates_along newSeed (forward_preserves base (compiledSeed X) noLast least))
    have seed := congrArg (fun move => (compiledInput X base).thenDo ((pullAlgebra base oldComplete.algebra).evaluate move))
      (forward_seed base (compiledSeed X) noLast least)
    have moved := congrArg (compiledInput X base).thenDo (algebra_evaluate base (compiledSeed X) oldComplete.algebra oldSeed)
    have cell := congrArg (fun move => move.thenDo (pullMove base (oldComplete.algebra.evaluate oldSeed))) (recovers_input X base)
    have originalCell := congrArg (pullMove base) (SignatureNativeCompiledVerticalTower.attachmentUnit_cell X noLast least).symm
    exact named.trans (evaluation.trans (seed.trans (moved.trans (cell.trans originalCell))))

end
end NatCubical.Glue.Sections.SignatureNativeCompiledVerticalCompletionBaseChange
