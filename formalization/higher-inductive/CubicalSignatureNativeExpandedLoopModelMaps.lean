import CubicalSignatureNativeExpandedLoopModels

namespace NatCubical.Glue.Sections.SignatureNativeExpandedLoopModelMaps

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawType)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeCheckedGuardedTelescope (CheckedHead rule installed)
open SignatureNativeExpandedAttachmentSite (expandedMeaning memberSite)
open SignatureNativeExpandedAttachmentDownstream (Reflexive)
open SignatureNativeExpandedAttachmentIdentity (identity next)
open SignatureNativeExpandedAttachmentLoop (RawLoop toLoop)
open SignatureNativeExpandedLoopAttachment (span earlierLeg loopLeg spanMap)
open SignatureNativeExpandedLoopDisplay (out outLift natural)
open SignatureNativeExpandedLoopModels (geometry native readLoop read)
open SignatureNativeSmallAttachmentModels (Arrow Marked)
open SignatureNativePrefixLoopAttachment (mapAlong)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

universe u v
noncomputable section
set_option maxHeartbeats 800000

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {written : RawType} {formed : TypeForm scope.total} (head : CheckedHead.{u,v} host site written formed)
  (reflexive : Reflexive host)

section Chart

variable {X Z : (installed head).models.Obj} (f : (installed head).models.Hom X Z)
  (first : RawLoop head reflexive X) (last : RawLoop head reflexive Z)

private abbrev change := (mapAlong ((memberSite head).input.change f)).value
private abbrev left := first.val.name.thenFamily ((expandedMeaning head).endpoint.change f)
private abbrev right := (mapAlong ((memberSite head).input.change f)).thenFamily last.val.name

private theorem same_cut :
    (left head reflexive f first).value.thenMap (out head Z).value =
      (right head reflexive f last).value.thenMap (out head Z).value ↔
    (left head reflexive f first).value = (right head reflexive f last).value := by
  constructor
  · intro agrees
    apply Map.equal_of_apply_eq
    intro d point
    exact (outLift head Z).ext (((left head reflexive f first).over point).trans ((right head reflexive f last).over point).symm)
      (congrArg (fun map => map.apply point) agrees)
  · intro agrees
    exact congrArg (fun map => map.thenMap (out head Z).value) agrees

/-- The compatibility of the two whole loop names can be tested in
    the ambient result display when the underlying input map is fixed. -/
theorem loop_preserves_iff :
    (first.val.name.value.thenMap ((expandedMeaning head).endpoint.change f).value =
      (change head f).thenMap last.val.name.value) ↔
    ((readLoop head reflexive X first).thenMap f.value =
      ((spanMap (rule head) f.old).cell).thenMap (readLoop head reflexive Z last)) := by
  have source := congrArg first.val.name.value.thenMap (natural head f)
  let target := ((spanMap (rule head) f.old).cell).thenMap (readLoop head reflexive Z last)
  exact (same_cut head reflexive f first last).symm.trans
    (Iff.of_eq (congrArg (fun map => map = target) source))

end Chart

variable (support : P.Supported head.result)
variable {Y Z : (native head reflexive support).Obj}

private abbrev first := toLoop head reflexive support Y
private abbrev last := toLoop head reflexive support Z

private theorem preserve_fold (f : (installed head).models.Hom Y.old Z.old) :
    (Y.value.thenMap ((identity head reflexive).endpoint.change f).value = ((memberSite head).input.change f).thenMap Z.value) ↔
    ((readLoop head reflexive Y.old (first head reflexive support (Y := Y))).thenMap f.value =
      ((spanMap (rule head) f.old).cell).thenMap (readLoop head reflexive Z.old (last head reflexive support (Z := Z)))) :=
  (SignatureNativeExpandedAttachmentLoop.preserves_iff head reflexive support (Y := Y) (Z := Z) f).trans
    (loop_preserves_iff head reflexive f (first head reflexive support (Y := Y)) (last head reflexive support (Z := Z)))

/-- A strict native arrow preserves both components of the successive
    guarded and loop attachment. -/
def readArrow (f : (native head reflexive support).Hom Y Z) :
    Arrow (read head reflexive support Y) (read head reflexive support Z) where
  display := f.old.display
  reads := SignatureNativePrefixCellAttachment.ext (span (rule head) Y.old.old).includeGuard
    (span (rule head) Y.old.old).boundary f.old.reads
    ((preserve_fold head reflexive support (Y := Y) (Z := Z) f.old).1 f.preserves)

private def earlierArrow (f : Arrow (read head reflexive support Y) (read head reflexive support Z)) :
    (installed head).models.Hom Y.old Z.old where
  display := f.display
  reads := congrArg (earlierLeg (rule head) Y.old.old).thenMap f.reads

/-- A strict arrow preserving the simultaneous name supplies both the
    underlying guarded arrow and the actual proof-continuation arrow. -/
def writeArrow (f : Arrow (read head reflexive support Y) (read head reflexive support Z)) :
    (native head reflexive support).Hom Y Z :=
  ⟨earlierArrow head reflexive support f, (preserve_fold head reflexive support (Y := Y) (Z := Z)
    (earlierArrow head reflexive support f)).2
      (congrArg (loopLeg (rule head) Y.old.old).thenMap f.reads)⟩

theorem read_writeArrow (f : Arrow (read head reflexive support Y) (read head reflexive support Z)) :
    readArrow head reflexive support (writeArrow head reflexive support f) = f := Arrow.ext rfl rfl

theorem write_readArrow (f : (native head reflexive support).Hom Y Z) :
    writeArrow head reflexive support (readArrow head reflexive support f) = f :=
  SignatureNativePrefixGuardedEndpoints.Arrow.ext (Arrow.ext rfl rfl)

theorem read_marks (f : (native head reflexive support).Hom Y Z) :
    Marked (geometry head) (readArrow head reflexive support f) ↔ (next head reflexive support).Marked f := Iff.rfl

end
end NatCubical.Glue.Sections.SignatureNativeExpandedLoopModelMaps
