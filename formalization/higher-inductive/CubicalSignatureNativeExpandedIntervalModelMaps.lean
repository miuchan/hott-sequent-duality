import CubicalSignatureNativeExpandedIntervalModels

namespace NatCubical.Glue.Sections.SignatureNativeExpandedIntervalModelMaps

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeCheckedGuardedTelescope (CheckedHead rule installed)
open SignatureNativeExpandedAttachmentSite (expandedMeaning expandedMeaning_motion memberSite)
open SignatureNativePrefixMemberIdentitySemantics (SelectedMember)
open SignatureNativeExpandedEndpointIdentity (identity next)
open SignatureNativeExpandedEndpointPaths (RawPath toPath)
open SignatureNativeExpandedIntervalAttachment (Endpoints span earlierLeg lineLeg spanMap)
open SignatureNativeExpandedLoopDisplay (out outLift natural)
open SignatureNativeExpandedIntervalModels (geometry native Realizes readLine read)
open SignatureNativeSmallAttachmentModels (Arrow Marked)
open SignatureNativeCodeLineGeometry (cylinderMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

universe u v
noncomputable section
set_option maxHeartbeats 800000

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {written : RawType} {formed : TypeForm scope.total} (head : CheckedHead.{u,v} host site written formed)
  {firstCode lastCode : RawTerm}
  (lower : SelectedMember (expandedMeaning head) (expandedMeaning_motion head) firstCode)
  (upper : SelectedMember (expandedMeaning head) (expandedMeaning_motion head) lastCode)
  (boundary : Endpoints (rule head))
  (realization : Realizes head lower upper boundary)

section Chart

variable {X Z : (installed head).models.Obj} (f : (installed head).models.Hom X Z)
  (first : RawPath head lower upper X) (last : RawPath head lower upper Z)

private abbrev change := (cylinderMap ((memberSite head).input.change f))
private abbrev left := first.val.thenFamily ((expandedMeaning head).endpoint.change f)
private abbrev right := (⟨cylinderMap ((memberSite head).input.change f), fun _ => rfl⟩ :
    FamilyMap (SignatureAlgebraMapCubes.forget _ 1) (SignatureAlgebraMapCubes.forget _ 1) ((memberSite head).input.change f)).thenFamily last.val

private theorem same_cut :
    (left head lower upper f first).value.thenMap (out head Z).value =
      (right head lower upper f last).value.thenMap (out head Z).value ↔
    (left head lower upper f first).value = (right head lower upper f last).value := by
  constructor
  · intro agrees
    apply Map.equal_of_apply_eq
    intro d point
    exact (outLift head Z).ext (((left head lower upper f first).over point).trans ((right head lower upper f last).over point).symm)
      (congrArg (fun map => map.apply point) agrees)
  · intro agrees
    exact congrArg (fun map => map.thenMap (out head Z).value) agrees

/-- The compatibility of the two whole interval names can be tested in
    the ambient result display when the underlying input map is fixed. -/
theorem path_preserves_iff :
    (first.val.value.thenMap ((expandedMeaning head).endpoint.change f).value =
      (change head f).thenMap last.val.value) ↔
    ((readLine head lower upper X first).thenMap f.value =
      ((spanMap (rule head) boundary f.old).cell).thenMap (readLine head lower upper Z last)) := by
  have source := congrArg first.val.value.thenMap (natural head f)
  let target := ((spanMap (rule head) boundary f.old).cell).thenMap (readLine head lower upper Z last)
  exact (same_cut head lower upper f first last).symm.trans
    (Iff.of_eq (congrArg (fun map => map = target) source))

end Chart

variable (support : P.Supported head.result)
variable {Y Z : (native head lower upper support).Obj}

private abbrev first := toPath head lower upper support Y
private abbrev last := toPath head lower upper support Z

private theorem preserve_fold (f : (installed head).models.Hom Y.old Z.old) :
    (Y.value.thenMap ((identity head lower upper).endpoint.change f).value = ((memberSite head).input.change f).thenMap Z.value) ↔
    ((readLine head lower upper Y.old (first head lower upper support (Y := Y))).thenMap f.value =
      ((spanMap (rule head) boundary f.old).cell).thenMap (readLine head lower upper Z.old (last head lower upper support (Z := Z)))) :=
  (SignatureNativeExpandedEndpointPaths.preserves_iff head lower upper support (Y := Y) (Z := Z) f).trans
    (path_preserves_iff head lower upper boundary f (first head lower upper support (Y := Y)) (last head lower upper support (Z := Z)))

/-- A strict native arrow preserves both components of the successive
    guarded and interval attachment. -/
def readArrow (f : (native head lower upper support).Hom Y Z) :
    Arrow (read head lower upper boundary realization support Y) (read head lower upper boundary realization support Z) where
  display := f.old.display
  reads := SignatureNativePrefixCellAttachment.ext (span (rule head) boundary Y.old.old).includeGuard
    (span (rule head) boundary Y.old.old).boundary f.old.reads
    ((preserve_fold head lower upper boundary support (Y := Y) (Z := Z) f.old).1 f.preserves)

private def earlierArrow (f : Arrow (read head lower upper boundary realization support Y) (read head lower upper boundary realization support Z)) :
    (installed head).models.Hom Y.old Z.old where
  display := f.display
  reads := congrArg (earlierLeg (rule head) boundary Y.old.old).thenMap f.reads

/-- A strict arrow preserving the simultaneous name supplies both the
    underlying guarded arrow and the actual proof-continuation arrow. -/
def writeArrow (f : Arrow (read head lower upper boundary realization support Y) (read head lower upper boundary realization support Z)) :
    (native head lower upper support).Hom Y Z :=
  ⟨earlierArrow head lower upper boundary realization support f, (preserve_fold head lower upper boundary support (Y := Y) (Z := Z)
    (earlierArrow head lower upper boundary realization support f)).2
      (congrArg (lineLeg (rule head) boundary Y.old.old).thenMap f.reads)⟩

theorem read_writeArrow (f : Arrow (read head lower upper boundary realization support Y) (read head lower upper boundary realization support Z)) :
    readArrow head lower upper boundary realization support (writeArrow head lower upper boundary realization support f) = f := Arrow.ext rfl rfl

theorem write_readArrow (f : (native head lower upper support).Hom Y Z) :
    writeArrow head lower upper boundary realization support (readArrow head lower upper boundary realization support f) = f :=
  SignatureNativePrefixGuardedEndpoints.Arrow.ext (Arrow.ext rfl rfl)

theorem read_marks (f : (native head lower upper support).Hom Y Z) :
    Marked (geometry head boundary) (readArrow head lower upper boundary realization support f) ↔ (next head lower upper support).Marked f := Iff.rfl

end
end NatCubical.Glue.Sections.SignatureNativeExpandedIntervalModelMaps
