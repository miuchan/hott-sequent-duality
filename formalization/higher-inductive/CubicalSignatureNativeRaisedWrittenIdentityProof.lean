import CubicalSignatureNativeRaisedWrittenIdentityRoofs

namespace NatCubical.Glue.Sections.SignatureNativeRaisedWrittenIdentityProof

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeCompiledTelescope (Prefix)
open SignatureNativePrefixExpressions (indices)
open SignatureNativePrefixDisplayPresentation (native)
open SignatureNativePrefixSourceIdentity (ends typed)
open SignatureNativePrefixIdentityCells (name boundary_at)
open SignatureNativePathInputRule (newestClock)
open SignatureNativeClockEndpoints (clockGuard_iff newestClock_close newestClock_lift)
open SignatureNativeRelativeKanSmallness (raised raisedMap)
open SignatureNativeCompiledAttachmentTower (rawSeed)
open SignatureNativeRaisedWrittenIdentityRoofs (Head)
open SignatureNativeRaisedWrittenIdentityRoofs.Represented
  (installed emitted readBoundary readResult)
open SignatureNativeRaisedStructuralRecursiveKan (originalSeed)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {X : P.models.Obj} {I : Type (u+1)} (written : I → Head P X) (i : I)

private abbrev heads := fun i => (written i).constructor
private abbrev source := (written i).site.input.space X
private abbrev completion := (installed (heads written)).algebra.carrier
private abbrev oldResult := (written i).type.index.map X

private def originalEndpoint (side : Bool) : Map (source written i) (completion written).total :=
  (((ends (written i).type (written i).first (written i).last side).map X).thenMap
    ((native P.paths).read X).backward).thenMap
      (originalSeed (SignatureNativeRaisedWrittenIdentityRoofs.Represented.rules (heads written))
        (rawSeed (entry := (native P.paths).endpoint) X))

private theorem emitted_over :
    (emitted (heads written) i).thenMap (completion written).project =
      ((heads written i).actual.result.map X).thenMap (⟨ULift.up, fun _ _ => rfl⟩ :
        Map ((indices P.paths).space X) (raised ((indices P.paths).space X))) :=
  congrArg (SignatureNativeCompiledAttachmentTower.cellLeg (heads written i).actual X).val.thenMap
    (readResult (heads written) i)

private def whole {d : Nat} (point : (source written i).At d) : (completion written).total.At (d+1) :=
  (emitted (heads written) i).apply (name ((source written i).restrict point CubeSub.weaken) (newestClock d))

private theorem whole_over {d : Nat} (point : (source written i).At d) :
    (completion written).project.apply (whole written i point) =
      ULift.up (((indices P.paths).space X).restrict ((oldResult written i).apply point) CubeSub.weaken) :=
  (congrArg (fun map => map.apply (name ((source written i).restrict point CubeSub.weaken) (newestClock d))) (emitted_over written i)).trans
    (congrArg ULift.up ((oldResult written i).natural point CubeSub.weaken).symm)

private theorem whole_natural {d e : Nat} (point : (source written i).At d) (sub : CubeSub d e) :
    (completion written).total.restrict (whole written i point) sub.lift =
      whole written i ((source written i).restrict point sub) := by
  let input := (heads written i).actual.input.space X
  let start := name ((source written i).restrict point CubeSub.weaken) (newestClock d)
  have restricted : input.restrict start sub.lift =
      name ((source written i).restrict ((source written i).restrict point sub) CubeSub.weaken) (newestClock e) := by
    funext pos
    cases pos
    · exact restrict_weaken_lift (source written i) point sub
    · exact congrArg ULift.up (newestClock_lift sub)
  exact ((emitted (heads written) i).natural start sub.lift).trans (congrArg (emitted (heads written) i).apply restricted)

private theorem boundaryFace {d : Nat} (point : (source written i).At d) (side : Bool) :
    (emitted (heads written) i).apply (name point (RelativeMapHomotopy.endPosition side)) =
      (originalEndpoint written i side).apply point := by
  let head := written i
  let signed := name point (RelativeMapHomotopy.endPosition side)
  let proof : (heads written i).actual.face.Holds (((heads written i).actual.parameter.map X).apply signed) :=
    (clockGuard_iff.{u} _).mpr ⟨side, rfl⟩
  let active : (SignatureNativeCompiledAttachmentTower.rawGuard (heads written i).actual X).total.At d :=
    ⟨signed, proof⟩
  have reads := congrArg (fun map => map.apply active) (readBoundary (heads written) i)
  have value := boundary_at head.type.index (ends head.type head.first head.last)
    (fun side X => typed head.type head.first head.last X side) head.site.generated point side
  exact reads.trans (congrArg
    (fun x => (originalSeed (SignatureNativeRaisedWrittenIdentityRoofs.Represented.rules (heads written))
      (rawSeed (entry := (native P.paths).endpoint) X)).apply (((native P.paths).read X).backward.apply x)) value)

private theorem whole_end {d : Nat} (point : (source written i).At d) (side : Bool) :
    (completion written).total.restrict (whole written i point) (CubeSub.close side) =
      (originalEndpoint written i side).apply point := by
  let input := (heads written i).actual.input.space X
  let start := name ((source written i).restrict point CubeSub.weaken) (newestClock d)
  have restricted : input.restrict start (CubeSub.close side) =
      name point (RelativeMapHomotopy.endPosition side) := by
    funext pos
    cases pos
    · exact restrict_weaken_close (source written i) point side
    · exact congrArg ULift.up (newestClock_close d side)
  exact ((emitted (heads written) i).natural start (CubeSub.close side)).trans
    ((congrArg (emitted (heads written) i).apply restricted).trans (boundaryFace written i point side))

/-- The selected recursive constructor returns the entire original
written relative proof, with the original stationary result index
over every generalized argument, in the raised completion. -/
def proofLine :
    RelativeMapHomotopy (raisedMap (oldResult written i)) (completion written).project where
  line point := whole written i point.down
  lineAt point := whole_over written i point.down
  natural point sub := whole_natural written i point.down sub

/-- Its two signed faces are the actual checked original native
endpoints evaluated through the held seed. -/
theorem proofLine_face (side : Bool) :
    ((proofLine written i).atEnd side).value =
      (⟨ULift.down, fun _ _ => rfl⟩ : Map (raised (source written i)) (source written i)).thenMap (originalEndpoint written i side) :=
  Map.equal_of_apply_eq fun point => whole_end written i point.down side

end
end NatCubical.Glue.Sections.SignatureNativeRaisedWrittenIdentityProof
